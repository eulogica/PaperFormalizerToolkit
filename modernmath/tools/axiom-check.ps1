<#
Print, with Lean, the axioms of every toolkit declaration that the pages of modernmath/ link to.

Run it in Windows PowerShell 5.1 or PowerShell 7, from any folder, with the toolkit's Lean
toolchain installed (lake on the PATH):

    powershell -ExecutionPolicy Bypass -File modernmath\tools\axiom-check.ps1

For each file modernmath\formal\axioms\Check<Group>.lean (written by tools/axiom_checks.py),
it builds the imported modules with `lake build`, then runs the file with `lake env lean` and
saves Lean's output in modernmath\formal\axioms\output\<Group>.txt. If the modules of a group
cannot be built or imported together, it checks them one module at a time, in
output\<Group>\<Module>.lean and .txt. In the saved output, the path of the toolkit is replaced
by "." and the path of the user folder by "~". Each run records the commit, the Lean version,
the time taken and what failed in output\run-<date>-<time>.txt.

A group whose output is already there is skipped, so after an interrupted run the same command
carries on where it stopped. To check every group again from scratch, add -Again.

Commit modernmath\formal\axioms\output afterwards; tools/axiom_compare.py compares it with the
pages and writes modernmath/formal/axioms/REPORT.md.
#>
param([switch]$Again)
# Native tools write progress to stderr: let them, and check exit codes instead.
$ErrorActionPreference = 'Continue'
$onWindows = ($env:OS -eq 'Windows_NT')
$root = (Resolve-Path (Join-Path (Join-Path $PSScriptRoot '..') '..')).Path
Set-Location $root
$checkDir = Join-Path (Join-Path (Join-Path $root 'modernmath') 'formal') 'axioms'
$outDir = Join-Path $checkDir 'output'
$utf8 = New-Object System.Text.UTF8Encoding $false
$started = Get-Date
$failures = New-Object System.Collections.Generic.List[string]
$summary = New-Object System.Collections.Generic.List[string]

if ($Again -and (Test-Path $outDir)) { Remove-Item -Recurse -Force $outDir }
New-Item -ItemType Directory -Force $outDir | Out-Null

function Write-Utf8([string]$path, [string[]]$lines) {
    [System.IO.File]::WriteAllLines($path, $lines, $utf8)
}

# Replace local paths in Lean's output: the toolkit by ".", the user folder by "~".
function Remove-LocalPaths([string]$path) {
    $text = [System.IO.File]::ReadAllText($path, $utf8)
    $pairs = @(@($root, '.'), @($HOME, '~'))
    foreach ($p in $pairs) {
        if (-not $p[0]) { continue }
        foreach ($form in @($p[0], $p[0].Replace('\', '/'), $p[0].Replace('\', '\\'))) {
            $text = [regex]::Replace($text, [regex]::Escape($form), $p[1], 'IgnoreCase')
        }
    }
    [System.IO.File]::WriteAllText($path, $text, $utf8)
}

function Measure-Results([string]$path) {
    $text = [System.IO.File]::ReadAllText($path, $utf8)
    return ([regex]::Matches($text, 'depends on axioms|does not depend on any axioms')).Count
}

# Run one check file with `lake env lean`, saving its output; returns Lean's exit code.
# The output is written to <out>.part and renamed only when Lean has finished, so an interrupted
# run leaves no output that looks complete.
function Invoke-Check([string]$file, [string]$out) {
    $part = "$out.part"
    if ($onWindows) { cmd /c "lake env lean `"$file`" > `"$part`" 2>&1" }
    else { sh -c "lake env lean '$file' > '$part' 2>&1" }
    $code = $LASTEXITCODE
    Remove-LocalPaths $part
    Move-Item -Force $part $out
    return $code
}

$checks = @(Get-ChildItem -Path $checkDir -Filter 'Check*.lean' | Sort-Object Name)
if ($checks.Count -eq 0) { throw "No Check*.lean files in $checkDir" }

foreach ($c in $checks) {
    $group = $c.BaseName.Substring(5)
    $lines = [System.IO.File]::ReadAllLines($c.FullName, $utf8)
    $modules = @($lines | Where-Object { $_.StartsWith('import ') } | ForEach-Object { $_.Substring(7).Trim() })
    $prints = @($lines | Where-Object { $_.StartsWith('#print axioms ') })
    $sub = Join-Path $outDir $group
    Write-Host ""
    Write-Host "== $group : $($prints.Count) declarations in $($modules.Count) modules"
    if ((Test-Path (Join-Path $outDir "$group.txt")) -or (Test-Path (Join-Path $sub 'done.txt'))) {
        Write-Host "   already checked; skipped"
        continue
    }
    Get-ChildItem -Path $outDir -Filter "$group.txt.part" -ErrorAction SilentlyContinue | Remove-Item -Force
    if (Test-Path $sub) { Remove-Item -Recurse -Force $sub }
    Write-Host "   building the modules"
    & lake build @($modules | ForEach-Object { "+$_" })
    $together = $false
    if ($LASTEXITCODE -eq 0) {
        Write-Host "   printing the axioms"
        $out = Join-Path $outDir "$group.txt"
        $code = Invoke-Check $c.FullName $out
        $n = Measure-Results $out
        Write-Host "   $n of $($prints.Count) declarations printed (lean exit code $code)"
        $summary.Add("$group : $n of $($prints.Count) printed together (lean exit code $code)")
        if (($n -gt 0) -and ($n -lt $prints.Count)) { $failures.Add("$group : $($prints.Count - $n) declarations not printed; see output\$group.txt") }
        if ($n -gt 0) { $together = $true } else { Remove-Item $out }
    } else {
        Write-Host "   the modules did not build together"
    }
    if (-not $together) {
        Write-Host "   checking the modules of $group one at a time"
        New-Item -ItemType Directory -Force $sub | Out-Null
        $printed = 0
        foreach ($m in $modules) {
            $mine = @($prints | Where-Object { $_.EndsWith(" -- $m") })
            $file = Join-Path $sub "$m.lean"
            $out = Join-Path $sub "$m.txt"
            Write-Utf8 $file (@("import $m", '') + $mine)
            & lake build "+$m"
            if ($LASTEXITCODE -ne 0) {
                Write-Utf8 $out @("BUILD FAILED: $m")
                $failures.Add("build failed: $m")
                continue
            }
            $code = Invoke-Check $file $out
            $n = Measure-Results $out
            $printed += $n
            if ($n -lt $mine.Count) { $failures.Add("$m : $n of $($mine.Count) printed (lean exit code $code)") }
        }
        Write-Utf8 (Join-Path $sub 'done.txt') @("$printed of $($prints.Count) declarations printed")
        Write-Host "   $printed of $($prints.Count) declarations printed, one module at a time"
        $summary.Add("$group : $printed of $($prints.Count) printed one module at a time")
    }
}

$commit = (& git rev-parse HEAD).Trim()
$version = ((& lake env lean --version) -join ' ').Trim()
$minutes = [math]::Round(((Get-Date) - $started).TotalMinutes, 1)
$run = @(
    "commit: $commit",
    "lean: $version",
    "date: $((Get-Date).ToUniversalTime().ToString('yyyy-MM-dd HH:mm')) UTC",
    "minutes: $minutes",
    '',
    'groups:'
) + @($summary | ForEach-Object { "  $_" }) + @('', 'failures:') + @($failures | ForEach-Object { "  $_" })
Write-Utf8 (Join-Path $outDir "run-$($started.ToUniversalTime().ToString('yyyyMMdd-HHmm')).txt") $run

Write-Host ""
Write-Host "Done in $minutes minutes. Lean's output is in modernmath\formal\axioms\output."
foreach ($s in $summary) { Write-Host "  $s" }
if ($failures.Count -gt 0) {
    Write-Host "Failures:"
    foreach ($f in $failures) { Write-Host "  $f" }
}
