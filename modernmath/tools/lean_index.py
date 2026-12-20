"""Index the Lean declarations of the toolkit: full name -> file and lines.

Used by lean_links.py to turn the declaration names of formal/links/*.yaml into
links to the source, pinned to the commit in formal/sources.yaml.
"""
import os
import re

DECL = re.compile(
    r"^\s*(?:@\[[^\]]*\]\s*)*"
    r"(?:(?:private|protected|noncomputable|partial|unsafe|nonrec|scoped|local)\s+)*"
    r"(theorem|lemma|def|abbrev|structure|class|instance|inductive|axiom|opaque|irreducible_def)\s+"
    r"(?:\(priority\s*:=\s*[^)]*\)\s+)?([^\s:({\[⦃]+)")
STOP = ('/--', '-- @node', 'end ', 'namespace ', '#', '/-!', 'section', 'variable', 'open ')


def index(root, tops=('Papers', 'Toolkit')):
    """Return {full name: (relative file, first line, last line)} for the folders `tops` of root."""
    out = {}
    for top in tops:
        for dp, _, fn in os.walk(os.path.join(root, top)):
            for f in sorted(fn):
                if not f.endswith('.lean'):
                    continue
                path = os.path.join(dp, f)
                rel = os.path.relpath(path, root).replace(os.sep, '/')
                lines = open(path, encoding='utf-8').read().split('\n')
                ns, starts = [], []
                for i, line in enumerate(lines):
                    m = re.match(r"namespace\s+(\S+)", line)
                    if m:
                        ns.append(m.group(1))
                        continue
                    m = re.match(r"end\s+(\S+)\s*$", line)
                    if m and ns and ns[-1] == m.group(1):
                        ns.pop()
                        continue
                    m = DECL.match(line)
                    if m:
                        name = m.group(2).rstrip('.')  # `def foo.{u} ...` names foo
                        full = name[7:] if name.startswith('_root_.') else '.'.join(ns + [name])
                        starts.append((i, full))
                for k, (i, full) in enumerate(starts):
                    end = starts[k + 1][0] if k + 1 < len(starts) else len(lines)
                    j = i + 1
                    while j < end and not lines[j].startswith(STOP):
                        j += 1
                    while j > i + 1 and not lines[j - 1].strip():
                        j -= 1
                    out.setdefault(full, (rel, i + 1, j))
    return out


# Letters of Lean names that pdflatex cannot set in \texttt, and their LaTeX forms.
GREEK = 'alpha beta gamma delta epsilon zeta eta theta iota kappa lambda mu nu xi pi rho sigma tau upsilon phi chi psi omega'
LEAN_UNICODE = {c: '\\ensuremath{\\' + n + '}' for c, n in zip('αβγδεζηθικλμνξπρστυφχψω', GREEK.split())}
LEAN_UNICODE.update({c: '\\ensuremath{\\' + n + '}' for c, n in zip('ΓΔΘΛΞΠΣΦΨΩ', 'Gamma Delta Theta Lambda Xi Pi Sigma Phi Psi Omega'.split())})
LEAN_UNICODE.update({c: '\\ensuremath{_' + d + '}' for c, d in zip('₀₁₂₃₄₅₆₇₈₉ₐₑₒₓₕₖₗₘₙₚₛₜ', '0123456789aeoxhklmnpst')})
LEAN_UNICODE.update({'⋆': '\\ensuremath{\\star}', '∗': '\\ensuremath{\\ast}', 'ᵒ': '\\ensuremath{^o}', 'ᵖ': '\\ensuremath{^p}'})
