"""Check that the repository holds no local paths, email addresses or credentials.

The repository is public. This script reads every file that git tracks, skipping binary files,
and reports, with file and line:

* paths into a home folder (C:\\Users\\..., /Users/..., /home/...), AppData, OneDrive or Dropbox;
* email addresses, except GitHub's and other noreply addresses and those of example.com;
* strings that look like access tokens or private keys (their text is not printed).

With --history it also checks that every commit's author and committer address is a noreply
address. It exits with status 1 if it finds anything.

    python3 .github/scripts/check_public.py [--history]

Paths in the toolkit's provenance records use the placeholders {workspace}, {zotero}, {temp}
and {dropbox} instead of local paths.
"""
import re
import subprocess
import sys

PATHS = re.compile(
    r'[A-Za-z]:(?:\\\\|\\|/)Users(?:\\\\|\\|/)'
    r'|(?<![\w.])/Users/[A-Za-z]'
    r'|(?<![\w.])/home/[a-z][a-z0-9_-]*/'
    r'|AppData(?:\\\\|\\|/)'
    r'|OneDrive(?:\\\\|\\|/| - )'
    r'|Dropbox(?:\\\\|\\|/)',
    re.IGNORECASE)
EMAIL = re.compile(r'[A-Za-z0-9._%+-]+@[A-Za-z0-9-]+(?:\.[A-Za-z0-9-]+)*\.[A-Za-z]{2,}')
ALLOWED_EMAIL = re.compile(r'(?:^|[.+@])noreply(?:[.@]|$)|@users\.noreply\.github\.com$'
                           r'|@example\.(?:com|org|net)$', re.IGNORECASE)
SELF = '.github/scripts/check_public.py'  # describes the patterns, so it is not checked
SECRET = re.compile(
    r'gh[pousr]_[A-Za-z0-9]{30,}|github_pat_[A-Za-z0-9_]{30,}|sk-[A-Za-z0-9_-]{30,}'
    r'|AKIA[0-9A-Z]{16}|xox[abprs]-[A-Za-z0-9-]{10,}|-----BEGIN [A-Z ]*PRIVATE KEY-----')


def git(*args):
    return subprocess.run(['git', *args], check=True, capture_output=True).stdout


def check_files():
    found = []
    for path in git('ls-files', '-z').decode('utf-8').split('\0'):
        if not path or path == SELF:
            continue
        try:
            with open(path, 'rb') as fh:
                data = fh.read()
        except OSError:
            continue
        if b'\0' in data[:8192]:
            continue
        text = data.decode('utf-8', errors='replace')
        for n, line in enumerate(text.splitlines(), 1):
            for m in PATHS.finditer(line):
                found.append(f'{path}:{n}: local path: {line[max(0, m.start() - 20):m.end() + 40].strip()}')
            for m in EMAIL.finditer(line):
                if not ALLOWED_EMAIL.search(m.group()):
                    found.append(f'{path}:{n}: email address: {m.group()}')
            if SECRET.search(line):
                found.append(f'{path}:{n}: something that looks like a credential (not shown)')
    return found


def check_history():
    found = []
    log = git('log', '--all', '--format=%h%x00%ae%x00%ce').decode('utf-8')
    for line in log.splitlines():
        sha, author, committer = line.split('\0')
        for role, addr in (('author', author), ('committer', committer)):
            if not ALLOWED_EMAIL.search(addr):
                found.append(f'commit {sha}: the {role} address is not a noreply address')
    return found


def main():
    found = check_files()
    if '--history' in sys.argv[1:]:
        found += check_history()
    for f in found:
        print(f)
    if found:
        print(f'{len(found)} problems: the repository is public, so remove them before pushing.')
        sys.exit(1)
    print('No local paths, email addresses or credentials found.')


if __name__ == '__main__':
    main()
