"""Write the formalisation of one paper as a Lean project of its own.

For the papers of formal/papers.yaml. The project holds the modules that the paper's root module
needs, with their module names, taken from the commit of the toolkit that the pages link to; the
licences and provenance notes of vendored code; a lakefile with the toolkit's Mathlib pin; a
README that lists the results of the paper with their Lean declarations; and Check.lean, which
prints the axioms of these declarations and searches the whole project for others. The list comes
from the page of the paper and its link records, so run tools/lean_links.py first.
Run:  python3 modernmath/tools/export_paper.py <paper> <output folder>
Then build the project and save the output of Check.lean as axioms.txt (see the README it writes).
"""
import json
import os
import re
import subprocess
import sys

import yaml

HERE = os.path.dirname(os.path.abspath(__file__))
MM = os.path.dirname(HERE)
ROOT = os.path.dirname(MM)
OWN = 'paperformalizertoolkit'
IMPORT = re.compile(r'^\s*(?:public\s+)?(?:meta\s+)?import\s+(?:all\s+)?([\w.]+)', re.M)
KINDS = 'definition|theorem|proposition|lemma|corollary|remark|example'
STATEMENT = re.compile(r'\\begin\{(%s)\}(.*?)\\label\{([^}]*)\}' % KINDS)
CITE = re.compile(r'\\cite(?:\[((?:[^\[\]{}]|\{[^{}]*\})*)\])?\{([^}]*)\}')
NOTICE = re.compile(r'(LICENSE|PORTING|PROVENANCE|provenance|upstream-verified)')


def read(*path):
    with open(os.path.join(*path), encoding='utf-8') as fh:
        return fh.read()


def git(*args):
    return subprocess.run(['git', '-C', ROOT, *args], check=True, stdout=subprocess.PIPE).stdout


def plain(tex, names):
    """A statement's title as plain text, with its citations written out."""
    tex = CITE.sub(lambda m: '%s, %s' % (names[m.group(2)], m.group(1)) if m.group(1) else names[m.group(2)], tex)
    for a, b in [(r"\'e", 'é'), (r'\`e', 'è'), (r"\'n", 'ń'), (r'\"u', 'ü'), (r'\"o', 'ö'), (r'\varphi', 'φ'), (r'\Gamma', 'Γ'),
                 (r'\mathfrak', ''), (r'\mathcal', ''), (r'\mathrm', ''), (r'\mathbb', ''), (r'\pi', 'π'),
                 (r'\sigma', 'σ'), (r'\tau', 'τ'), (r'\,', ' '), ('--', '–'), ('~', ' '), ('``', '"'), ("''", '"')]:
        tex = tex.replace(a, b)
    return re.sub(r'[\\${}]', '', tex).strip()


def bib_names():
    """Citation key -> "Authors (year)"."""
    out = {}
    for m in re.finditer(r'^@\w+\{([^,]+),(.*?)^\}', read(MM, 'references', 'references.bib'), re.M | re.S):
        def field(name):
            f = re.search(r'^\s*%s\s*=\s*(.*?),?\s*$' % name, m.group(2), re.M)
            return f.group(1).strip().strip(',').strip('{}"') if f else ''
        people = [p.split(',')[0].strip() for p in (field('author') or field('editor')).split(' and ')]
        who = people[0] if len(people) == 1 else ', '.join(people[:-1]) + ' and ' + people[-1]
        out[m.group(1).strip()] = '%s (%s)' % (plain(who, {}), field('year'))
    return out


def rows(paper):
    """(numbered, cited, further): (what, kind, [(note, [declaration, ...]), ...]) for each statement."""
    tex = read(MM, 'latex', 'entries', paper['page'] + '.tex')
    links = yaml.safe_load(read(MM, 'formal', 'links', paper['page'].split('/')[0] + '.yaml'))
    names, numbers = bib_names(), paper.get('numbers', {})
    numbered, cited, further = [], [], []
    for m in STATEMENT.finditer(tex):
        kind, head, label = m.groups()
        found = []
        for it in links.get(label) or ():
            if it['source'] == OWN and it['match'] in ('same', 'general', 'definition', 'partial'):
                decl = it['decl'] if isinstance(it['decl'], list) else [it['decl']]
                found.append(('part' if it['match'] == 'partial' else '', decl))
        if not found:
            continue
        cites = CITE.findall(head)
        title = paper.get('titles', {}).get(label) or plain(CITE.sub('', head).strip().strip('[]'), names)
        own = [where for where, key in cites if key == paper['cite']]
        if label in numbers or own:
            where = numbers.get(label) or plain(own[0], names)
            numbered.append((where + (': ' + title if title else ''), kind, found))
        elif cites:
            source = '; '.join(names[k] + (', ' + plain(w, names) if w else '') for w, k in cites)
            cited.append((source + (': ' + title if title else ''), kind, found))
        else:
            further.append((title, kind, found))
        if not title and (not cites and label not in numbers or own and not re.match(r'(%s|Fact)\b' % KINDS, own[0], re.I)):
            print(f'{label}: no title in formal/papers.yaml', file=sys.stderr)
    # in the order of the paper's numbers, the appendices last; what is only placed in a section
    # comes first in it
    def place(row):
        part, numbers = re.search(r'(?:\b([A-Z])\.)?(\d+(?:\.\d+)*)', row[0]).groups()
        return [part or ''] + [int(n) for n in numbers.split('.')]
    numbered.sort(key=place)
    return numbered, cited, further


def closure(commit, root):
    """The files of the project's modules that `root` needs, at that commit."""
    tracked = set(git('ls-tree', '-r', '--name-only', commit, 'Papers', 'Toolkit').decode().split('\n'))
    files, stack = {}, [root]
    while stack:
        path = stack.pop().replace('.', '/') + '.lean'
        if path in files or path not in tracked:
            continue
        files[path] = git('show', f'{commit}:{path}')
        stack += IMPORT.findall(files[path].decode())
    folders = set()
    for path in files:
        while '/' in path:
            path = path.rsplit('/', 1)[0]
            folders.add(path)
    for path in tracked - set(files):
        if '/' not in path or path.endswith('.lean') or path.rsplit('/', 1)[0] not in folders:
            continue
        name = path.rsplit('/', 1)[1]
        stem = path.replace('-LICENSE.txt', '.lean')
        if NOTICE.search(name) and (stem == path or stem in files):
            files[path] = git('show', f'{commit}:{path}')
    return files


def table(items, loc, prefix, first):
    lines = [f'| {first} | Lean declaration | file |', '| --- | --- | --- |']
    for what, _, found in items:
        for note, decl in found:
            shown = ' and '.join(f'`{d.removeprefix(prefix)}`' for d in decl)
            files = ', '.join(dict.fromkeys(f"[{loc[d]['file'].rsplit('/', 1)[1]}]({loc[d]['file']})" for d in decl))
            lines.append(f"| {what.replace('|', chr(92) + '|')} | {shown}{' (part of the statement)' if note else ''} | {files} |")
            what = ''
    return '\n'.join(lines)


def main():
    if len(sys.argv) != 3:
        sys.exit(__doc__)
    slug, out = sys.argv[1:]
    paper = yaml.safe_load(read(MM, 'formal', 'papers.yaml'))[slug]
    source = yaml.safe_load(read(MM, 'formal', 'sources.yaml'))[OWN]
    commit = source['commit']
    loc = json.loads(read(MM, 'formal', 'data', 'locations.json'))[OWN]
    files = closure(commit, paper['root'])
    numbered, cited, further = rows(paper)
    decls = list(dict.fromkeys(d for part in (numbered, cited, further) for _, _, f in part for _, ds in f for d in ds))
    missing = [d for d in decls if loc[d]['file'] not in files]
    if missing:
        sys.exit(f'not in the modules of {paper["root"]}: {missing}')
    if os.path.exists(out) and os.listdir(out):
        sys.exit(f'{out} is not empty')

    def write(path, text):
        path = os.path.join(out, path)
        os.makedirs(os.path.dirname(path), exist_ok=True)
        with open(path, 'wb') as fh:
            fh.write(text if isinstance(text, bytes) else text.encode())

    for path, text in files.items():
        write(path, text)
    for path in ('LICENSE', 'lean-toolchain'):
        write(path, git('show', f'{commit}:{path}'))
    name = paper['folder'].replace('-', '_')  # lake reads it as a Lean name
    manifest = json.loads(git('show', f'{commit}:lake-manifest.json'))
    manifest['name'] = name
    write('lake-manifest.json', json.dumps(manifest, indent=1) + '\n')
    lakefile = git('show', f'{commit}:lakefile.toml').decode()
    options = re.search(r'^\[leanOptions\]\n(?:.+\n)+', lakefile, re.M).group(0)
    mathlib = re.search(r'^\[\[require\]\]\nname = "mathlib"\n(?:.+\n)+', lakefile, re.M).group(0)
    write('Papers.lean', f'module\n\npublic import {paper["root"]}\n\n/-! The formalisation of the paper; see README.md. -/\n')
    libs = '[[lean_lib]]\nname = "Papers"\nrequiresModuleSystem = true\n'
    if any(f.startswith('Toolkit/') for f in files):
        libs += '\n[[lean_lib]]\nname = "Toolkit"\nrequiresModuleSystem = true\n'
    write('lakefile.toml', f'name = "{name}"\nversion = "1.0.0"\nlicense = "Apache-2.0"\n'
                           f'defaultTargets = ["Papers"]\n\n{options}\n{mathlib}\n{libs}')
    check = [f'import {paper["root"]}', 'import Lean', '',
             '/-! The axioms behind the results listed in README.md, and a search of the whole project. -/', '']
    check += [f'#print axioms {d}' for d in decls]
    check += ['', 'open Lean Elab Command', '',
              '-- Counts the declarations of the project and lists those that use an axiom other than',
              '-- `propext`, `Classical.choice` and `Quot.sound`, which are the axioms of Lean itself.',
              'run_cmd do', '  let env ← getEnv', '  let mut count : Nat := 0', '  let mut others : Array Name := #[]',
              '  for (n, _) in env.constants.map₁.toList do', '    if let some m := env.getModuleFor? n then',
              '      if (`Papers).isPrefixOf m || (`Toolkit).isPrefixOf m then', '        count := count + 1',
              '        let used ← liftCoreM (collectAxioms n)',
              '        unless used.all (· ∈ [``propext, ``Classical.choice, ``Quot.sound]) do',
              '          others := others.push n',
              '  logInfo s!"{count} declarations in the project; using other axioms: {others.toList}"', '']
    write('Check.lean', '\n'.join(check))

    prefix = paper['root'] + '.'
    vendored = sorted({p.rsplit('/', 1)[0] for p in files if '/' in p and p.rsplit('/', 1)[1] in ('LICENSE', 'LICENSE.txt')}
                      | {p for p in files if p.endswith('-LICENSE.txt')})
    modules = sum(p.endswith('.lean') for p in files)
    text = [f'# Lean formalisation of "{paper["title"]}"', '',
            f'{paper["authors"]}. {paper["record"]}. The Lean code follows {paper["follows"]}.', '',
            f'This is a Lean 4 project with {modules} modules, built on Mathlib. It proves the results of the paper, and also the published results that the proofs use, in the form in which they are used. It contains no `sorry` and declares no axioms. Every theorem depends only on the three standard axioms of Lean, `propext`, `Classical.choice` and `Quot.sound`. The file `axioms.txt` is the output of the check described below.', '',
            '## How to check it', '',
            'Install [elan](https://github.com/leanprover/elan), the Lean version manager. In this folder run', '',
            '```', 'lake exe cache get', 'lake build', 'lake env lean Check.lean', '```', '',
            f'The first command downloads a compiled copy of Mathlib, and the second one checks the formalisation. The third one prints the axioms behind each result listed below and searches the whole project for other axioms. Lean {source["lean"].split(":v")[1]} and Mathlib `{source["mathlib"][:7]}` are fixed in `lean-toolchain`, `lakefile.toml` and `lake-manifest.json`, and elan installs the right version of Lean.', '',
            '## The results of the paper', '',
            f'Names are in the namespace `{paper["root"]}`, unless they start with `Papers.` or `Toolkit.`. Each declaration has a description in words in its file.', '',
            table(numbered, loc, prefix, 'paper'), '']
    if cited:
        text += ['## Published results that the proofs use', '', table(cited, loc, prefix, 'source'), '']
    if further:
        text += ['## Further definitions and facts', '', table(further, loc, prefix, 'notion or fact'), '']
    text += ['## How the Lean statements differ from the paper', ''] + [f'- {n}' for n in paper['notes']] + ['']
    text += ['## Origin and licence', '',
             f'The files come from commit `{commit}` of [eulogica/PaperFormalizerToolkit]({source["repository"]}), where the formalisation is developed. The folder `modernmath` of that repository has a page with the results of the paper, and further pages with proofs in words of the published results used here. The formalisation was prepared with AI assistance (Claude, by Anthropic). It is distributed under the Apache License 2.0; see `LICENSE`.']
    if vendored:
        text += ['', 'Some files are adapted from other projects under the same licence. Their licence and a note on their origin are kept next to them:', '']
        text += [f'- `{v}`' for v in vendored]
    write('README.md', '\n'.join(text) + '\n')
    print(f'{out}: {len(files)} files of {paper["root"]}, {modules} modules, {len(decls)} declarations listed')


if __name__ == '__main__':
    main()
