"""Write modernmath/INDEX.md: for every formalised result, its page and its Lean declarations.

For each page of modernmath/ the index lists the statements that carry a link to Lean code, in the
order of the page, with a link to the statement in the MyST version, how the formalisation covers
it, and a permanent link to each declaration. The statements come from the MyST pages, the
declarations from formal/links/ and their locations from formal/data/locations.json, so run
tools/lean_links.py and tools/tex2myst.py first. A proof counts as conditional ("proved from assumed
results") if Lean's output in formal/axioms/output/ shows an axiom beyond the standard three, or if
the link note names, in backquotes, a hypothesis that another link records as assumed.
Run:  python3 modernmath/tools/result_index.py
"""
import collections
import glob
import json
import os
import re

import yaml

import axiom_compare

HERE = os.path.dirname(os.path.abspath(__file__))
MM = os.path.dirname(HERE)
OWN = 'paperformalizertoolkit'
PROVED, FROM, PART = 'proved', 'proved from assumed results', 'proved in part'
COLUMNS = (PROVED, FROM, PART, 'defined', 'assumed', 'stated', 'related code')
# How a statement is covered, from its best link: the first category that occurs.
STATUS = [('same', PROVED), ('general', PROVED), ('definition', 'defined'), ('partial', PART),
          ('statement', 'assumed'), ('stated', 'stated'), ('related', 'related code')]
HEAD = re.compile(r'^:::\{prf:(\w+)\}\s*(.*)$')
LABEL = re.compile(r'^:label:\s*(\S+)\s*$')


def read(path):
    with open(path, encoding='utf-8') as fh:
        return fh.read()


def statements(md):
    """(line number, kind, title, label) for every labelled statement of a MyST page."""
    lines = md.split('\n')
    for i, line in enumerate(lines):
        m = HEAD.match(line)
        if m and i + 1 < len(lines):
            lab = LABEL.match(lines[i + 1])
            if lab:
                yield i + 1, m.group(1), m.group(2).strip(), lab.group(1)


def plain(title):
    title = re.sub(r'\{cite\}`([^`]*)`', r'\1', title)
    return title.replace('|', r'\|')


def main():
    locations = json.loads(read(os.path.join(MM, 'formal', 'data', 'locations.json')))
    links = {}
    for f in sorted(glob.glob(os.path.join(MM, 'formal', 'links', '*.yaml'))):
        links.update(yaml.safe_load(read(f)) or {})
    axioms = {name: set(r.get('axioms', ())) - axiom_compare.STANDARD
              for name, r in axiom_compare.parse_outputs().items()}
    hypotheses = {d.split('.')[-1] for items in links.values() for it in items if it['match'] == 'statement'
                  for d in (it['decl'] if isinstance(it['decl'], list) else [it['decl']])}
    sections, table, total = [], [], collections.Counter()
    for path in sorted(glob.glob(os.path.join(MM, 'myst', '*', '*.md'))):
        md = read(path)
        rel = os.path.relpath(path, MM).replace(os.sep, '/')
        title = re.search(r'^# (.*)$', md, re.M).group(1)
        rows, count = [], collections.Counter()
        for line, kind, name, label in statements(md):
            key = label.replace('-', ':', 1)
            items = links.get(key)
            if not items:
                continue
            found = {it['match'] for it in items}
            status = next(word for match, word in STATUS if match in found)
            if status == PROVED:
                for it in items:
                    if it['match'] not in ('same', 'general') or it['source'] != OWN:
                        continue
                    names = it['decl'] if isinstance(it['decl'], list) else [it['decl']]
                    quoted = {q.split('.')[-1] for q in re.findall(r'`([^`]*)`', it.get('note') or '')}
                    if any(axioms.get(d) for d in names) or quoted & hypotheses:
                        status = FROM
            count[status] += 1
            decls = []
            for it in items:
                for d in it['decl'] if isinstance(it['decl'], list) else [it['decl']]:
                    where = locations[it['source']][d]
                    short = d.split('.')[-1]
                    note = '' if it['match'] != 'statement' or status == 'assumed' else ' (assumed)'
                    decls.append(f"[`{short}`]({where['url']}){note}")
            text = kind.capitalize() + (': ' + plain(name) if name else '')
            rows.append(f'| [{label}]({rel}?plain=1#L{line}) | {text} | {status} | {", ".join(decls)} |')
        total.update(count)
        anchor = re.sub(r'[^\w\- ]', '', title.lower()).replace(' ', '-')
        cells = ' | '.join(str(count[s]) for s in COLUMNS)
        table.append(f'| [{title}](#{anchor}) | {cells} |')
        sections.append(f'## {title}\n\nPage: [{rel}]({rel})\n\n| statement | what it is | formalisation | Lean |\n'
                        '| --- | --- | --- | --- |\n' + '\n'.join(rows) + '\n')
    cells = ' | '.join(str(total[s]) for s in COLUMNS)
    head = f'''# Index of the formalised results

Written by `modernmath/tools/result_index.py`. For every statement that links to Lean code, the index gives its place on a page and the Lean declarations. The first column leads to the statement in the MyST version of the page, and the last to the declarations at the pinned commits.

* **proved**: a Lean theorem states the result, possibly in a more general form, and its proof uses only Lean and Mathlib;
* **proved from assumed results**: a Lean theorem states the result, and its proof uses published results that the formalisation assumes;
* **proved in part**: Lean proves part of the result, or a special case;
* **defined**: the statement is a definition, and Lean contains the same definition;
* **assumed**: a published result that enters the formalisation as an axiom or as a hypothesis, without a proof;
* **stated**: a published result that Lean only states, without a proof, and that no linked declaration depends on;
* **related code**: Lean contains a related statement, which differs from the one on the page.

The formalisation note at the end of each page and [`formal/axioms/REPORT.md`](formal/axioms/REPORT.md) say which assumed results a page uses.

| page | proved | proved from assumed results | proved in part | defined | assumed | stated | related code |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
''' + '\n'.join(table) + f'\n| **All pages** | {cells} |\n'
    with open(os.path.join(MM, 'INDEX.md'), 'w', encoding='utf-8', newline='\n') as fh:
        fh.write(head + '\n' + '\n'.join(sections))
    print(f'{sum(total.values())} statements in {len(table)} pages:', dict(total))


if __name__ == '__main__':
    main()
