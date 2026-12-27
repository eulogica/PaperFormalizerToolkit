"""Compare Lean's axioms for the linked declarations with what the pages of modernmath/ say.

Reads the output of tools/axiom-check.ps1 (formal/axioms/output/) and writes
formal/axioms/REPORT.md. For every page and every toolkit declaration it links to, it reports:

* declarations that Lean could not check (not built, unknown name, no output);
* declarations that depend on `sorryAx`, or on `Lean.ofReduceBool` or `Lean.trustCompiler`;
* axioms beyond Lean's standard three (propext, Classical.choice, Quot.sound) that a declaration
  depends on but that the page never names;
* link notes in formal/links/ that say "no axioms" for a declaration that depends on one;
* links of the categories `same`, `general` and `partial` whose declaration depends on an axiom
  that states the result itself (or on an axiom behind the result's own `statement` link);
* links of the category `statement` (assumed, not proved) whose declaration rests on no axiom,
  so that the cited result enters as a hypothesis (listed for review, not counted as a problem).

Exits with status 1 if anything is found under the first four headings.
Run:  python3 modernmath/tools/axiom_compare.py
"""
import collections
import glob
import os
import re
import sys

import yaml

HERE = os.path.dirname(os.path.abspath(__file__))
MM = os.path.dirname(HERE)
AX = os.path.join(MM, 'formal', 'axioms')
OUT = os.path.join(AX, 'output')
STANDARD = {'propext', 'Classical.choice', 'Quot.sound'}
NATIVE = {'Lean.ofReduceBool', 'Lean.trustCompiler'}
RESULT = re.compile(r"'([^\n]+?)' depends on axioms: \[(.*?)\]", re.S)
NONE = re.compile(r"'([^\n]+?)' does not depend on any axioms")
ERROR = re.compile(r'^.*?:(\d+):(\d+): error: (.*)$', re.M)
PRINT = re.compile(r'^#print axioms (\S+) -- (\S+)\s*$')
NO_AXIOM_NOTE = re.compile(r'\bno axioms?\b|\bdeclares no axioms\b|\bwithout axioms\b', re.I)


def read(path):
    with open(path, encoding='utf-8-sig') as fh:
        return fh.read()


def check_lines(lean_file):
    """Line number -> declaration name, for the #print axioms lines of a check file."""
    out = {}
    for i, line in enumerate(read(lean_file).split('\n'), 1):
        m = PRINT.match(line)
        if m:
            out[i] = m.group(1)
    return out


def parse_outputs():
    """Name -> {'axioms': [...]} or {'error': message}."""
    results = {}
    pairs = []
    for txt in sorted(glob.glob(os.path.join(OUT, '*.txt'))):
        if os.path.basename(txt).startswith('run'):
            continue
        group = os.path.splitext(os.path.basename(txt))[0]
        pairs.append((txt, os.path.join(AX, f'Check{group}.lean')))
    for txt in sorted(glob.glob(os.path.join(OUT, '*', '*.txt'))):
        if os.path.basename(txt) != 'done.txt':
            pairs.append((txt, txt[:-4] + '.lean'))
    for txt, lean in pairs:
        text = read(txt)
        lines = check_lines(lean) if os.path.exists(lean) else {}
        if text.startswith('BUILD FAILED'):
            for name in lines.values():
                results.setdefault(name, {'error': 'its module did not build'})
            continue
        for m in RESULT.finditer(text):
            axioms = [a.strip() for a in m.group(2).replace('\n', ' ').split(',') if a.strip()]
            results[m.group(1)] = {'axioms': axioms}
        for m in NONE.finditer(text):
            results[m.group(1)] = {'axioms': []}
        for m in ERROR.finditer(text):
            name = lines.get(int(m.group(1)))
            if name and name not in results:
                results[name] = {'error': m.group(3).strip()}
            elif not name:
                for n in lines.values():
                    results.setdefault(n, {'error': m.group(3).strip()})
    return results


def pages():
    """Page stem -> (LaTeX text, MyST text, set of labels)."""
    out = {}
    for tex in sorted(glob.glob(os.path.join(MM, 'latex', 'entries', '*', '*.tex'))):
        rel = os.path.relpath(tex, os.path.join(MM, 'latex', 'entries'))[:-4]
        md = os.path.join(MM, 'myst', rel + '.md')
        t = read(tex)
        out[rel] = (t, read(md) if os.path.exists(md) else '', set(re.findall(r'\\label\{([^}]*)\}', t)))
    return out


def names_in(text, name):
    """Whether a page names the declaration `name`, in full or by its last components
    (`A.B.c` counts as named by `A.B.c`, `B.c` or `c`)."""
    plain = text.replace('\\_', '_')
    parts = name.split('.')
    for form in {'.'.join(parts[i:]) for i in range(len(parts))}:
        if re.search(r'(?<![\w.])' + re.escape(form) + r'(?![\w\'])', plain):
            return True
    return False


def main():
    if not os.path.isdir(OUT):
        sys.exit(f'No Lean output in {OUT}: run tools/axiom-check.ps1 first.')
    results = parse_outputs()
    run = '\n\n'.join(read(f).strip() for f in sorted(glob.glob(os.path.join(OUT, 'run*.txt'))))
    links = {}
    for f in sorted(glob.glob(os.path.join(MM, 'formal', 'links', '*.yaml'))):
        links.update(yaml.safe_load(read(f)) or {})
    report, problems = [], 0
    report.append('# Axioms of the linked declarations, as Lean reports them\n')
    report.append('Written by `modernmath/tools/axiom_compare.py` from the output of '
                  '`modernmath/tools/axiom-check.ps1` in `formal/axioms/output/`. Lean\'s standard '
                  'axioms (`propext`, `Classical.choice`, `Quot.sound`) are not listed.\n')
    if run:
        report.append('```\n' + run.strip() + '\n```\n')
    rows, details = [], []
    for stem, (tex, md, labels) in pages().items():
        text = tex + '\n' + md
        decls = []
        for label in sorted(labels):
            for it in links.get(label) or []:
                if it.get('source') == 'paperformalizertoolkit':
                    names = it['decl'] if isinstance(it['decl'], list) else [it['decl']]
                    decls += [(label, n, it['match'], it.get('note') or '') for n in names]
        if not decls:
            continue
        unchecked, sorry, native, undisclosed, notes, not_axiom = [], [], [], collections.defaultdict(set), [], []
        circular = []
        used = collections.Counter()
        # For each label, the last name components of the declarations that assume its statement,
        # and of the axioms those rest on: a proof of the statement must not use any of them.
        assumed = collections.defaultdict(set)
        for label, name, match, note in decls:
            if match == 'statement':
                assumed[label].add(name.split('.')[-1])
                r = results.get(name) or {}
                assumed[label] |= {a.split('.')[-1] for a in r.get('axioms', []) if a not in STANDARD}
        for label, name, match, note in decls:
            r = results.get(name)
            if r is None or 'error' in r:
                unchecked.append((label, name, r['error'] if r else 'no output'))
                continue
            extra = [a for a in r['axioms'] if a not in STANDARD]
            if 'sorryAx' in extra:
                sorry.append((label, name))
            for a in extra:
                if a in NATIVE:
                    native.append((label, name, a))
            if match == 'statement' and not extra:
                not_axiom.append((label, name))
            for a in extra:
                used[a] += 1
                if a != 'sorryAx' and not names_in(text, a):
                    undisclosed[a].add(label)
            if match != 'statement' and extra and NO_AXIOM_NOTE.search(note):
                notes.append((label, name, extra))
            if match in ('same', 'general', 'partial'):
                own = sorted(a for a in extra if a.split('.')[-1] in assumed[label])
                if own:
                    circular.append((label, name, match, own))
        n_problems = (len(unchecked) + len(sorry) + len(native) + len(undisclosed) + len(notes)
                      + len(circular))
        problems += n_problems
        rows.append(f'| `{stem}` | {len(decls)} | {len(decls) - len(unchecked)} | {len(sorry)} | '
                    f'{len(used)} | {len(undisclosed)} | {len(notes)} | {len(circular)} | '
                    f'{len(not_axiom)} |')
        d = [f'\n## `{stem}`\n']
        if not n_problems and not not_axiom:
            d.append('No problems.\n')
        if unchecked:
            d.append('Not checked by Lean:\n')
            d += [f'* `{n}` ({l}): {e}' for l, n, e in unchecked]
            d.append('')
        if sorry:
            d.append('Depend on `sorryAx`:\n')
            d += [f'* `{n}` ({l})' for l, n in sorry]
            d.append('')
        if native:
            d.append('Depend on native computation:\n')
            d += [f'* `{n}` ({l}): `{a}`' for l, n, a in native]
            d.append('')
        if undisclosed:
            d.append('Axioms that linked declarations depend on but the page does not name:\n')
            d += [f'* `{a}`, used for {", ".join(sorted(ls))}' for a, ls in sorted(undisclosed.items())]
            d.append('')
        if notes:
            d.append('Link notes that say "no axioms" for a declaration that depends on one:\n')
            d += [f'* `{n}` ({l}): {", ".join(f"`{a}`" for a in ax)}' for l, n, ax in notes]
            d.append('')
        if circular:
            d.append('Links that present a declaration as a proof of the result although it depends '
                     'on an axiom stating that result (or one the result\'s own statement rests on):\n')
            d += [f'* `{n}` ({l}, match `{m}`): {", ".join(f"`{a}`" for a in ax)}'
                  for l, n, m, ax in circular]
            d.append('')
        if not_axiom:
            d.append('Links "assumed, not proved" whose declaration rests on no axiom, so that the '
                     'cited result enters as a hypothesis (the page should say so):\n')
            d += [f'* `{n}` ({l})' for l, n in not_axiom]
            d.append('')
        if used:
            d.append('Axioms beyond the standard ones, with the number of linked declarations '
                     'that depend on each:\n')
            d += [f'* `{a}`: {k}' for a, k in sorted(used.items())]
        details.append('\n'.join(d))
    report.append('| page | linked | checked | with `sorryAx` | other axioms used | not named on '
                  'the page | "no axioms" notes contradicted | proofs from their own statement | '
                  'assumed as hypotheses |')
    report.append('| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |')
    report += rows
    report += details
    with open(os.path.join(AX, 'REPORT.md'), 'w', encoding='utf-8', newline='\n') as fh:
        fh.write('\n'.join(report).rstrip() + '\n')
    print(f'{len(results)} declarations in the output; {problems} problems; see formal/axioms/REPORT.md')
    sys.exit(1 if problems else 0)


if __name__ == '__main__':
    main()
