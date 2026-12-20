"""Check the entries of modernmath/: labels, dependencies, references and citations.

* every section and statement has exactly one label, unique across the entries;
* every label in \\uses and \\ref exists; no statement depends on itself through \\uses;
* a proof does not list its own statement;
* every cited key is in references/*.bib;
* the MyST twins exist and carry the same labels.
Run:  python3 modernmath/tools/check.py
"""
import glob
import os
import re
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
MM = os.path.dirname(HERE)
ENVS = 'definition|theorem|proposition|lemma|corollary|remark|example'


def main():
    errors, labels, uses, owner = [], {}, {}, {}
    bibkeys = set()
    for b in glob.glob(os.path.join(MM, 'references', '*.bib')):
        bibkeys |= set(re.findall(r'@\w+\{([^,\s]+),', open(b, encoding='utf-8').read()))
    texts = {}
    for path in sorted(glob.glob(os.path.join(MM, 'latex', 'entries', '*', '*.tex'))):
        rel = os.path.relpath(path, MM)
        t = open(path, encoding='utf-8').read()
        t = '\n'.join(l for l in t.split('\n') if not l.lstrip().startswith('%'))
        texts[rel] = t
        for m in re.finditer(r'\\label\{([^}]*)\}', t):
            if m.group(1) in labels:
                errors.append(f'{rel}: label {m.group(1)} also in {labels[m.group(1)]}')
            labels[m.group(1)] = rel
        # statements and their \uses
        for m in re.finditer(r'\\begin\{(' + ENVS + r')\}(.*?)\\end\{\1\}', t, re.S):
            body = m.group(2)
            ls = re.findall(r'\\label\{([^}]*)\}', body)
            if len(ls) != 1:
                errors.append(f'{rel}: a {m.group(1)} with {len(ls)} labels: {body[:80]!r}')
                continue
            u = re.search(r'\\uses\{([^}]*)\}', body)
            uses[ls[0]] = [x.strip() for x in u.group(1).split(',') if x.strip()] if u else []
        # proofs: the statement they follow
        for m in re.finditer(r'\\label\{([^}]*)\}((?:(?!\\label\{).)*?)\\begin\{proof\}(.*?)\\end\{proof\}', t, re.S):
            u = re.search(r'\\uses\{([^}]*)\}', m.group(3))
            pl = [x.strip() for x in u.group(1).split(',') if x.strip()] if u else []
            if m.group(1) in pl:
                errors.append(f'{rel}: the proof of {m.group(1)} lists its own statement')
            owner.setdefault(m.group(1), []).extend(pl)
        for k in re.findall(r'\\cite(?:\[[^\]]*\])?\{([^}]*)\}', t):
            for key in k.split(','):
                if key.strip() not in bibkeys:
                    errors.append(f'{rel}: citation key {key.strip()} not in references/')
    for rel, t in texts.items():
        for m in re.finditer(r'\\(?:uses|ref)\{([^}]*)\}', t):
            for x in m.group(1).split(','):
                if x.strip() and x.strip() not in labels:
                    errors.append(f'{rel}: unknown label {x.strip()}')
    # cycles through \uses of statements and proofs
    graph = {k: set(v) | set(owner.get(k, [])) for k, v in uses.items()}
    state = {}

    def visit(v, path):
        state[v] = 1
        for w in graph.get(v, ()):
            if state.get(w) == 1:
                errors.append('cycle: ' + ' -> '.join(path[path.index(w):] + [w]) if w in path else f'cycle at {w}')
            elif w not in state:
                visit(w, path + [w])
        state[v] = 2
    sys.setrecursionlimit(10000)
    for v in graph:
        if v not in state:
            visit(v, [v])
    # MyST twins
    for rel in texts:
        area, name = rel.split(os.sep)[-2], os.path.splitext(os.path.basename(rel))[0]
        md = os.path.join(MM, 'myst', area, name + '.md')
        if not os.path.exists(md):
            errors.append(f'{rel}: no MyST twin')
            continue
        mt = open(md, encoding='utf-8').read()
        tl = {l.replace(':', '-', 1) for l, r in labels.items() if r == rel}
        ml = set(re.findall(r'^:label: (\S+)', mt, re.M)) | set(re.findall(r'^\((\S+)\)=$', mt, re.M))
        if tl != ml:
            errors.append(f'{md}: labels differ from the LaTeX twin: {sorted(tl ^ ml)[:10]}')
        if os.path.getsize(md) > 250 * 1024:
            errors.append(f'{md}: over 250 KB')
    stmts = len(uses)
    for e in errors:
        print('error:', e)
    print(f'{len(texts)} entries, {stmts} statements, {len(labels)} labels, {len(errors)} errors')
    sys.exit(1 if errors else 0)


if __name__ == '__main__':
    main()
