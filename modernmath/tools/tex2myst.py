"""Write the MyST twin myst/<area>/<entry>.md of every latex/entries/<area>/<entry>.tex.

The entries are written in LaTeX, in the subset described in modernmath/README.md;
this converter gives the MyST version the same wording, statement order and proofs,
in the syntax of ModernMath's MyST sources (prf directives, {prf:ref}, {cite}).
Run:  python3 modernmath/tools/tex2myst.py
"""
import glob
import os
import re
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from lean_index import LEAN_UNICODE  # noqa: E402

HERE = os.path.dirname(os.path.abspath(__file__))
MM = os.path.dirname(HERE)
ENVS = ('definition', 'theorem', 'proposition', 'lemma', 'corollary', 'remark', 'example', 'proof')
ACCENTS = {
    "\\'e": 'é', "\\'E": 'É', '\\`e': 'è', '\\"o': 'ö', '\\"u': 'ü', '\\"a': 'ä', "\\'a": 'á',
    "\\'o": 'ó', "\\'i": 'í', "\\'\\i": 'í', "\\'u": 'ú', "\\'c": 'ć', "\\'n": 'ń', "\\'s": 'ś',
    "\\'z": 'ź', '\\.z': 'ż', '\\l ': 'ł', '\\l{}': 'ł', '\\L ': 'Ł', '\\o ': 'ø', '\\o{}': 'ø',
    '\\v c': 'č', '\\v{c}': 'č', '\\v s': 'š', '\\v{s}': 'š', '\\v z': 'ž', '\\v{z}': 'ž',
    '\\v{r}': 'ř', '\\v{e}': 'ě', '\\c c': 'ç', '\\c{c}': 'ç', '\\aa ': 'å', '\\aa{}': 'å',
    '\\ae ': 'æ', '\\ae{}': 'æ', '\\ss ': 'ß', '\\ss{}': 'ß', '\\H o': 'ő', '\\H{o}': 'ő',
    '\\^o': 'ô', '\\^e': 'ê', '\\~n': 'ñ',
}


def braced(s, i):
    """Return (content, index after) of the {...} group starting at s[i] == '{'."""
    assert s[i] == '{', s[i:i + 40]
    depth = 0
    for j in range(i, len(s)):
        if s[j] == '{' and s[j - 1] != '\\':
            depth += 1
        elif s[j] == '}' and s[j - 1] != '\\':
            depth -= 1
            if depth == 0:
                return s[i + 1:j], j + 1
    raise ValueError('unbalanced braces: ' + s[i:i + 80])


def bracketed(s, i):
    depth = 0
    for j in range(i, len(s)):
        if s[j] in '[{':
            depth += 1
        elif s[j] in ']}':
            depth -= 1
            if depth == 0:
                return s[i + 1:j], j + 1
    raise ValueError('unbalanced brackets: ' + s[i:i + 80])


def myst_label(label):
    return label.replace(':', '-', 1)


def split_math(s):
    """Split s into (is_math, text) pieces; math keeps its delimiters converted to MyST."""
    pieces, i = [], 0
    pat = re.compile(r'\\\[|\\begin\{align\*\}|\$\$|\$')
    while True:
        m = pat.search(s, i)
        if not m:
            pieces.append((False, s[i:]))
            return pieces
        if m.start() > 0 and s[m.start() - 1] == '\\':
            pieces.append((False, s[i:m.end()]))
            i = m.end()
            continue
        pieces.append((False, s[i:m.start()]))
        tok = m.group(0)
        if tok == '\\[':
            j = s.index('\\]', m.end())
            pieces.append((True, '\n$$\n' + s[m.end():j].strip() + '\n$$\n'))
            i = j + 2
        elif tok == '\\begin{align*}':
            j = s.index('\\end{align*}', m.end())
            pieces.append((True, '\n$$\n\\begin{aligned}\n' + s[m.end():j].strip() + '\n\\end{aligned}\n$$\n'))
            i = j + len('\\end{align*}')
        elif tok == '$$':
            j = s.index('$$', m.end())
            pieces.append((True, '\n$$\n' + s[m.end():j].strip() + '\n$$\n'))
            i = j + 2
        else:
            j = m.end()
            while True:
                j = s.index('$', j)
                if s[j - 1] != '\\':
                    break
                j += 1
            pieces.append((True, s[m.start():j + 1]))
            i = j + 1


REFWORD = r'(?:Theorems?|Lemmas?|Propositions?|Corollar(?:y|ies)|Definitions?|Remarks?|Examples?|Sections?|Subsections?)'


def cite(loc, keys, paren=False):
    keys = ','.join(k.strip() for k in keys.split(','))
    if loc is None:
        return '{cite}`' + keys + '`'
    c = inline(loc) + ' of {cite}`' + keys + '`'
    return '(' + c + ')' if paren else c


def inline(t):
    """Convert the text (non-math) commands of t."""
    out, i = [], 0
    while i < len(t):
        if t.startswith('\\cite', i):
            j = i + 5
            loc = None
            if t[j] == '[':
                loc, j = bracketed(t, j)
            keys, j = braced(t, j)
            out.append(cite(loc, keys, paren=True))
            i = j
            continue
        m = re.match(r'(' + REFWORD + r')~\\ref\{([^}]*)\}', t[i:])
        if m or t.startswith('\\ref{', i):
            if m:
                label, j = m.group(2), i + m.end()
            else:
                label, j = braced(t, i + 4)
            if label.startswith('sec:'):
                out.append('[](#' + myst_label(label) + ')')
            else:
                out.append('{prf:ref}`' + myst_label(label) + '`')
            i = j
            continue
        for cmd, fmt in (('\\emph', '*{}*'), ('\\textit', '*{}*'), ('\\textbf', '**{}**')):
            if t.startswith(cmd + '{', i):
                c, j = braced(t, i + len(cmd))
                out.append(fmt.format(convert_text(c)))
                i = j
                break
        else:
            if t.startswith('\\texttt{', i):
                c, j = braced(t, i + 7)
                for u, tex in LEAN_UNICODE.items():
                    c = c.replace(tex, u)
                out.append('`' + c.replace('\\_', '_').replace('\\#', '#').replace('\\textbackslash{}', '\\') + '`')
                i = j
            elif t.startswith('\\href{', i):
                url, j = braced(t, i + 5)
                txt, j = braced(t, j)
                out.append('[' + convert_text(txt) + '](' + url + ')')
                i = j
            elif t.startswith('\\url{', i):
                url, j = braced(t, i + 4)
                out.append('<' + url + '>')
                i = j
            else:
                out.append(t[i])
                i += 1
    s = ''.join(out)
    s = s.replace('\\par\\noindent ', '\n').replace('\\noindent ', '').replace('\\par ', '\n')
    s = re.sub(r'\\S(?![A-Za-z])\s*', '§', s)
    for a, b in ACCENTS.items():
        s = s.replace(a, b).replace('{' + b + '}', b)
    s = (s.replace('---', '—').replace('--', '–').replace('``', '“').replace("''", '”')
         .replace('\\&', '&').replace('\\%', '%').replace('\\_', '_').replace('\\#', '#')
         .replace('\\ ', ' ').replace('~', ' '))
    return s


MARK = {'\\emph{': ('\x01', '\x02', '*'), '\\textit{': ('\x01', '\x02', '*'), '\\textbf{': ('\x03', '\x04', '**')}


def protect(t):
    """Replace \\emph{...}, \\textit{...} and \\textbf{...} whose argument contains maths by markers."""
    out, i = [], 0
    while i < len(t):
        for cmd, (a, b, _) in MARK.items():
            if t.startswith(cmd, i) and (i == 0 or t[i - 1] != '\\'):
                c, j = braced(t, i + len(cmd) - 1)
                if '$' in c:
                    out.append(a + protect(c) + b)
                    i = j
                    break
        else:
            out.append(t[i])
            i += 1
            continue
    return ''.join(out)


def convert_text(t):
    t = protect(t)
    s = ''.join(p if is_math else inline(p) for is_math, p in split_math(t))
    return s.replace('\x01', '*').replace('\x02', '*').replace('\x03', '**').replace('\x04', '**')


def header(opt):
    """Title of a prf directive from the optional argument of a LaTeX statement."""
    opt = opt.strip()
    m = re.fullmatch(r'(.*?)\s*\{?\\cite(?:\[((?:(?!\\cite).)*)\])?\{([^}]*)\}\}?', opt, re.S)
    if m and not re.search(r'\\cite', m.group(1)):
        name, loc, keys = m.group(1).strip().rstrip(','), m.group(2), m.group(3)
        c = cite(loc, keys)
        return (convert_text(name) + ', ' + c) if name else c
    return convert_text(re.sub(r'\{(\\cite(?:\[[^\]]*\])?\{[^}]*\})\}', r'\1', opt))


def convert(tex):
    lines_out = []
    title = None
    i = 0
    tex = tex.replace('\r\n', '\n')
    # drop \uses lines and comments except the formalisation note and lean-link markers
    kept = []
    for line in tex.split('\n'):
        s = line.strip()
        if s.startswith('%'):
            if s == '% formalisation-note':
                kept.append('% formalisation-note')
            continue
        line = re.sub(r'\\uses\{[^}]*\}', '', line)
        if line.strip() == '' and s != '':
            continue
        kept.append(line)
    tex = '\n'.join(kept)
    pos = 0
    pat = re.compile(r'\\(section|subsection|subsubsection)\*?\{|\\begin\{(' + '|'.join(ENVS) +
                     r'|itemize|enumerate)\}|\\end\{(' + '|'.join(ENVS) + r'|itemize|enumerate)\}|\\item')
    stack = []
    buf = []

    def flush_text(t):
        if t:
            buf.append(convert_text(t))

    while True:
        m = pat.search(tex, pos)
        if not m:
            flush_text(tex[pos:])
            break
        flush_text(tex[pos:m.start()])
        if m.group(1):
            t, j = braced(tex, m.end() - 1)
            lm = re.match(r'\s*\\label\{([^}]*)\}', tex[j:])
            label = None
            if lm:
                label, j = lm.group(1), j + lm.end()
            level = {'section': 1, 'subsection': 2, 'subsubsection': 3}[m.group(1)]
            if level == 1:
                title = convert_text(t)
            buf.append('\n' + (('(' + myst_label(label) + ')=\n') if label else '') + '#' * level + ' ' +
                       convert_text(t) + '\n')
            pos = j
        elif m.group(2):
            env = m.group(2)
            j = m.end()
            if env in ('itemize', 'enumerate'):
                stack.append(env)
                buf.append('\n')
                pos = j
                continue
            opt = ''
            if j < len(tex) and tex[j] == '[':
                opt, j = bracketed(tex, j)
            lm = re.match(r'\s*\\label\{([^}]*)\}', tex[j:])
            label = None
            if lm:
                label, j = lm.group(1), j + lm.end()
            if env == 'proof':
                buf.append('\n:::{prf:proof}\n')
            else:
                buf.append('\n:::{prf:' + env + '}' + ((' ' + header(opt)) if opt else '') + '\n' +
                           ((':label: ' + myst_label(label) + '\n') if label else '') + '\n')
            stack.append(env)
            pos = j
        elif m.group(3):
            env = m.group(3)
            stack.pop()
            # \x05 marks the end of a list, which the tidying below keeps apart from what follows
            buf.append('\n\x05\n' if env in ('itemize', 'enumerate') else '\n:::\n')
            pos = m.end()
        else:  # \item
            j = m.end()
            lab = ''
            if j < len(tex) and tex[j] == '[':
                lab, j = bracketed(tex, j)
                lab = convert_text(lab) + ' '
            kind = next((e for e in reversed(stack) if e in ('itemize', 'enumerate')), 'itemize')
            buf.append('\n' + ('1. ' if kind == 'enumerate' and not lab else '- ') + lab)
            pos = j
            while pos < len(tex) and tex[pos] in ' \n':
                pos += 1
    body = ''.join(buf)
    # tidy: one blank line between blocks, list items on single logical lines
    body = re.sub(r'\n{3,}', '\n\n', body)
    body = re.sub(r'\n(- |1\. )([^\n]*)\n\n(?=[^\n:#\x05-])', r'\n\1\2\n', body)
    body = re.sub(r'\n*\x05\s*', '\n\n', body).strip() + '\n'
    body = re.sub(r'\n\n:::\n', '\n:::\n', body)
    return title, body


def main():
    n = 0
    for path in sorted(glob.glob(os.path.join(MM, 'latex', 'entries', '*', '*.tex'))):
        area = os.path.basename(os.path.dirname(path))
        name = os.path.splitext(os.path.basename(path))[0]
        tex = open(path, encoding='utf-8').read()
        title, body = convert(tex)
        desc = None
        m = re.search(r'% description: (.*)', tex)
        if m:
            desc = m.group(1).strip()
        front = ['---']
        if desc:
            front.append('description: "' + desc.replace('"', '\\"') + '"')
        front += ['authors:', '  - name: LogicArtificialis', 'license:', '  code: Apache-2.0', '  content: Apache-2.0', '---', '']
        os.makedirs(os.path.join(MM, 'myst', area), exist_ok=True)
        out = os.path.join(MM, 'myst', area, name + '.md')
        open(out, 'w', encoding='utf-8').write('\n'.join(front) + body)
        n += 1
        size = os.path.getsize(out)
        print(f'{out}: {size // 1024} KB' + ('  (over 250 KB)' if size > 250 * 1024 else ''))
    print(n, 'entries converted')


if __name__ == '__main__':
    main()
