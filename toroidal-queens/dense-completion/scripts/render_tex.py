"""Typeset the manuscript's Markdown subset as standalone AMS-LaTeX."""
from pathlib import Path
import re

ROOT = Path(__file__).resolve().parents[1]
CITATION = re.compile(r'\[([A-Za-z][A-Za-z0-9]*)(?:, ([^\]]+))?\]')
PREAMBLE = r"""\documentclass[11pt]{amsart}
\usepackage{amsmath,amssymb,amsthm,booktabs}
\usepackage[margin=1in]{geometry}
\usepackage[hidelinks,unicode]{hyperref}
\theoremstyle{plain}
\newtheorem{theorem}{Theorem}
\setlength{\emergencystretch}{2em}
\raggedbottom
"""


def inline(line, keys):
    """Pass mathematical notation intact and escape text-mode characters."""
    def prose(s):
        s = re.sub(r'([#%&_])', r'\\\1', s)
        s = s.replace('’', "'").replace('–', '--').replace('“', '``').replace('”', "''")
        s = s.replace('Sørensen', r'S{\o}rensen')
        def citation(m):
            if m[1] not in keys:
                raise ValueError(f'Unknown citation {m[1]}')
            opt = '[' + m[2] + ']' if m[2] else ''
            return r'\cite' + opt + '{' + m[1] + '}'
        s = CITATION.sub(citation, s)
        s = re.sub(r'(Section|Appendix) ([1-8A-D])\b',
                   lambda m: m[1] + r'~\ref{sec:' + m[2] + '}', s)
        s = re.sub(r'Theorem ([1-5])\b', lambda m: r'Theorem~\ref{thm:' + m[1] + '}', s)
        return re.sub(r'`([^`]+)`', r'\\texttt{\1}', s)

    pieces = re.split(r'(\$[^$]*\$)', line)
    result = ''.join(s if s.startswith('$') else prose(s) for s in pieces)
    return re.sub(r'\*\*(.+?)\*\*', r'\\textbf{\1}', result)


def tabular(lines, keys):
    rows = [[cell.strip() for cell in row.strip('|').split('|')] for row in lines]
    header, _, *data = rows
    if any(len(row) != len(header) for row in data):
        raise ValueError(f'Inconsistent table columns in {header}')
    spec = 'l' + 'c' * (len(header) - 1)
    if header[0] == 'Result':
        spec = r'p{.23\linewidth}p{.22\linewidth}p{.44\linewidth}'
    if 'Normalized feasible collections' in header:
        header = [col.replace(' ', r'\newline ', 1) if len(col)>12 else col for col in header]
        spec = r'cp{.14\linewidth}cp{.20\linewidth}p{.16\linewidth}p{.12\linewidth}'
    def row(cells):
        entries = [inline(cell, keys) for cell in cells]
        if header[0] == 'Result':
            entries = [r'\raggedright ' + cell for cell in entries]
        return ' & '.join(entries) + r' \tabularnewline' 
    return '\n'.join([r'\begin{center}\small',r'\setlength{\tabcolsep}{4pt}',
                      r'\begin{tabular}{@{}'+ spec + r'@{}}\toprule',
                      row(header),r'\midrule',*(row(cells) for cells in data),
                      r'\bottomrule\end{tabular}\end{center}'])


def make_tex(markdown):
    main, bibliography = markdown.split('## References\n', 1)
    refs = [re.fullmatch(r'\[([\w]+)\] (.+)', line) for line in bibliography.splitlines() if line]
    keys = {m[1] for m in refs}
    lines = iter(main.splitlines())
    title = next(lines).removeprefix('# ')
    out = [PREAMBLE, r'\title{'+title+'}', r'\date{}', r'\begin{document}']
    table = []
    math_mode = False
    for line in lines:
        if not math_mode and line.startswith('|') and line.endswith('|'):
            table.append(line)
            continue
        if table:
            out.append(tabular(table, keys))
            table.clear()
        if line.strip() == '$$':
            out.append(r'\]' if math_mode else r'\[')
            math_mode = not math_mode
        elif math_mode:
            out.append(line)
        elif line == '## Abstract':
            out.append(r'\begin{abstract}')
        elif line.startswith('## '):
            num, heading = line[3:].split('. ', 1)
            if num == '1':
                out.extend([r'\end{abstract}', r'\maketitle'])
            if num == 'Appendix A':
                out.append(r'\appendix')
            num = num.removeprefix('Appendix ')
            out.append(r'\section{' + heading + r'}\label{sec:' + num + '}')
        elif match := re.match(r'\*\*Theorem ([1-5])(?: \(([^)]+)\))?\.\*\* (.*)', line):
            num, name, stmt = match.groups()
            # The two longer statements continue in a displayed formula.
            out.append(r'\begin{theorem}'+('['+name+']' if name else '')+
                       r'\label{thm:'+num+'} '+inline(stmt,keys))
            if num not in ('2','5'):
                out.append(r'\end{theorem}')
        else:
            if line.startswith('The values of these lower guarantees'):
                out.append(r'\end{theorem}')
            if line.startswith('**Proof.** Let $F$ count'):
                out.append(r'\end{theorem}')
            out.append(inline(line, keys))
    out.append(r'\begin{thebibliography}{Williams4}\raggedright')
    for match in refs:
        key, entry = match.groups()
        link = re.search(r' \[([^\]]+)\]\(([^)]+(?:\)[^)]*)*)\)$',entry)
        # DOI and URL paths may themselves contain balanced parentheses.
        if link:
            entry = inline(entry[:link.start()], keys) + ' ' + r'\href{' + link[2] + '}{' + inline(link[1], keys) + '}'
        else:
            entry = inline(entry, keys)
        out.append(r'\bibitem['+key+']{'+key+'} '+entry)
    out.extend([r'\end{thebibliography}', r'\end{document}'])
    return '\n'.join(out)+'\n'


if __name__ == '__main__':
    (ROOT/'paper.tex').write_text(make_tex((ROOT/'PAPER.md').read_text()))
