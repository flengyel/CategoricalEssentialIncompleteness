"""Count words of continuous prose in Section 1 from its UTF-8 LaTeX source.

Invoke python3 prose-count.py path/to/01-introduction.tex (OpenDetex 2.8.11).
"""
from pathlib import Path
import re
import subprocess
import sys
import unicodedata

def count(source):
    tex=source.decode('utf-8')
    # Section headings and run-in paragraph labels do not belong to the prose.
    tex=re.sub(r'(?m)^\s*\\(?:section|subsection|subsubsection|paragraph)\{[^{}\n]*\}', '', tex)
    assert not re.search(r'\\(?:section|subsection|subsubsection|paragraph)\{',tex)
    tex=re.sub(r'\\(?:cite|ref|eqref|pageref|label)\*?(?:\[[^\]]*\])?\{[^{}]*\}', '', tex)
    # Keep the printed text of a link but not its internal key.
    tex=re.sub(r'\\hyperref\[[^\]]*\]', '', tex)
    body=subprocess.check_output(['detex','-l','-n','-e',
        'table,tabular,equation,equation*,align,align*,aligned,gather,multline,displaymath,tikzcd'],
        input=tex.encode()).decode('utf-8')
    body=unicodedata.normalize('NFC',body)
    # Hyphens and apostrophes within words, and dotted initialisms, stay together.
    words=re.findall(r"(?:[^\W\d_]\.){2,}|[^\W\d_]+(?:['’\-][^\W\d_]+)*",body,flags=re.UNICODE)
    return len(words)

if __name__=='__main__':
    for arg in sys.argv[1:]:
        print(count(Path(arg).read_bytes()),arg)
