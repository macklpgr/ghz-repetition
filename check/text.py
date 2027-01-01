"""Check every printed certificate row and the three block sizes."""
from pathlib import Path
import re

root = Path(__file__).resolve().parent
source = (root.parent / "paper" / "main.tex").read_text()
parts = re.findall(r"\\begin\{verbatim\}\n(.*?)\\end\{verbatim\}", source, flags=re.S)
assert len(parts) == 4
for stage, block, count in zip(
    ("base", "stationary", "game"), (parts[0], parts[1], parts[2] + parts[3]), (24, 43, 93)
):
    original = (root / (stage + ".ledger")).read_text().splitlines()[1:]
    assert block.splitlines() == original and len(original) == count
    print(stage, count, "printed rows match")
