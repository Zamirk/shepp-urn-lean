"""Combine the proof modules into SheppUrn.lean with Mathlib imports only."""
from pathlib import Path

root = Path(__file__).resolve().parent
order = """Base Game Normal Decay Reflection Mass Stop Recurrence Trapezoid Control
Digits Premium Grid Gradient FixedProfile FixedGradient Shift Barrier Gap Boundary
Comparison Uniform Offset Main Stopped VarianceGap VarianceAlgebra VarianceEstimate
Variance Voepel
Conserved MomentBase MomentDiagonal MomentGap Standard MomentLimit MomentTail Cut CutSupport CutLimit CutComparison PositiveVariance HigherMoments Consequences""".split()
files = [root / "RedCard" / (f + ".lean") for f in order]
assert set(files) == set((root / "RedCard").glob("*.lean"))
files.extend([root / "RedCard.lean", root / "Audit.lean"])
imports, sections = [], []
for path in files:
    source = path.read_text(encoding="utf-8")
    if path.stem == "FixedProfile":
        source = source.replace("Expansion", "ProfileExpansion")
    for line in source.splitlines():
        if line.startswith("import Mathlib.") and line not in imports:
            imports.append(line)
    body = "\n".join(line for line in source.splitlines() if not line.startswith("import ")).strip()
    if not body:
        continue
    if "noncomputable section" in body:
        body += "\n\nend"
    sections.append("-- " + path.stem + "\n" + body)
header = """
/-!
# Winnings in Shepp's urn

The main theorems are RedCard.voepel_3_1, RedCard.voepel_formula, RedCard.card_game and
RedCard.extra_red_card. Generated from the project modules by bundle.py.
Lean 4.33.1 with Mathlib at 0df444a360eaa60ab8c11dca51a86af692955474.

Samir Kahvedzic. AI-assisted research and formalization with OpenAI Codex.
The recurrence in RedCard.Recurrence is credited in that section.
-/
"""
(root / "SheppUrn.lean").write_text(
    "\n".join(imports) + "\n" + header + "\n" + "\n\n".join(sections) + "\n",
    encoding="utf-8")
