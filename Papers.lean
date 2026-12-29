module
public import Papers.ComplexityPolishSubgroups20261115
public import Papers.DixmierSpectra260926319v2
public import Papers.LiminaryCharacterization20261113
public import Papers.NiemiecUniversalGroups260925151v1
public import Papers.PedersenFellMooreRanks

/-!
# Papers

Barrel of the per-paper Lean output. Each verified paper owns one module tree
`Papers.<Slug>.*`, written by PaperFormalizer's F stages. A paper module may import `Toolkit.*` and
the base libraries; nothing imports a paper module except its own run. Admitted reusable pieces
are moved out into `Toolkit` and re-imported here.
-/

public section
