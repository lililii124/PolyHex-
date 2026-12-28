"""Recreate nine Lean 4.35 proof ports from PolyHex 8fe17dd.

Run with Python 3.9+ before tools/port435.py. Input files use the baseline
under ../baseline/formal. Generated .lean files are written only to port435.
A SHA-256 guard over LF-normalised UTF-8 keeps line edits tied to this version.
"""
from hashlib import sha256
from pathlib import Path

TOOLS = Path(__file__).resolve().parent
BASE = TOOLS.parent / "baseline" / "formal"
DEST = TOOLS / "port435"
SOURCE = {
    "ForestWalk": "2ae52c1600edcad504eae68845b26f5e39b016b64709432e00f86d9b80d6084d",
    "Assembly": "15f7db54002f489b827036ec79d40724fd6074c421d055b5ca6c7f4996ddbe2f",
    "Stars": "cee52e2d572e7b3ae3f78d6153d626055db2257156e2a9140104b0cdc6e9e4aa",
    "Template": "5f7ff704d4239015df825107a9f65b56b631dac8d8850b7aebdc97fa4e614eae",
    "Reflection": "872c8879f08f666f39e8fe1e20c547b89c6df72734ca7f38cc0aba356ac10aa4",
    "Stellar": "8030869faa52ee82c6db59f6c85819c069c929636b92250296def4d7d6e3cbc6",
    "Visibility": "8ff53a1a1ef1dac3912879c22b3f600fc28526c3d6badc575166d27485f89da7",
    "RealWeights": "0ba7f57e2f0055012cea93e6f1941d56a6e02f23bae949cab0ee1b4103c672d6",
    "CubeExample": "1bddf1af95bd5ee8aad586d95a9d575c175ccd785a520d9817e1d505cb571d95",
}

# Intervals are inclusive and use the original source's 1-based line numbers.
# New Mathlib IsExtreme stores just the left endpoint. Use its right-endpoint
# lemma whenever the downstream argument needs both sides of the segment.
EDITS = {
    "ForestWalk": [
        (2, 2, """import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.EquivFin"""),
    ],
    "Assembly": [
        (5, 5, """import Mathlib.Data.Fintype.BigOperators
import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Basic"""),
        (40, 42, """    exact ⟨convex_iff.mp h.convex, h.subset, fun _ hx _ hy _ hz hs => (h.endpoints hx hy hs hz).1⟩
  · rintro ⟨cv, ext⟩
    exact ⟨ext.subset, convex_iff.mpr cv, fun _ _ _ hx hy hs hz =>
      ⟨ext.left_mem_of_mem_openSegment hx hy hz hs, ext.right_mem_of_mem_openSegment hx hy hz hs⟩⟩"""),
        (61, 64, """    have xb := meet.left_mem_of_mem_openSegment (a.extreme.1 hx) (a.extreme.1 hy)
      ⟨a.extreme.1 hz.1, b.extreme.1 hz.2⟩ hs
    have yb := meet.right_mem_of_mem_openSegment (a.extreme.1 hx) (a.extreme.1 hy)
      ⟨a.extreme.1 hz.1, b.extreme.1 hz.2⟩ hs
    exact ⟨hx, b.extreme.left_mem_of_mem_openSegment xb.2 yb.2 hz.2 hs⟩"""),
    ],
    "Stars": [
        (30, 30, """    exact fun j hj => (aux j hj).2"""),
        (65, 65, """  exact (fin.sdiff (t := {v})).isClosed.isOpen_compl.inter"""),
        (147, 147, ""),
    ],
    "Template": [
        (268, 273, """  exact ⟨hx,(h.trace x xline).mp hx⟩"""),
        (281, 281, """    (continuous_const.add (continuous_id.mul continuous_const)).prodMk"""),
        (341, 341, """    cases i <;> cases j <;> first | rfl | simp [rank] at eq"""),
    ],
    "Reflection": [
        (90, 90, """      apply (mul_le_mul_iff_right₀ hk).mp"""),
        (483, 483, """    simpa only [gs, ray, sub_zero, mul_zero, add_zero] using h"""),
    ],
    "Stellar": [
        (2, 2, """import Mathlib.Analysis.Convex.Extreme
import Mathlib.Analysis.Convex.StdSimplex"""),
        (257, 260, """  have ex := (vanish hu hv (sub_nonneg.mpr (hx.2 j)) (sub_nonneg.mpr (hy.2 j))
    (by linarith only [tie])).1
  exact ⟨hx, cell_of_tie hi hj hx (sub_eq_zero.mp ex).symm⟩"""),
        (288, 288, """  exact ⟨hx, fun k hk => (vanishAt k hk).1⟩"""),
        (295, 296, """  exact ⟨hx, (face_extreme U).left_mem_of_mem_openSegment hx.1 hy.1 hz.2 seg⟩"""),
    ],
    "Visibility": [
        (137, 137, """  have hf : Continuous f := by
    change Continuous ((1-t)⁻¹ • ((id : X → X) - fun _ : X => t • y))
    exact (continuous_id.sub continuous_const).const_smul _"""),
        (207, 208, """  revert hn
  refine Set.Finite.induction_on (motive := fun s _ => (∀ L ∈ s, L ≠ 0) →
    Dense {x | ∀ L ∈ s, L x ≠ L z}) A hf ?_ ?_"""),
    ],
    "RealWeights": [
        (212, 212, """    · exact add_pos_of_nonneg_of_pos (nonneg a List.mem_cons_self) (ih tail hm)"""),
        (219, 219, """  refine positive_sum (mul_pos (hw i) pos) ?_ (List.mem_map_of_mem mem)"""),
    ],
    "CubeExample": [
        (44, 44, """theorem cube_convex : Convex ℝ cube := by
  intro x hx y hy a b ha hb hab
  have h (i : Fin 3) := (convex_Icc (𝕜 := ℝ) (0 : ℝ) 1) (bounds hx i) (bounds hy i) ha hb hab
  exact ⟨fun i => (h i).1, fun i => (h i).2⟩"""),
        (105, 106, """  exact funext (fun i => (lock hx hy hs i (coords u i) rfl).1)"""),
        (144, 145, """  exact axis_mem i h0 h1 he (bounds hx i) (fun j hj => (h j hj).1)"""),
        (169, 169, """  exact hS.left_mem_of_mem_openSegment (corner_mem a) (corner_mem b) hm ⟨_,_,hpos,hpos,hsum,rfl⟩"""),
    ],
}


def transform(name: str, text: str) -> str:
    if sha256(text.encode("utf-8")).hexdigest() != SOURCE[name]:
        raise ValueError(f"unexpected baseline source: {name}.lean")
    lines = text.splitlines(keepends=True)
    next_start = len(lines) + 1
    for start, stop, replacement in reversed(EDITS[name]):
        if not (0 < start <= stop < next_start):
            raise ValueError(f"overlapping or invalid edit: {name}.lean {start}-{stop}")
        lines[start - 1:stop] = [replacement + "\n"] if replacement else []
        next_start = start
    return "".join(lines).replace("import Mathlib.Data.Real.Basic\n", "import Mathlib.Basic.Real.Basic\n")


def main():
    DEST.mkdir(exist_ok=True)
    for name in SOURCE:
        src = BASE / (name + ".lean")
        out = DEST / src.name
        data = transform(name, src.read_text(encoding="utf-8")).encode("utf-8")
        if not out.is_file() or out.read_bytes() != data:
            out.write_bytes(data)
        print(name, sha256(data).hexdigest())


if __name__ == "__main__":
    main()
