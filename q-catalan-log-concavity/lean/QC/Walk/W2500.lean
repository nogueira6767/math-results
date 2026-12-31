import QC.Lits

/-! `2500 < m ≤ 2600` (that is, `n = m + 1`), run by Lean's kernel. -/

namespace QCat

theorem w2500 : walkC 186 2649 (Nat.shiftLeft 1 172) 161 4 100 2500 (iter 186 2649 200 2300 L2300) = true := by decide +kernel

end QCat
