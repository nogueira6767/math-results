import QC.Lits

/-! `2600 < m ≤ 2648` (that is, `n = m + 1`), run by Lean's kernel. -/

namespace QCat

theorem w2600 : walkC 186 2649 (Nat.shiftLeft 1 172) 161 4 48 2600 (iter 186 2649 300 2300 L2300) = true := by decide +kernel

end QCat
