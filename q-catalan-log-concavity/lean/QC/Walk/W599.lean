import QC.Lits

/-! `599 < m ≤ 699` (that is, `n = m + 1`), run by Lean's kernel. -/

namespace QCat

theorem w599 : walkC 186 2649 (Nat.shiftLeft 1 172) 161 4 100 599 (iter 186 2649 100 499 L499) = true := by decide +kernel

end QCat
