import QC.Lits

/-! `499 < m ≤ 599` (that is, `n = m + 1`), run by Lean's kernel. -/

namespace QCat

theorem w499 : walkC 186 2649 (Nat.shiftLeft 1 172) 161 4 100 499 (iter 186 2649 0 499 L499) = true := by decide +kernel

end QCat
