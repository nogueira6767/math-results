import QC.Lits

/-! `899 < m ≤ 999` (that is, `n = m + 1`), run by Lean's kernel. -/

namespace QCat

theorem w899 : walkC 186 2649 (Nat.shiftLeft 1 172) 161 4 100 899 (iter 186 2649 400 499 L499) = true := by decide +kernel

end QCat
