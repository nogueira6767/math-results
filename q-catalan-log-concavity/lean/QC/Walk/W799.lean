import QC.Lits

/-! `799 < m ≤ 899` (that is, `n = m + 1`), run by Lean's kernel. -/

namespace QCat

theorem w799 : walkC 186 2649 (Nat.shiftLeft 1 172) 161 4 100 799 (iter 186 2649 300 499 L499) = true := by decide +kernel

end QCat
