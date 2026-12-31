import QC.Lits

/-! `999 < m ≤ 1000` (that is, `n = m + 1`), run by Lean's kernel. -/

namespace QCat

theorem w999 : walkC 186 2649 (Nat.shiftLeft 1 172) 161 4 1 999 (iter 186 2649 500 499 L499) = true := by decide +kernel

theorem e1000 : iter 186 2649 501 499 L499 = L1000 := by decide +kernel

end QCat
