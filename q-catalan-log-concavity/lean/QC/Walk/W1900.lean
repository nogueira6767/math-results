import QC.Lits

/-! `1900 < m ≤ 2000` (that is, `n = m + 1`), run by Lean's kernel. -/

namespace QCat

theorem w1900 : walkC 186 2649 (Nat.shiftLeft 1 172) 161 4 100 1900 (iter 186 2649 400 1500 L1500) = true := by decide +kernel

theorem e2000 : iter 186 2649 500 1500 L1500 = L2000 := by decide +kernel

end QCat
