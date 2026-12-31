import QC.Lits

/-! `1400 < m ≤ 1500` (that is, `n = m + 1`), run by Lean's kernel. -/

namespace QCat

theorem w1400 : walkC 186 2649 (Nat.shiftLeft 1 172) 161 4 100 1400 (iter 186 2649 400 1000 L1000) = true := by decide +kernel

theorem e1500 : iter 186 2649 500 1000 L1000 = L1500 := by decide +kernel

end QCat
