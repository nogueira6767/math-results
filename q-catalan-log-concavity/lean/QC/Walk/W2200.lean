import QC.Lits

/-! `2200 < m ≤ 2300` (that is, `n = m + 1`), run by Lean's kernel. -/

namespace QCat

theorem w2200 : walkC 186 2649 (Nat.shiftLeft 1 172) 161 4 100 2200 (iter 186 2649 200 2000 L2000) = true := by decide +kernel

theorem e2300 : iter 186 2649 300 2000 L2000 = L2300 := by decide +kernel

end QCat
