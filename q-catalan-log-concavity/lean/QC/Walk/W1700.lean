import QC.Lits

/-! `1700 < m ≤ 1800` (that is, `n = m + 1`), run by Lean's kernel. -/

namespace QCat

theorem w1700 : walkC 186 2649 (Nat.shiftLeft 1 172) 161 4 100 1700 (iter 186 2649 200 1500 L1500) = true := by decide +kernel

end QCat
