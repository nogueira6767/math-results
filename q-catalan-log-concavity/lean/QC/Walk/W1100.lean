import QC.Lits

/-! `1100 < m ≤ 1200` (that is, `n = m + 1`), run by Lean's kernel. -/

namespace QCat

theorem w1100 : walkC 186 2649 (Nat.shiftLeft 1 172) 161 4 100 1100 (iter 186 2649 100 1000 L1000) = true := by decide +kernel

end QCat
