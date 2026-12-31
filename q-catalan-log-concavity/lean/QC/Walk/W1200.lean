import QC.Lits

/-! `1200 < m ≤ 1300` (that is, `n = m + 1`), run by Lean's kernel. -/

namespace QCat

theorem w1200 : walkC 186 2649 (Nat.shiftLeft 1 172) 161 4 100 1200 (iter 186 2649 200 1000 L1000) = true := by decide +kernel

end QCat
