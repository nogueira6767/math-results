import QC.Lits

/-! `1000 < m ≤ 1100` (that is, `n = m + 1`), run by Lean's kernel. -/

namespace QCat

theorem w1000 : walkC 186 2649 (Nat.shiftLeft 1 172) 161 4 100 1000 (iter 186 2649 0 1000 L1000) = true := by decide +kernel

end QCat
