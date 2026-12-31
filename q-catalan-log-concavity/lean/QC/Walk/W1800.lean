import QC.Lits

/-! `1800 < m ≤ 1900` (that is, `n = m + 1`), run by Lean's kernel. -/

namespace QCat

theorem w1800 : walkC 186 2649 (Nat.shiftLeft 1 172) 161 4 100 1800 (iter 186 2649 300 1500 L1500) = true := by decide +kernel

end QCat
