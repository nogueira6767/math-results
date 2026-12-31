import QC.Lits

/-! `1500 < m ≤ 1600` (that is, `n = m + 1`), run by Lean's kernel. -/

namespace QCat

theorem w1500 : walkC 186 2649 (Nat.shiftLeft 1 172) 161 4 100 1500 (iter 186 2649 0 1500 L1500) = true := by decide +kernel

end QCat
