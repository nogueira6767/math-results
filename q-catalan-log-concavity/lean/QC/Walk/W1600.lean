import QC.Lits

/-! `1600 < m ≤ 1700` (that is, `n = m + 1`), run by Lean's kernel. -/

namespace QCat

theorem w1600 : walkC 186 2649 (Nat.shiftLeft 1 172) 161 4 100 1600 (iter 186 2649 100 1500 L1500) = true := by decide +kernel

end QCat
