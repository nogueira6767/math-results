import QC.Lits

/-! `1300 < m ≤ 1400` (that is, `n = m + 1`), run by Lean's kernel. -/

namespace QCat

theorem w1300 : walkC 186 2649 (Nat.shiftLeft 1 172) 161 4 100 1300 (iter 186 2649 300 1000 L1000) = true := by decide +kernel

end QCat
