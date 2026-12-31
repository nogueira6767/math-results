import QC.Lits

/-! `2300 < m ≤ 2400` (that is, `n = m + 1`), run by Lean's kernel. -/

namespace QCat

theorem w2300 : walkC 186 2649 (Nat.shiftLeft 1 172) 161 4 100 2300 (iter 186 2649 0 2300 L2300) = true := by decide +kernel

end QCat
