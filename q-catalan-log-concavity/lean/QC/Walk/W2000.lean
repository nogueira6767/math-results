import QC.Lits

/-! `2000 < m ≤ 2100` (that is, `n = m + 1`), run by Lean's kernel. -/

namespace QCat

theorem w2000 : walkC 186 2649 (Nat.shiftLeft 1 172) 161 4 100 2000 (iter 186 2649 0 2000 L2000) = true := by decide +kernel

end QCat
