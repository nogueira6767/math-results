import QC.Lits

/-! `2100 < m ≤ 2200` (that is, `n = m + 1`), run by Lean's kernel. -/

namespace QCat

theorem w2100 : walkC 186 2649 (Nat.shiftLeft 1 172) 161 4 100 2100 (iter 186 2649 100 2000 L2000) = true := by decide +kernel

end QCat
