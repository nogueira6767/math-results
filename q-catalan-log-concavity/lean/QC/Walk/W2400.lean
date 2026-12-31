import QC.Lits

/-! `2400 < m ≤ 2500` (that is, `n = m + 1`), run by Lean's kernel. -/

namespace QCat

theorem w2400 : walkC 186 2649 (Nat.shiftLeft 1 172) 161 4 100 2400 (iter 186 2649 100 2300 L2300) = true := by decide +kernel

end QCat
