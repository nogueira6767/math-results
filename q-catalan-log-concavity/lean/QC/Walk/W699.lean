import QC.Lits

/-! `699 < m ≤ 799` (that is, `n = m + 1`), run by Lean's kernel. -/

namespace QCat

theorem w699 : walkC 186 2649 (Nat.shiftLeft 1 172) 161 4 100 699 (iter 186 2649 200 499 L499) = true := by decide +kernel

end QCat
