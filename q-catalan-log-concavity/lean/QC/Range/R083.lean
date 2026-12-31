import QC.SmallDef

/-! Exact check for `464 ≤ n ≤ 464`, run by Lean's kernel. -/

namespace QCat

theorem good_464 : Good 464 :=
  good_of_ck 14 13 (by decide +kernel) (by norm_num) (by norm_num) (by norm_num)

end QCat
