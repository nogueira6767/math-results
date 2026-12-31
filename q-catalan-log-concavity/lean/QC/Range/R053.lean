import QC.SmallDef

/-! Exact check for `424 ≤ n ≤ 425`, run by Lean's kernel. -/

namespace QCat

theorem good_424 : Good 424 :=
  good_of_ck 11 13 (by decide +kernel) (by norm_num) (by norm_num) (by norm_num)
theorem good_425 : Good 425 :=
  good_of_ck 11 13 (by decide +kernel) (by norm_num) (by norm_num) (by norm_num)

end QCat
