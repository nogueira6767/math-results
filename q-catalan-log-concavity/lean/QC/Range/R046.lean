import QC.SmallDef

/-! Exact check for `410 ≤ n ≤ 411`, run by Lean's kernel. -/

namespace QCat

theorem good_410 : Good 410 :=
  good_of_ck 11 13 (by decide +kernel) (by norm_num) (by norm_num) (by norm_num)
theorem good_411 : Good 411 :=
  good_of_ck 11 13 (by decide +kernel) (by norm_num) (by norm_num) (by norm_num)

end QCat
