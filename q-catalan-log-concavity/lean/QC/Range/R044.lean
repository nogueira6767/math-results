import QC.SmallDef

/-! Exact check for `406 ≤ n ≤ 407`, run by Lean's kernel. -/

namespace QCat

theorem good_406 : Good 406 :=
  good_of_ck 11 13 (by decide +kernel) (by norm_num) (by norm_num) (by norm_num)
theorem good_407 : Good 407 :=
  good_of_ck 11 13 (by decide +kernel) (by norm_num) (by norm_num) (by norm_num)

end QCat
