import QC.SmallDef

/-! Exact check for `357 ≤ n ≤ 359`, run by Lean's kernel. -/

namespace QCat

theorem good_357 : Good 357 :=
  good_of_ck 16 12 (by decide +kernel) (by norm_num) (by norm_num) (by norm_num)
theorem good_358 : Good 358 :=
  good_of_ck 16 12 (by decide +kernel) (by norm_num) (by norm_num) (by norm_num)
theorem good_359 : Good 359 :=
  good_of_ck 16 12 (by decide +kernel) (by norm_num) (by norm_num) (by norm_num)

end QCat
