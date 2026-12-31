import QC.SmallDef

/-! Exact check for `390 ≤ n ≤ 391`, run by Lean's kernel. -/

namespace QCat

theorem good_390 : Good 390 :=
  good_of_ck 10 13 (by decide +kernel) (by norm_num) (by norm_num) (by norm_num)
theorem good_391 : Good 391 :=
  good_of_ck 10 13 (by decide +kernel) (by norm_num) (by norm_num) (by norm_num)

end QCat
