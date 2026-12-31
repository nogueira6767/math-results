import QC.SmallDef

/-! Exact check for `321 ≤ n ≤ 325`, run by Lean's kernel. -/

namespace QCat

theorem good_321 : Good 321 :=
  good_of_ck 13 12 (by decide +kernel) (by norm_num) (by norm_num) (by norm_num)
theorem good_322 : Good 322 :=
  good_of_ck 13 12 (by decide +kernel) (by norm_num) (by norm_num) (by norm_num)
theorem good_323 : Good 323 :=
  good_of_ck 13 12 (by decide +kernel) (by norm_num) (by norm_num) (by norm_num)
theorem good_324 : Good 324 :=
  good_of_ck 13 12 (by decide +kernel) (by norm_num) (by norm_num) (by norm_num)
theorem good_325 : Good 325 :=
  good_of_ck 13 12 (by decide +kernel) (by norm_num) (by norm_num) (by norm_num)

end QCat
