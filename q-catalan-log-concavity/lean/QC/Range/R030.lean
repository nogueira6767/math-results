import QC.SmallDef

/-! Exact check for `372 ≤ n ≤ 374`, run by Lean's kernel. -/

namespace QCat

theorem good_372 : Good 372 :=
  good_of_ck 9 13 (by decide +kernel) (by norm_num) (by norm_num) (by norm_num)
theorem good_373 : Good 373 :=
  good_of_ck 9 13 (by decide +kernel) (by norm_num) (by norm_num) (by norm_num)
theorem good_374 : Good 374 :=
  good_of_ck 9 13 (by decide +kernel) (by norm_num) (by norm_num) (by norm_num)

end QCat
