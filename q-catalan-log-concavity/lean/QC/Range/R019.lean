import QC.SmallDef

/-! Exact check for `334 ≤ n ≤ 337`, run by Lean's kernel. -/

namespace QCat

theorem good_334 : Good 334 :=
  good_of_ck 14 12 (by decide +kernel) (by norm_num) (by norm_num) (by norm_num)
theorem good_335 : Good 335 :=
  good_of_ck 14 12 (by decide +kernel) (by norm_num) (by norm_num) (by norm_num)
theorem good_336 : Good 336 :=
  good_of_ck 14 12 (by decide +kernel) (by norm_num) (by norm_num) (by norm_num)
theorem good_337 : Good 337 :=
  good_of_ck 14 12 (by decide +kernel) (by norm_num) (by norm_num) (by norm_num)

end QCat
