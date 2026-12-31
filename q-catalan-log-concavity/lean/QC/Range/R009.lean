import QC.SmallDef

/-! Exact check for `279 ≤ n ≤ 285`, run by Lean's kernel. -/

namespace QCat

theorem good_279 : Good 279 :=
  good_of_ck 10 12 (by decide +kernel) (by norm_num) (by norm_num) (by norm_num)
theorem good_280 : Good 280 :=
  good_of_ck 10 12 (by decide +kernel) (by norm_num) (by norm_num) (by norm_num)
theorem good_281 : Good 281 :=
  good_of_ck 10 12 (by decide +kernel) (by norm_num) (by norm_num) (by norm_num)
theorem good_282 : Good 282 :=
  good_of_ck 10 12 (by decide +kernel) (by norm_num) (by norm_num) (by norm_num)
theorem good_283 : Good 283 :=
  good_of_ck 10 12 (by decide +kernel) (by norm_num) (by norm_num) (by norm_num)
theorem good_284 : Good 284 :=
  good_of_ck 10 12 (by decide +kernel) (by norm_num) (by norm_num) (by norm_num)
theorem good_285 : Good 285 :=
  good_of_ck 10 12 (by decide +kernel) (by norm_num) (by norm_num) (by norm_num)

end QCat
