import QC.SmallDef

/-! Exact check for `299 ≤ n ≤ 304`, run by Lean's kernel. -/

namespace QCat

theorem good_299 : Good 299 :=
  good_of_ck 11 12 (by decide +kernel) (by norm_num) (by norm_num) (by norm_num)
theorem good_300 : Good 300 :=
  good_of_ck 11 12 (by decide +kernel) (by norm_num) (by norm_num) (by norm_num)
theorem good_301 : Good 301 :=
  good_of_ck 12 12 (by decide +kernel) (by norm_num) (by norm_num) (by norm_num)
theorem good_302 : Good 302 :=
  good_of_ck 12 12 (by decide +kernel) (by norm_num) (by norm_num) (by norm_num)
theorem good_303 : Good 303 :=
  good_of_ck 12 12 (by decide +kernel) (by norm_num) (by norm_num) (by norm_num)
theorem good_304 : Good 304 :=
  good_of_ck 12 12 (by decide +kernel) (by norm_num) (by norm_num) (by norm_num)

end QCat
