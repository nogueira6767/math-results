import QC.SmallDef

/-! Exact check for `271 ≤ n ≤ 278`, run by Lean's kernel. -/

namespace QCat

theorem good_271 : Good 271 :=
  good_of_ck 9 12 (by decide +kernel) (by norm_num) (by norm_num) (by norm_num)
theorem good_272 : Good 272 :=
  good_of_ck 9 12 (by decide +kernel) (by norm_num) (by norm_num) (by norm_num)
theorem good_273 : Good 273 :=
  good_of_ck 10 12 (by decide +kernel) (by norm_num) (by norm_num) (by norm_num)
theorem good_274 : Good 274 :=
  good_of_ck 10 12 (by decide +kernel) (by norm_num) (by norm_num) (by norm_num)
theorem good_275 : Good 275 :=
  good_of_ck 10 12 (by decide +kernel) (by norm_num) (by norm_num) (by norm_num)
theorem good_276 : Good 276 :=
  good_of_ck 10 12 (by decide +kernel) (by norm_num) (by norm_num) (by norm_num)
theorem good_277 : Good 277 :=
  good_of_ck 10 12 (by decide +kernel) (by norm_num) (by norm_num) (by norm_num)
theorem good_278 : Good 278 :=
  good_of_ck 10 12 (by decide +kernel) (by norm_num) (by norm_num) (by norm_num)

end QCat
