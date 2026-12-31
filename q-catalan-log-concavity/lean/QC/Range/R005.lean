import QC.SmallDef

/-! Exact check for `241 ≤ n ≤ 251`, run by Lean's kernel. -/

namespace QCat

theorem good_241 : Good 241 :=
  good_of_ck 15 11 (by decide +kernel) (by norm_num) (by norm_num) (by norm_num)
theorem good_242 : Good 242 :=
  good_of_ck 15 11 (by decide +kernel) (by norm_num) (by norm_num) (by norm_num)
theorem good_243 : Good 243 :=
  good_of_ck 15 11 (by decide +kernel) (by norm_num) (by norm_num) (by norm_num)
theorem good_244 : Good 244 :=
  good_of_ck 15 11 (by decide +kernel) (by norm_num) (by norm_num) (by norm_num)
theorem good_245 : Good 245 :=
  good_of_ck 15 11 (by decide +kernel) (by norm_num) (by norm_num) (by norm_num)
theorem good_246 : Good 246 :=
  good_of_ck 15 11 (by decide +kernel) (by norm_num) (by norm_num) (by norm_num)
theorem good_247 : Good 247 :=
  good_of_ck 15 11 (by decide +kernel) (by norm_num) (by norm_num) (by norm_num)
theorem good_248 : Good 248 :=
  good_of_ck 15 11 (by decide +kernel) (by norm_num) (by norm_num) (by norm_num)
theorem good_249 : Good 249 :=
  good_of_ck 16 11 (by decide +kernel) (by norm_num) (by norm_num) (by norm_num)
theorem good_250 : Good 250 :=
  good_of_ck 16 11 (by decide +kernel) (by norm_num) (by norm_num) (by norm_num)
theorem good_251 : Good 251 :=
  good_of_ck 16 11 (by decide +kernel) (by norm_num) (by norm_num) (by norm_num)

end QCat
