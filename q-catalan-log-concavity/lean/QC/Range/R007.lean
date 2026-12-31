import QC.SmallDef

/-! Exact check for `262 ≤ n ≤ 270`, run by Lean's kernel. -/

namespace QCat

theorem good_262 : Good 262 :=
  good_of_ck 9 12 (by decide +kernel) (by norm_num) (by norm_num) (by norm_num)
theorem good_263 : Good 263 :=
  good_of_ck 9 12 (by decide +kernel) (by norm_num) (by norm_num) (by norm_num)
theorem good_264 : Good 264 :=
  good_of_ck 9 12 (by decide +kernel) (by norm_num) (by norm_num) (by norm_num)
theorem good_265 : Good 265 :=
  good_of_ck 9 12 (by decide +kernel) (by norm_num) (by norm_num) (by norm_num)
theorem good_266 : Good 266 :=
  good_of_ck 9 12 (by decide +kernel) (by norm_num) (by norm_num) (by norm_num)
theorem good_267 : Good 267 :=
  good_of_ck 9 12 (by decide +kernel) (by norm_num) (by norm_num) (by norm_num)
theorem good_268 : Good 268 :=
  good_of_ck 9 12 (by decide +kernel) (by norm_num) (by norm_num) (by norm_num)
theorem good_269 : Good 269 :=
  good_of_ck 9 12 (by decide +kernel) (by norm_num) (by norm_num) (by norm_num)
theorem good_270 : Good 270 :=
  good_of_ck 9 12 (by decide +kernel) (by norm_num) (by norm_num) (by norm_num)

end QCat
