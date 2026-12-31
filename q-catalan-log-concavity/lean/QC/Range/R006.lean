import QC.SmallDef

/-! Exact check for `252 ≤ n ≤ 261`, run by Lean's kernel. -/

namespace QCat

theorem good_252 : Good 252 :=
  good_of_ck 16 11 (by decide +kernel) (by norm_num) (by norm_num) (by norm_num)
theorem good_253 : Good 253 :=
  good_of_ck 16 11 (by decide +kernel) (by norm_num) (by norm_num) (by norm_num)
theorem good_254 : Good 254 :=
  good_of_ck 16 11 (by decide +kernel) (by norm_num) (by norm_num) (by norm_num)
theorem good_255 : Good 255 :=
  good_of_ck 16 11 (by decide +kernel) (by norm_num) (by norm_num) (by norm_num)
theorem good_256 : Good 256 :=
  good_of_ck 16 11 (by decide +kernel) (by norm_num) (by norm_num) (by norm_num)
theorem good_257 : Good 257 :=
  good_of_ck 9 12 (by decide +kernel) (by norm_num) (by norm_num) (by norm_num)
theorem good_258 : Good 258 :=
  good_of_ck 9 12 (by decide +kernel) (by norm_num) (by norm_num) (by norm_num)
theorem good_259 : Good 259 :=
  good_of_ck 9 12 (by decide +kernel) (by norm_num) (by norm_num) (by norm_num)
theorem good_260 : Good 260 :=
  good_of_ck 9 12 (by decide +kernel) (by norm_num) (by norm_num) (by norm_num)
theorem good_261 : Good 261 :=
  good_of_ck 9 12 (by decide +kernel) (by norm_num) (by norm_num) (by norm_num)

end QCat
