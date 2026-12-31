import QC.SmallDef

/-! Exact check for `428 ≤ n ≤ 429`, run by Lean's kernel. -/

namespace QCat

theorem good_428 : Good 428 :=
  good_of_ck 12 13 (by decide +kernel) (by norm_num) (by norm_num) (by norm_num)
theorem good_429 : Good 429 :=
  good_of_ck 12 13 (by decide +kernel) (by norm_num) (by norm_num) (by norm_num)

end QCat
