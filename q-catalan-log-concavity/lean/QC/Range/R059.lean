import QC.SmallDef

/-! Exact check for `436 ≤ n ≤ 437`, run by Lean's kernel. -/

namespace QCat

theorem good_436 : Good 436 :=
  good_of_ck 12 13 (by decide +kernel) (by norm_num) (by norm_num) (by norm_num)
theorem good_437 : Good 437 :=
  good_of_ck 12 13 (by decide +kernel) (by norm_num) (by norm_num) (by norm_num)

end QCat
