import QC.SmallDef

/-! Exact check for `442 ≤ n ≤ 443`, run by Lean's kernel. -/

namespace QCat

theorem good_442 : Good 442 :=
  good_of_ck 12 13 (by decide +kernel) (by norm_num) (by norm_num) (by norm_num)
theorem good_443 : Good 443 :=
  good_of_ck 12 13 (by decide +kernel) (by norm_num) (by norm_num) (by norm_num)

end QCat
