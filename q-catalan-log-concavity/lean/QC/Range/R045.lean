import QC.SmallDef

/-! Exact check for `408 ≤ n ≤ 409`, run by Lean's kernel. -/

namespace QCat

theorem good_408 : Good 408 :=
  good_of_ck 11 13 (by decide +kernel) (by norm_num) (by norm_num) (by norm_num)
theorem good_409 : Good 409 :=
  good_of_ck 11 13 (by decide +kernel) (by norm_num) (by norm_num) (by norm_num)

end QCat
