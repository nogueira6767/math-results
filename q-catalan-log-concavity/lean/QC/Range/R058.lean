import QC.SmallDef

/-! Exact check for `434 ≤ n ≤ 435`, run by Lean's kernel. -/

namespace QCat

theorem good_434 : Good 434 :=
  good_of_ck 12 13 (by decide +kernel) (by norm_num) (by norm_num) (by norm_num)
theorem good_435 : Good 435 :=
  good_of_ck 12 13 (by decide +kernel) (by norm_num) (by norm_num) (by norm_num)

end QCat
