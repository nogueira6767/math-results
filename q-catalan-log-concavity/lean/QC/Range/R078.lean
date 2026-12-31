import QC.SmallDef

/-! Exact check for `459 ≤ n ≤ 459`, run by Lean's kernel. -/

namespace QCat

theorem good_459 : Good 459 :=
  good_of_ck 13 13 (by decide +kernel) (by norm_num) (by norm_num) (by norm_num)

end QCat
