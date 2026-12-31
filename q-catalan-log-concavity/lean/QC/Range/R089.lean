import QC.SmallDef

/-! Exact check for `470 ≤ n ≤ 470`, run by Lean's kernel. -/

namespace QCat

theorem good_470 : Good 470 :=
  good_of_ck 14 13 (by decide +kernel) (by norm_num) (by norm_num) (by norm_num)

end QCat
