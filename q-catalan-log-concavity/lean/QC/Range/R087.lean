import QC.SmallDef

/-! Exact check for `468 ≤ n ≤ 468`, run by Lean's kernel. -/

namespace QCat

theorem good_468 : Good 468 :=
  good_of_ck 14 13 (by decide +kernel) (by norm_num) (by norm_num) (by norm_num)

end QCat
