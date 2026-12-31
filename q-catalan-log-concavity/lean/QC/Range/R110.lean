import QC.SmallDef

/-! Exact check for `491 ≤ n ≤ 491`, run by Lean's kernel. -/

namespace QCat

theorem good_491 : Good 491 :=
  good_of_ck 15 13 (by decide +kernel) (by norm_num) (by norm_num) (by norm_num)

end QCat
