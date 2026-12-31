import QC.SmallDef

/-! Exact check for `482 ≤ n ≤ 482`, run by Lean's kernel. -/

namespace QCat

theorem good_482 : Good 482 :=
  good_of_ck 15 13 (by decide +kernel) (by norm_num) (by norm_num) (by norm_num)

end QCat
