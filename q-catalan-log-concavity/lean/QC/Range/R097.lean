import QC.SmallDef

/-! Exact check for `478 ≤ n ≤ 478`, run by Lean's kernel. -/

namespace QCat

theorem good_478 : Good 478 :=
  good_of_ck 14 13 (by decide +kernel) (by norm_num) (by norm_num) (by norm_num)

end QCat
