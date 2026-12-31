import QC.SmallDef

/-! Exact check for `458 ≤ n ≤ 458`, run by Lean's kernel. -/

namespace QCat

theorem good_458 : Good 458 :=
  good_of_ck 13 13 (by decide +kernel) (by norm_num) (by norm_num) (by norm_num)

end QCat
