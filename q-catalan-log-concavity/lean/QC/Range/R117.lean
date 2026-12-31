import QC.SmallDef

/-! Exact check for `498 ≤ n ≤ 498`, run by Lean's kernel. -/

namespace QCat

theorem good_498 : Good 498 :=
  good_of_ck 16 13 (by decide +kernel) (by norm_num) (by norm_num) (by norm_num)

end QCat
