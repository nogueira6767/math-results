import QC.SmallDef

/-! Exact check for `446 ≤ n ≤ 446`, run by Lean's kernel. -/

namespace QCat

theorem good_446 : Good 446 :=
  good_of_ck 13 13 (by decide +kernel) (by norm_num) (by norm_num) (by norm_num)

end QCat
