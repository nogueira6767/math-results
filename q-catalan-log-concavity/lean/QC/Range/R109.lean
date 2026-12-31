import QC.SmallDef

/-! Exact check for `490 ≤ n ≤ 490`, run by Lean's kernel. -/

namespace QCat

theorem good_490 : Good 490 :=
  good_of_ck 15 13 (by decide +kernel) (by norm_num) (by norm_num) (by norm_num)

end QCat
