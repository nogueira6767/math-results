import QC.SmallDef

/-! Exact check for `450 ≤ n ≤ 450`, run by Lean's kernel. -/

namespace QCat

theorem good_450 : Good 450 :=
  good_of_ck 13 13 (by decide +kernel) (by norm_num) (by norm_num) (by norm_num)

end QCat
