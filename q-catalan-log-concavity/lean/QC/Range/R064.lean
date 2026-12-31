import QC.SmallDef

/-! Exact check for `445 ≤ n ≤ 445`, run by Lean's kernel. -/

namespace QCat

theorem good_445 : Good 445 :=
  good_of_ck 13 13 (by decide +kernel) (by norm_num) (by norm_num) (by norm_num)

end QCat
