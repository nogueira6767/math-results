import QC.SmallDef

/-! Exact check for `426 ≤ n ≤ 427`, run by Lean's kernel. -/

namespace QCat

theorem good_426 : Good 426 :=
  good_of_ck 12 13 (by decide +kernel) (by norm_num) (by norm_num) (by norm_num)
theorem good_427 : Good 427 :=
  good_of_ck 12 13 (by decide +kernel) (by norm_num) (by norm_num) (by norm_num)

end QCat
