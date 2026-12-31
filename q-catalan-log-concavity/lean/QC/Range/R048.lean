import QC.SmallDef

/-! Exact check for `414 ≤ n ≤ 415`, run by Lean's kernel. -/

namespace QCat

theorem good_414 : Good 414 :=
  good_of_ck 11 13 (by decide +kernel) (by norm_num) (by norm_num) (by norm_num)
theorem good_415 : Good 415 :=
  good_of_ck 11 13 (by decide +kernel) (by norm_num) (by norm_num) (by norm_num)

end QCat
