import QC.SmallDef

/-! Exact check for `489 ≤ n ≤ 489`, run by Lean's kernel. -/

namespace QCat

theorem good_489 : Good 489 :=
  good_of_ck 15 13 (by decide +kernel) (by norm_num) (by norm_num) (by norm_num)

end QCat
