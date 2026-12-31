import QC.SmallDef

/-! Exact check for `392 ≤ n ≤ 393`, run by Lean's kernel. -/

namespace QCat

theorem good_392 : Good 392 :=
  good_of_ck 10 13 (by decide +kernel) (by norm_num) (by norm_num) (by norm_num)
theorem good_393 : Good 393 :=
  good_of_ck 10 13 (by decide +kernel) (by norm_num) (by norm_num) (by norm_num)

end QCat
