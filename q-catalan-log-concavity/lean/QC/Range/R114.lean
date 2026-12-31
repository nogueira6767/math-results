import QC.SmallDef

/-! Exact check for `495 ≤ n ≤ 495`, run by Lean's kernel. -/

namespace QCat

theorem good_495 : Good 495 :=
  good_of_ck 15 13 (by decide +kernel) (by norm_num) (by norm_num) (by norm_num)

end QCat
