import QC.SmallDef

/-! Exact check for `412 ≤ n ≤ 413`, run by Lean's kernel. -/

namespace QCat

theorem good_412 : Good 412 :=
  good_of_ck 11 13 (by decide +kernel) (by norm_num) (by norm_num) (by norm_num)
theorem good_413 : Good 413 :=
  good_of_ck 11 13 (by decide +kernel) (by norm_num) (by norm_num) (by norm_num)

end QCat
