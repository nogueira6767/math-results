import QC.SmallDef

/-! Exact check for `384 ≤ n ≤ 386`, run by Lean's kernel. -/

namespace QCat

theorem good_384 : Good 384 :=
  good_of_ck 9 13 (by decide +kernel) (by norm_num) (by norm_num) (by norm_num)
theorem good_385 : Good 385 :=
  good_of_ck 10 13 (by decide +kernel) (by norm_num) (by norm_num) (by norm_num)
theorem good_386 : Good 386 :=
  good_of_ck 10 13 (by decide +kernel) (by norm_num) (by norm_num) (by norm_num)

end QCat
