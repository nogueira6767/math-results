import QC.SmallDef

/-! Exact check for `330 ≤ n ≤ 333`, run by Lean's kernel. -/

namespace QCat

theorem good_330 : Good 330 :=
  good_of_ck 14 12 (by decide +kernel) (by norm_num) (by norm_num) (by norm_num)
theorem good_331 : Good 331 :=
  good_of_ck 14 12 (by decide +kernel) (by norm_num) (by norm_num) (by norm_num)
theorem good_332 : Good 332 :=
  good_of_ck 14 12 (by decide +kernel) (by norm_num) (by norm_num) (by norm_num)
theorem good_333 : Good 333 :=
  good_of_ck 14 12 (by decide +kernel) (by norm_num) (by norm_num) (by norm_num)

end QCat
