import QC.SmallDef

/-! Exact check for `378 ≤ n ≤ 380`, run by Lean's kernel. -/

namespace QCat

theorem good_378 : Good 378 :=
  good_of_ck 9 13 (by decide +kernel) (by norm_num) (by norm_num) (by norm_num)
theorem good_379 : Good 379 :=
  good_of_ck 9 13 (by decide +kernel) (by norm_num) (by norm_num) (by norm_num)
theorem good_380 : Good 380 :=
  good_of_ck 9 13 (by decide +kernel) (by norm_num) (by norm_num) (by norm_num)

end QCat
