import QC.SmallDef

/-! Exact check for `416 ≤ n ≤ 417`, run by Lean's kernel. -/

namespace QCat

theorem good_416 : Good 416 :=
  good_of_ck 11 13 (by decide +kernel) (by norm_num) (by norm_num) (by norm_num)
theorem good_417 : Good 417 :=
  good_of_ck 11 13 (by decide +kernel) (by norm_num) (by norm_num) (by norm_num)

end QCat
