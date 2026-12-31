import QC.SmallDef

/-! Exact check for `460 ≤ n ≤ 460`, run by Lean's kernel. -/

namespace QCat

theorem good_460 : Good 460 :=
  good_of_ck 13 13 (by decide +kernel) (by norm_num) (by norm_num) (by norm_num)

end QCat
