import OMAStatements.S_oeis_a182663

-- Reduction oeis-a182663.R1 of A182663.
-- Credit: @ToshikiShimizu
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.
-- H1 は有限範囲 5 < n ≤ 2000 (各 n に素数 p を与えれば計算で確認できる)、H2 は n > 2000 の未解決の残り。
-- Python での全数探索で、5 < n ≤ 2000 のすべての n に p がある。

namespace OMA.R_oeis_a182663_R1

open OMA.S_oeis_a182663

/-- 有限範囲: `5 < n ≤ 2000` での主張。 -/
def H1 : Prop := ∀ n : ℕ, 5 < n → n ≤ 2000 → 0 < a n

/-- 残りの範囲: `n > 2000` での主張。 -/
def H2 : Prop := ∀ n : ℕ, 2000 < n → 0 < a n

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a182663.main := by
  intro h1 h2 n hn
  by_cases h : n ≤ 2000
  · exact h1 n hn h
  · exact h2 n (by omega)

end OMA.R_oeis_a182663_R1
