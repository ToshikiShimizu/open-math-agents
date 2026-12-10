import OMAStatements.S_oeis_a346501

-- Reduction oeis-a346501.R1 of A346501.
-- Credit: @ToshikiShimizu
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.
-- H1 は有限範囲 3 ≤ n ≤ 300 (各 n に合成数 k の素因数分解を与えれば計算で確認できる)、H2 は n > 300 の未解決の残り。

namespace OMA.R_oeis_a346501_R1

open OMA.S_oeis_a346501

/-- 有限範囲: `3 ≤ n ≤ 300` での主張。 -/
def H1 : Prop := ∀ n : ℕ, 3 ≤ n → n ≤ 300 → 0 < a n

/-- 残りの範囲: `n > 300` での主張。 -/
def H2 : Prop := ∀ n : ℕ, 300 < n → 0 < a n

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a346501.main := by
  intro h1 h2 n hn
  by_cases h : n ≤ 300
  · exact h1 n hn h
  · exact h2 n (by omega)

end OMA.R_oeis_a346501_R1
