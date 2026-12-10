import OMAStatements.S_oeis_a235614

-- Reduction oeis-a235614.R1 of A235614.
-- Credit: @ToshikiShimizu
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.
-- H1 は有限範囲 2 < n ≤ 2000 (各 n に (k, t) を与えれば計算で確認できる)、H2 は n > 2000 の未解決の残り。
-- Python での全数探索で、2 < n ≤ 2000 のすべての n に (k, t) がある。

namespace OMA.R_oeis_a235614_R1

open OMA.S_oeis_a235614

/-- 有限範囲: `2 < n ≤ 2000` での主張。 -/
def H1 : Prop := ∀ n : ℕ, 2 < n → n ≤ 2000 → 0 < a n

/-- 残りの範囲: `n > 2000` での主張。 -/
def H2 : Prop := ∀ n : ℕ, 2000 < n → 0 < a n

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a235614.main := by
  intro h1 h2 n hn
  by_cases h : n ≤ 2000
  · exact h1 n hn h
  · exact h2 n (by omega)

end OMA.R_oeis_a235614_R1
