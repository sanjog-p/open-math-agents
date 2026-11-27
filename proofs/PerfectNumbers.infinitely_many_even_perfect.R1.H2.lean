import OMAReductions.R_PerfectNumbers_infinitely_many_even_perfect_R1

open ArithmeticFunction

theorem OMA.solution : OMA.R_PerfectNumbers_infinitely_many_even_perfect_R1.H2 := by
  intro k pr
  have hm : 0 < mersenne (k + 1) := pr.pos
  have hk : 1 ≤ 2 ^ k := Nat.one_le_two_pow
  have hodd : Odd (mersenne (k + 1)) := ⟨2 ^ k - 1, by simp only [mersenne, pow_succ]; omega⟩
  have hcop : Nat.Coprime (2 ^ k) (mersenne (k + 1)) :=
    Nat.Coprime.pow_left k (Nat.coprime_two_left.mpr hodd)
  rw [Nat.perfect_iff_sum_divisors_eq_two_mul (by positivity), ← sigma_one_apply,
    isMultiplicative_sigma.map_mul_of_coprime hcop,
    sigma_one_apply_prime_pow Nat.prime_two, ← pow_one (mersenne (k + 1)),
    sigma_one_apply_prime_pow pr, pow_one]
  have hg : ∑ i ∈ Finset.range (k + 1), 2 ^ i = mersenne (k + 1) := by
    simp only [mersenne]
    have := Nat.geomSum_eq (le_refl 2) (k + 1)
    rw [this]; simp
  rw [hg, Finset.sum_range_succ, Finset.sum_range_one, pow_zero, pow_one]
  simp only [mersenne]
  have h1 : 1 ≤ 2 ^ (k + 1) := Nat.one_le_two_pow
  rw [Nat.add_sub_cancel' h1, pow_succ]
  ring
