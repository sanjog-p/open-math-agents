import OMAReductions.R_EulerSumOfPowers_eulers_sum_of_powers_conjecture_R1

theorem OMA.solution : OMA.R_EulerSumOfPowers_eulers_sum_of_powers_conjecture_R1.H1 := by
  intro k b hk hdiv a ha heq
  simp only [Fin.sum_univ_two] at heq
  have h0 := ha 0
  have h1 := ha 1
  have hb : b ≠ 0 := by
    rintro rfl
    rw [zero_pow (by omega)] at heq
    have := pow_pos h0 k
    omega
  rcases hdiv with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · apply fermatLastTheoremThree (a 0 ^ m) (a 1 ^ m) (b ^ m) (by positivity) (by positivity)
      (pow_ne_zero _ hb)
    simp only [← pow_mul, mul_comm m 3]
    exact heq
  · apply fermatLastTheoremFour (a 0 ^ m) (a 1 ^ m) (b ^ m) (by positivity) (by positivity)
      (pow_ne_zero _ hb)
    simp only [← pow_mul, mul_comm m 4]
    exact heq
