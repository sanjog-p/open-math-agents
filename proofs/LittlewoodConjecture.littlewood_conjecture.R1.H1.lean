import OMAReductions.R_LittlewoodConjecture_littlewood_conjecture_R1

open Filter

theorem OMA.solution : OMA.R_LittlewoodConjecture_littlewood_conjecture_R1.H1 := by
  rintro α β ⟨q, rfl⟩
  set u : ℕ → ℝ := fun n => n * distToNearestInt (n * (q : ℝ)) * distToNearestInt (n * β) with hu
  have hnn : ∀ n, 0 ≤ u n := fun n => by
    simp only [hu, distToNearestInt]; positivity
  have hfreq : ∃ᶠ n in atTop, u n = 0 := by
    rw [frequently_atTop]
    intro N
    refine ⟨N * q.den, Nat.le_mul_of_pos_right N q.den_pos, ?_⟩
    have h : ((N * q.den : ℕ) : ℝ) * (q : ℝ) = ((N * q.num : ℤ) : ℝ) := by
      push_cast
      rw [mul_assoc, ← Rat.cast_natCast q.den, ← Rat.cast_mul, mul_comm (q.den : ℚ) q,
        Rat.mul_den_eq_num]
      simp
    simp only [hu, h, distToNearestInt, round_intCast, sub_self, abs_zero, mul_zero, zero_mul]
  rw [liminf_eq]
  have hset : {a : ℝ | ∀ᶠ n in atTop, a ≤ u n} = Set.Iic 0 := by
    ext a
    simp only [Set.mem_ofPred_eq, Set.mem_Iic]
    constructor
    · intro h
      obtain ⟨n, h1, h2⟩ := (h.and_frequently hfreq).exists
      linarith
    · intro h
      exact Eventually.of_forall fun n => le_trans h (hnn n)
  rw [hset, csSup_Iic]
