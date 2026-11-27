import OMAReductions.R_SolitaryNumber_is_ten_solitary_R1

open ArithmeticFunction
open scoped ArithmeticFunction.sigma

lemma OMA.recip (m : ℕ) (hm : 0 < m) :
    (σ 1 m : ℚ) / m = ∑ d ∈ m.divisors, (1 : ℚ) / d := by
  rw [sigma_one_apply, ← Nat.sum_div_divisors m (fun d => d), Nat.cast_sum, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro d hd
  have hdm := Nat.dvd_of_mem_divisors hd
  have hd0 : (d : ℚ) ≠ 0 := by
    have := Nat.pos_of_mem_divisors hd; positivity
  rw [Nat.cast_div hdm hd0]
  field_simp

theorem OMA.solution : OMA.R_SolitaryNumber_is_ten_solitary_R1.H1 := by
  intro m hm heven heq
  have h5 : 5 ∣ m := by
    have : 5 ∣ 18 * m := ⟨2 * σ 1 m, by omega⟩
    exact (Nat.Coprime.dvd_mul_left (by norm_num)).mp this
  have h10 : 10 ∣ m := Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num) (even_iff_two_dvd.mp heven) h5
  have hsub : (10 : ℕ).divisors ⊆ m.divisors := Nat.divisors_subset_of_dvd (by omega) h10
  have hr := OMA.recip m hm
  have hval : (σ 1 m : ℚ) / m = 9 / 5 := by
    rw [div_eq_iff (by positivity)]
    have : ((σ 1 m * 10 : ℕ) : ℚ) = ((18 * m : ℕ) : ℚ) := by rw [heq]
    push_cast at this
    linarith
  by_contra hne
  have hmem : m ∈ m.divisors \ (10 : ℕ).divisors := by
    simp only [Finset.mem_sdiff, Nat.mem_divisors, dvd_refl, true_and]
    refine ⟨by omega, fun h => hne ?_⟩
    have := Nat.le_of_dvd (by norm_num) h.1
    have := Nat.le_of_dvd hm h10
    omega
  have hsplit := Finset.sum_sdiff hsub (f := fun d : ℕ => (1 : ℚ) / d)
  have h10v : ∑ d ∈ (10 : ℕ).divisors, (1 : ℚ) / d = 9 / 5 := by decide +kernel
  have hpos : 0 < ∑ d ∈ m.divisors \ (10 : ℕ).divisors, (1 : ℚ) / d := by
    apply Finset.sum_pos'
    · intro i hi; positivity
    · exact ⟨m, hmem, by positivity⟩
  linarith
