import OMAReductions.R_Mathoverflow17560_mathoverflow_17560_R1

theorem OMA.solution : OMA.R_Mathoverflow17560_mathoverflow_17560_R1.H1 := by
  rintro x ⟨q, rfl⟩ ⟨m, hm⟩
  have hmpos : (0 : ℝ) < m := hm ▸ Real.rpow_pos_of_pos (by norm_num) _
  have hm1 : (1 : ℝ) ≤ m := by
    have : 0 < m := by exact_mod_cast hmpos
    exact_mod_cast this
  have hden : (m : ℝ) ^ q.den = (2 : ℝ) ^ q.num := by
    rw [← hm, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), ← Real.rpow_intCast]
    congr 1
    have := Rat.mul_den_eq_num q
    exact_mod_cast this
  have hnum : 0 ≤ q.num := by
    by_contra h
    push Not at h
    have h1 : (2 : ℝ) ^ q.num < 1 := zpow_lt_one_of_neg₀ (by norm_num) h
    have h2 : (1 : ℝ) ≤ (m : ℝ) ^ q.den := one_le_pow₀ hm1
    linarith
  obtain ⟨a, ha⟩ : ∃ a : ℕ, q.num = a := ⟨q.num.toNat, (Int.toNat_of_nonneg hnum).symm⟩
  rw [ha, zpow_natCast] at hden
  have hnat : m ^ q.den = 2 ^ a := by exact_mod_cast hden
  have hm0 : m ≠ 0 := by rintro rfl; simp at hmpos
  have hk := Nat.eq_prime_pow_of_unique_prime_dvd hm0 (p := 2) (fun {d} hd hdm => by
    have : d ∣ 2 ^ a := hnat ▸ dvd_pow hdm q.den_pos.ne'
    exact (Nat.prime_dvd_prime_iff_eq hd Nat.prime_two).mp (hd.dvd_of_dvd_pow this))
  obtain ⟨k, hk'⟩ : ∃ k, m.primeFactorsList.length = k := ⟨_, rfl⟩
  rw [hk'] at hk
  refine ⟨k, ?_⟩
  rw [hk] at hm
  push_cast at hm
  rw [← Real.rpow_natCast] at hm
  have h1 := (Real.rpow_le_rpow_left_iff (by norm_num : (1:ℝ) < 2)).mp hm.le
  have h2 := (Real.rpow_le_rpow_left_iff (by norm_num : (1:ℝ) < 2)).mp hm.ge
  exact le_antisymm h1 h2
