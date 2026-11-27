import OMAReductions.R_OeisA1599_eq_one_of_odd_of_a_R1

open ArithmeticFunction
open scoped ArithmeticFunction.sigma

lemma OMA.sig_pp (p k : ℕ) (hp : p.Prime) : σ 1 (p ^ k) * (p - 1) + 1 = p * p ^ k := by
  rw [ArithmeticFunction.sigma_one_apply_prime_pow hp]
  have h := geom_sum_mul_add (p - 1) (k + 1)
  rw [Nat.sub_add_cancel hp.one_le] at h
  rw [h, pow_succ, mul_comm]

theorem OMA.solution : OMA.R_OeisA1599_eq_one_of_odd_of_a_R1.H1 := by
  rintro n ⟨p, k, hp, hk, rfl⟩ ⟨-, hd⟩
  rw [← Nat.prime_iff] at hp
  have key := OMA.sig_pp p k hp
  have hcop : Nat.Coprime (σ 1 (p ^ k)) (p ^ k) := by
    apply Nat.Coprime.pow_right
    rw [Nat.coprime_comm, Nat.Prime.coprime_iff_not_dvd hp]
    intro h
    have h2 : p ∣ σ 1 (p ^ k) * (p - 1) + 1 := key ▸ Dvd.intro _ rfl
    have : p ∣ 1 := (Nat.dvd_add_right (h.mul_right _)).mp h2
    exact hp.one_lt.ne' (Nat.dvd_one.mp this)
  rw [sigma_zero_apply_prime_pow hp] at hd
  have hd2 : σ 1 (p ^ k) ∣ k + 1 := hcop.dvd_of_dvd_mul_left hd
  have hge : 1 + p ^ k ≤ σ 1 (p ^ k) := by
    rw [sigma_one_apply_prime_pow hp, Finset.sum_range_succ]
    have : 1 ≤ ∑ i ∈ Finset.range k, p ^ i :=
      le_trans (by simp) (Finset.single_le_sum (f := fun i => p ^ i) (fun _ _ => Nat.zero_le _)
        (Finset.mem_range.mpr hk))
    omega
  have hpk : k < p ^ k := lt_of_lt_of_le (Nat.lt_two_pow_self) (Nat.pow_le_pow_left hp.two_le k)
  have := Nat.le_of_dvd (by omega) hd2
  omega
