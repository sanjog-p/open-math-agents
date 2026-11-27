import OMAReductions.R_OeisA108569_conjecture_R2_H1_R1

theorem OMA.solution : OMA.R_OeisA108569_conjecture_R2_H1_R1.H1 := by
  intro p hp hodd hc heq
  have hp3 : 3 ≤ p := by
    obtain ⟨k, hk⟩ := hodd; have := hp.two_le; omega
  rw [Nat.totient_prime hp] at heq hc
  set m := p + (p - 1) with hm
  have hm5 : 5 ≤ m := by omega
  have hmodd : Odd m := ⟨p - 1, by omega⟩
  have key := Nat.totient_mul_prod_primeFactors m
  rw [← heq] at key
  have hodd' : ∀ q ∈ m.primeFactors, 3 ≤ q := by
    intro q hq
    have hq' := Nat.prime_of_mem_primeFactors hq
    have h2 : q ≠ 2 := by
      rintro rfl
      exact (Nat.not_even_iff_odd.mpr hmodd) (even_iff_two_dvd.mpr (Nat.dvd_of_mem_primeFactors hq))
    have := hq'.two_le; omega
  interval_cases h : m.primeFactors.card
  · rw [Finset.card_eq_zero, Nat.primeFactors_eq_empty] at h
    omega
  · obtain ⟨q, hq⟩ := Finset.card_eq_one.mp h
    rw [hq] at key hodd'
    simp at key hodd'
    obtain ⟨q', rfl⟩ : ∃ q', q = q' + 3 := ⟨q - 3, by omega⟩
    obtain ⟨p', hp'⟩ : ∃ p', p = p' + 3 := ⟨p - 3, by omega⟩
    rw [hm, hp'] at key
    simp only [show p' + 3 - 1 = p' + 2 by omega, show q' + 3 - 1 = q' + 2 by omega] at key
    nlinarith
  · obtain ⟨a, b, hab, hq⟩ := Finset.card_eq_two.mp h
    rw [hq] at key hodd'
    simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq] at hodd'
    rw [Finset.prod_pair hab, Finset.prod_pair hab] at key
    obtain ⟨ha, hb⟩ := hodd'
    -- key : (p-1) * (a*b) = m * ((a-1)*(b-1)), and m = 2(p-1)+1
    have hne : a ≠ b := hab
    have h2 : 2 * ((a - 1) * (b - 1)) ≥ a * b := by
      rcases lt_or_gt_of_ne hne with hl | hl
      · obtain ⟨a', rfl⟩ : ∃ a', a = a' + 3 := ⟨a - 3, by omega⟩
        obtain ⟨b', rfl⟩ : ∃ b', b = b' + 4 := ⟨b - 4, by omega⟩
        simp only [show a' + 3 - 1 = a' + 2 by omega, show b' + 4 - 1 = b' + 3 by omega]
        nlinarith
      · obtain ⟨b', rfl⟩ : ∃ b', b = b' + 3 := ⟨b - 3, by omega⟩
        obtain ⟨a', rfl⟩ : ∃ a', a = a' + 4 := ⟨a - 4, by omega⟩
        simp only [show a' + 4 - 1 = a' + 3 by omega, show b' + 3 - 1 = b' + 2 by omega]
        nlinarith
    obtain ⟨p', hp'⟩ : ∃ p', p = p' + 3 := ⟨p - 3, by omega⟩
    rw [hm, hp'] at key
    simp only [show p' + 3 - 1 = p' + 2 by omega] at key
    have hX : 0 < (a - 1) * (b - 1) := Nat.mul_pos (by omega) (by omega)
    generalize (a - 1) * (b - 1) = X at key h2 hX
    generalize a * b = Y at key h2
    nlinarith
