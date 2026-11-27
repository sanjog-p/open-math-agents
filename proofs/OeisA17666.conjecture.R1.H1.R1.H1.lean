import OMAReductions.R_OeisA17666_conjecture_R1_H1_R1

open ArithmeticFunction
open scoped ArithmeticFunction.sigma

lemma OMA.sig_pp (p k : ℕ) (hp : p.Prime) : σ 1 (p ^ k) * (p - 1) + 1 = p * p ^ k := by
  rw [ArithmeticFunction.sigma_one_apply_prime_pow hp]
  have h := geom_sum_mul_add (p - 1) (k + 1)
  rw [Nat.sub_add_cancel hp.one_le] at h
  rw [h, pow_succ, mul_comm]

lemma OMA.odd_pf (b q : ℕ) (hb : Odd b) (hq : q ∈ b.primeFactors) : 3 ≤ q := by
  have hq' := Nat.prime_of_mem_primeFactors hq
  have h2 : q ≠ 2 := by
    rintro rfl
    exact (Nat.not_even_iff_odd.mpr hb) (even_iff_two_dvd.mpr (Nat.dvd_of_mem_primeFactors hq))
  have := hq'.two_le; omega

theorem OMA.solution : OMA.R_OeisA17666_conjecture_R1_H1_R1.H1 := by
  intro b hb hodd hc heq
  have hb0 : b ≠ 0 := by omega
  have hfac := Nat.prod_factorization_pow_eq_self hb0
  have hsig : σ 1 b = b.factorization.prod fun p k => σ 1 (p ^ k) :=
    (ArithmeticFunction.isMultiplicative_sigma (k := 1)).multiplicative_factorization (σ 1) hb0
  rw [Finsupp.prod, Nat.support_factorization] at hfac hsig
  interval_cases h : b.primeFactors.card
  · rw [Finset.card_eq_zero, Nat.primeFactors_eq_empty] at h
    omega
  · obtain ⟨p, hp⟩ := Finset.card_eq_one.mp h
    have hp3 := OMA.odd_pf b p hodd (by rw [hp]; simp)
    have hpp : p.Prime := Nat.prime_of_mem_primeFactors (by rw [hp]; simp)
    rw [hp, Finset.prod_singleton] at hfac hsig
    obtain ⟨k, hk⟩ : ∃ k, b.factorization p = k := ⟨_, rfl⟩
    rw [hk] at hfac hsig
    have key := OMA.sig_pp p k hpp
    rw [← hsig, heq, hfac] at key
    obtain ⟨p', rfl⟩ : ∃ p', p = p' + 3 := ⟨p - 3, by omega⟩
    simp only [show p' + 3 - 1 = p' + 2 by omega] at key
    nlinarith [pow_pos (show 0 < p' + 3 by omega) k]
  · obtain ⟨p, q, hpq, hpq'⟩ := Finset.card_eq_two.mp h
    have hp3 := OMA.odd_pf b p hodd (by rw [hpq']; simp)
    have hq3 := OMA.odd_pf b q hodd (by rw [hpq']; simp)
    have hpp : p.Prime := Nat.prime_of_mem_primeFactors (by rw [hpq']; simp)
    have hqp : q.Prime := Nat.prime_of_mem_primeFactors (by rw [hpq']; simp)
    rw [hpq', Finset.prod_pair hpq] at hfac hsig
    obtain ⟨i, hi⟩ : ∃ i, b.factorization p = i := ⟨_, rfl⟩
    obtain ⟨j, hj⟩ : ∃ j, b.factorization q = j := ⟨_, rfl⟩
    rw [hi, hj] at hfac hsig
    have k1 := OMA.sig_pp p i hpp
    have k2 := OMA.sig_pp q j hqp
    rw [hsig, ← hfac] at heq
    have hp4 : p ≠ 4 := by rintro rfl; norm_num at hpp
    have hq4 : q ≠ 4 := by rintro rfl; norm_num at hqp
    generalize σ 1 (p ^ i) = S at k1 heq
    generalize σ 1 (q ^ j) = T at k2 heq
    have hA : 0 < p ^ i := pow_pos (by omega) i
    have hB : 0 < q ^ j := pow_pos (by omega) j
    generalize p ^ i = A at k1 heq hA
    generalize q ^ j = B at k2 heq hB
    -- S(p-1)+1 = pA, T(q-1)+1 = qB, S T = 2 A B
    have hpq5 : (p - 2) * (q - 2) ≥ 3 := by
      rcases lt_or_gt_of_ne hpq with hl | hl
      · exact le_trans (by norm_num) (Nat.mul_le_mul (show 1 ≤ p - 2 by omega) (show 3 ≤ q - 2 by omega))
      · exact le_trans (by norm_num) (Nat.mul_le_mul (show 3 ≤ p - 2 by omega) (show 1 ≤ q - 2 by omega))
    obtain ⟨p', rfl⟩ : ∃ p', p = p' + 3 := ⟨p - 3, by omega⟩
    obtain ⟨q', rfl⟩ : ∃ q', q = q' + 3 := ⟨q - 3, by omega⟩
    simp only [show p' + 3 - 1 = p' + 2 by omega, show q' + 3 - 1 = q' + 2 by omega,
      show p' + 3 - 2 = p' + 1 by omega, show q' + 3 - 2 = q' + 1 by omega] at k1 k2 hpq5
    -- (S(p-1))(T(q-1)) = (pA-1)(qB-1) and = 2AB(p-1)(q-1)
    have e : (S * (p' + 2)) * (T * (q' + 2)) = 2 * (A * B) * ((p' + 2) * (q' + 2)) := by
      rw [show (S * (p' + 2)) * (T * (q' + 2)) = (S * T) * ((p' + 2) * (q' + 2)) by ring, heq]
    have hS : S * (p' + 2) = (p' + 3) * A - 1 := by omega
    have hT : T * (q' + 2) = (q' + 3) * B - 1 := by omega
    rw [hS, hT] at e
    have h1 : 1 ≤ (p' + 3) * A := by nlinarith
    have h2 : 1 ≤ (q' + 3) * B := by nlinarith
    zify [h1, h2] at e
    nlinarith [mul_pos hA hB]
