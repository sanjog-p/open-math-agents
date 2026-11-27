import OMAReductions.R_Fermat_fermat_number_are_composite_R1

lemma OMA.iter (p k : ℕ) : 2 ^ 2 ^ k % p = (fun x => x * x % p)^[k] (2 % p) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', ← ih, pow_succ, pow_mul, sq, Nat.mul_mod]

lemma OMA.aux (n m p : ℕ) (h : (fun x => x * x % p)^[n] (2 % p) + 1 = p) (hp : 2 ≤ p)
    (hm : m ≤ n) (hlt : p < 2 ^ 2 ^ m) : ¬ Prime n.fermatNumber := by
  rw [← Nat.prime_iff, Nat.fermatNumber]
  have hd : p ∣ 2 ^ 2 ^ n + 1 := by
    apply Nat.dvd_of_mod_eq_zero
    rw [Nat.add_mod, OMA.iter, Nat.one_mod_eq_one.mpr (by omega), h]
    simp
  have : 2 ^ 2 ^ m ≤ 2 ^ 2 ^ n :=
    Nat.pow_le_pow_right (by norm_num) (Nat.pow_le_pow_right (by norm_num) hm)
  exact Nat.not_prime_of_dvd_of_lt hd hp (by omega)

theorem OMA.solution : OMA.R_Fermat_fermat_number_are_composite_R1.H1 := by
  intro n h1 h2
  interval_cases n
  · exact OMA.aux _ 5 641 (by decide) (by norm_num) (by norm_num) (by norm_num)
  · exact OMA.aux _ 6 274177 (by decide) (by norm_num) (by norm_num) (by norm_num)
  · exact OMA.aux _ 7 59649589127497217 (by decide) (by norm_num) (by norm_num) (by norm_num)
  · exact OMA.aux _ 8 1238926361552897 (by decide) (by norm_num) (by norm_num) (by norm_num)
  · exact OMA.aux _ 8 2424833 (by decide) (by norm_num) (by norm_num) (by norm_num)
  · exact OMA.aux _ 8 45592577 (by decide) (by norm_num) (by norm_num) (by norm_num)
  · exact OMA.aux _ 8 319489 (by decide) (by norm_num) (by norm_num) (by norm_num)
  · exact OMA.aux _ 8 114689 (by decide) (by norm_num) (by norm_num) (by norm_num)
  · exact OMA.aux _ 8 2710954639361 (by decide) (by norm_num) (by norm_num) (by norm_num)
  · exact OMA.aux _ 8 116928085873074369829035993834596371340386703423373313 (by decide) (by norm_num) (by norm_num) (by norm_num)
  · exact OMA.aux _ 8 1214251009 (by decide) (by norm_num) (by norm_num) (by norm_num)
  · exact OMA.aux _ 8 825753601 (by decide) (by norm_num) (by norm_num) (by norm_num)
  · exact OMA.aux _ 8 31065037602817 (by decide) (by norm_num) (by norm_num) (by norm_num)
  · exact OMA.aux _ 8 13631489 (by decide) (by norm_num) (by norm_num) (by norm_num)
  · exact OMA.aux _ 8 70525124609 (by decide) (by norm_num) (by norm_num) (by norm_num)
