import OMAReductions.R_Erdos393_erdos_393_variants_berend_osgood_R1

/-! If f n = m ≥ 1 then the set of admissible gaps is nonempty (its infimum is positive), so f n is
attained by some factorisation s ⊆ [a, a + m] containing a and a + m. Translating it down by a
gives shifts S ⊆ [0, m] containing 0 and m with ∏ (a + j) = n!. -/

namespace OMA.R_Erdos393_erdos_393_variants_berend_osgood_R1_H2

open Finset Erdos393
open scoped Nat

theorem shifts (m n : ℕ) (hm : 1 ≤ m) (hf : f n = m) :
    ∃ a : ℕ, ∃ S : Finset ℕ, S ⊆ Finset.Icc 0 m ∧ 0 ∈ S ∧ m ∈ S ∧ ∏ j ∈ S, (a + j) = n ! := by
  have hpos : 0 < f n := by omega
  have hne := Nat.nonempty_of_pos_sInf hpos
  obtain ⟨_, a, s, hs, ha, hb, hprod⟩ := Nat.sInf_mem hne
  change s ⊆ Finset.Icc a (a + f n) at hs
  change a + f n ∈ s at hb
  change ∏ i ∈ s, i = n ! at hprod
  rw [hf] at hs hb
  have lea : ∀ i ∈ s, a ≤ i := fun i hi => (Finset.mem_Icc.mp (hs hi)).1
  have inj : Set.InjOn (fun i : ℕ => i - a) ↑s := by
    intro i hi j hj e
    have := lea i hi
    have := lea j hj
    simp only at e
    omega
  refine ⟨a, s.image (fun i => i - a), ?_, ?_, ?_, ?_⟩
  · intro i hi
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hi
    have := (Finset.mem_Icc.mp (hs hj)).2
    exact Finset.mem_Icc.mpr ⟨Nat.zero_le _, by omega⟩
  · exact Finset.mem_image.mpr ⟨a, ha, by simp⟩
  · exact Finset.mem_image.mpr ⟨a + m, hb, by omega⟩
  · rw [Finset.prod_image inj]
    exact (Finset.prod_congr rfl fun i hi => by have := lea i hi; omega).trans hprod

end OMA.R_Erdos393_erdos_393_variants_berend_osgood_R1_H2

theorem OMA.solution : OMA.R_Erdos393_erdos_393_variants_berend_osgood_R1.H2 :=
  fun m n hm hf => OMA.R_Erdos393_erdos_393_variants_berend_osgood_R1_H2.shifts m n hm hf
