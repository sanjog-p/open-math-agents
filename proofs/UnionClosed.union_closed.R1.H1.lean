import OMAReductions.R_UnionClosed_union_closed_R1

theorem OMA.solution : OMA.R_UnionClosed_union_closed_R1.H1 := by
  intro m A x hA hx
  have hinj : (A.filter (fun X => x ∉ X)).card ≤ (A.filter (fun X => x ∈ X)).card := by
    apply Finset.card_le_card_of_injOn (fun X => X ∪ {x})
    · intro X hX
      simp only [Finset.coe_filter, Set.mem_ofPred_eq] at hX ⊢
      exact ⟨hA X hX.1 {x} hx, by simp⟩
    · intro X hX Y hY hXY
      simp only [Finset.coe_filter, Set.mem_ofPred_eq] at hX hY
      have := congrArg (fun Z => Z.erase x) hXY
      simp only [Finset.union_singleton, Finset.erase_insert hX.2, Finset.erase_insert hY.2] at this
      exact this
  have hsplit := Finset.card_filter_add_card_filter_not (s := A) (fun X => x ∈ X)
  have : (A.card : ℚ) ≤ 2 * (A.filter (fun X => x ∈ X)).card := by
    have : A.card ≤ 2 * (A.filter (fun X => x ∈ X)).card := by omega
    exact_mod_cast this
  linarith
