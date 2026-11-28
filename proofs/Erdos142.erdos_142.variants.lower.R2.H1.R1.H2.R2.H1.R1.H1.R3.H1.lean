import OMAReductions.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R1_H1_R3
import Mathlib

/-!
Behrend's lower bound for r_3, from Mathlib's `Behrend.roth_lower_bound`
(N * exp(-4 * sqrt(log N)) ≤ rothNumberNat N), transferred to `Erdos142.r 3 N`.
The bridge `r 3 N = addRothNumber (Icc 1 N)` is the one from the merged proof of
Erdos142.erdos_142.variants.lower.R1.H1.
-/

open Finset Function

namespace w1
open Erdos142 Finset
def yG (k N:ℕ):Set ℕ :=
 {Finset.card S | (S) (_:S⊆Finset.Icc 1 N) (_:(S:Set ℕ).IsAPOfLengthFree k)}
lemma qi {k N x:ℕ}:x∈yG k N ↔
  ∃ S:Finset ℕ,S⊆Finset.Icc 1 N∧(S:Set ℕ).IsAPOfLengthFree k∧S.card=x:=by
 constructor
 ·rintro ⟨S,h1,h2,h3⟩
  exact ⟨S,h1,h2,h3⟩
 ·rintro ⟨S,h1,h2,h3⟩
  exact ⟨S,h1,h2,h3⟩
lemma Cx (k:ℕ):(∅:Set ℕ).IsAPOfLengthFree k:=by
 intro t ht D3
 have h:=D3.card
 rw[Set.subset_empty_iff.mp ht] at h
 simp at h
 simp[←h]
lemma w2 (k N:ℕ):BddAbove (yG k N):=by
 refine ⟨N, ?_⟩
 intro x hx
 obtain ⟨S,hS, -,rfl⟩:=qi.1 hx
 simpa using card_le_card hS
lemma xi (k N:ℕ):(yG k N).Nonempty :=
 ⟨0,qi.2 ⟨∅,by simp,by simpa using Cx k,by simp⟩⟩
lemma M0 {k N:ℕ} (S:Finset ℕ) (hS:S⊆Finset.Icc 1 N)
  (hf:(S:Set ℕ).IsAPOfLengthFree k):S.card≤r k N :=
 le_csSup (w2 k N) (qi.2 ⟨S,hS,hf,rfl⟩)
lemma FL (k N:ℕ): ∃ S:Finset ℕ,S⊆Finset.Icc 1 N ∧
  (S:Set ℕ).IsAPOfLengthFree k∧S.card=r k N :=
 qi.1 (Nat.sSup_mem (xi k N) (w2 k N))
lemma FM {k:ℕ} (hk:2≤k) (S:Set ℕ) :
  S.IsAPOfLengthFree k↔ ∀ a d:ℕ,0<d→ ¬ (∀ i<k,a+i*d∈S):=by
 constructor
 ·intro h a d hd z9
  have hinj:Injective (fun i:ℕ=>a+i*d):=by
   intro i j hij
   have:i*d=j*d:=by simpa using hij
   exact Nat.eq_of_mul_eq_mul_right hd this
  have D3:Set.IsAPOfLength (((Finset.range k).image (fun i=>a+i*d):Finset ℕ):Set ℕ) (k:ℕ∞):=by
   refine ⟨a,d, ?_, ?_⟩
   ·show Set.encard _=_
    rw[Set.encard_coe_eq_coe_finsetCard,card_image_of_injective _ hinj,card_range]
   ·ext x
    simp[smul_eq_mul]
  have l4:(((Finset.range k).image (fun i=>a+i*d):Finset ℕ):Set ℕ)⊆S:=by
   intro x hx
   simp only[coe_image,coe_range,Set.mem_image,Set.mem_Iio] at hx
   obtain ⟨i,hi,rfl⟩:=hx
   exact z9 i hi
  have:=h _ l4 D3
  have:k≤1:=by exact_mod_cast this
  omega
 ·intro h t ht D3
  exfalso
  obtain ⟨a,d,ch,heq⟩:=D3
  rcases Nat.eq_zero_or_pos d with hd | hd
  ·subst hd
   have:t={a}:=by
    rw[heq]
    ext x
    simp only[smul_zero,add_zero,Set.mem_ofPred_eq,Set.mem_singleton_iff]
    constructor
    ·rintro ⟨n, -,rfl⟩
     rfl
    ·rintro rfl
     exact ⟨0,by exact_mod_cast(by omega:0<k),rfl⟩
   rw[this] at ch
   simp at ch
   have:k=1:=by exact_mod_cast ch.symm
   omega
  ·apply h a d hd
   intro i hi
   apply ht
   rw[heq]
   exact ⟨i,by exact_mod_cast hi,by simp[smul_eq_mul]⟩
lemma tR (S:Set ℕ):S.IsAPOfLengthFree ((3:ℕ):ℕ∞)↔ThreeAPFree S:=by
 rw[FM (by norm_num)]
 constructor
 ·intro h a ha b hb c hc pK
  by_contra vH
  rcases lt_or_gt_of_ne vH with xS | PY
  ·apply h a (b-a) (by omega)
   intro i hi
   interval_cases i
   ·simpa using ha
   ·have e:a+1*(b-a)=b:=by omega
    rw[e]
    exact hb
   ·have e:a+2*(b-a)=c:=by omega
    rw[e]
    exact hc
  ·apply h c (b-c) (by omega)
   intro i hi
   interval_cases i
   ·simpa using hc
   ·have e:c+1*(b-c)=b:=by omega
    rw[e]
    exact hb
   ·have e:c+2*(b-c)=a:=by omega
    rw[e]
    exact ha
 ·intro h a d hd z9
  have h0:=z9 0 (by norm_num)
  have h1:=z9 1 (by norm_num)
  have h2:=z9 2 (by norm_num)
  have:=h h0 h1 h2 (by ring)
  omega
lemma r4 (N:ℕ):r 3 N=addRothNumber (Finset.Icc 1 N):=by
 apply le_antisymm
 ·obtain ⟨S,hS,hf,hc⟩:=FL 3 N
  rw[←hc]
  exact((tR _).1 hf).le_addRothNumber hS
 ·obtain ⟨S,hS,hc,hf⟩:=addRothNumber_spec (Finset.Icc 1 N)
  rw[←hc]
  exact M0 S hS ((tR _).2 hf)
end w1

theorem OMA.solution :
    OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R1_H1_R3.H1 := by
  refine ⟨4, by norm_num, Filter.Eventually.of_forall fun N => ?_⟩
  have h := Behrend.roth_lower_bound (N := N)
  have e : Erdos142.r 3 N = rothNumberNat N := by
    rw [w1.r4, ← Finset.Ico_add_one_right_eq_Icc, addRothNumber_Ico]
    simp
  rw [e]
  exact h
