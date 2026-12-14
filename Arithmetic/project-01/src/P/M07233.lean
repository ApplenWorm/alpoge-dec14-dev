import Mathlib
import P.M34023
import P.M68264
import P.M04783
import P.M83854
import P.M11879
import P.M27335
import P.M67513
import P.M10378
import P.M97476

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace w510821.C

open w099071 w211692 w160848 MvPolynomial
open w598703 (w627172)

noncomputable section

def w753253 : Prop :=
  ∀ (K : IntermediateField ℚ ℂ), Countable K → ∀ (ι : Type) (δ : ℕ) (ξ : ι → ℂ), 1 ≤ δ →
    (∀ S : Finset ι, AlgebraicIndependent K (fun i : S => ξ i) ∨ w287700 K δ ξ S) → ∀ i a : ι,
      Transcendental K (ξ i) → ∀ N : ℕ, w528275 N (ξ i) (ξ a) → N ≤ δ

def w021820 : Prop :=
  ∀ (n δ : ℕ) (K k : IntermediateField ℚ ℂ) (x : Fin n → ℂ)
    (J T1 I : Finset (Fin n)), K ≤ k → v010796 k x J T1 I → 2 ≤ δ →
    ∃ (w930011 : ℕ) (C : IntermediateField ℚ ℂ) (D : Derivation C ℂ ℂ) (t P Q R : Fin n → ℂ)
      (w : Option (Fin n) → ℂ) (a : Fin n → Option (Fin n)) (ξ : Fin n → ℂ),
      w930011 ≤ δ ^ ex n ∧ (∀ z, z ∈ C ↔ D z = 0) ∧ IsAlgClosed C ∧ (∀ c : K, (c : ℂ) ∈ C) ∧
      w987886 K w930011 δ ξ x ∧ ξ = w178212 Q R ∧ (∀ i, i ∉ J → D (t i) ≠ 0) ∧ (∀ i, Q i ^ 3 ≠ R i ^ 2) ∧
      (∀ i, D (P i) = D (t i) * (P i ^ 2 - Q i) ∧ D (Q i) = D (t i) * (4 * (P i * Q i - R i)) ∧
        D (R i) = D (t i) * (6 * (P i * R i - Q i ^ 2))) ∧
      (∀ i, i ∈ J → ξ i ∈ C) ∧
      ∀ i, i ∉ J → (∀ b, a i = some b → b ∈ T1 \ I) ∧ t i ∈ IntermediateField.adjoin C {w (a i)}

theorem w728312 (rat : w275580) (log : w938007) (phi : w364640) : w753253 :=
  fun K hK _ _ _ h1 c i a tr N h => @w510821.R.w777676 rat log phi K hK _ _ _ h1 c i a tr N h

theorem w279357 {K : IntermediateField ℚ ℂ} {n : ℕ} {d d' e : ℕ} {ξ x : Fin n → ℂ} (h : w987886 K d e ξ x)
    (hd : d ≤ d') : w987886 K d' e ξ x := by
  refine ⟨h.1, h.2.1, fun S => (h.2.2 S).imp id fun ⟨G, h1, h2, h3, h4⟩ => ⟨G, h1, h2.trans hd, h3, h4⟩⟩

theorem w343924 {n : ℕ} {K k : IntermediateField ℚ ℂ} (w284538 : K ≤ k) {x ξ : Fin n → ℂ} {d e : ℕ}
    (h : w987886 K d e ξ x) {i : Fin n} (hi : ¬ IsAlgebraic k (x i)) : Transcendental K (ξ i) := by
  rintro ⟨p, hp0, hp⟩
  apply hi
  have h1 : aeval ξ (Polynomial.aeval (X i : MvPolynomial (Fin n) K) p) = 0 := by
    rw [← Polynomial.aeval_algHom_apply, aeval_X]
    exact hp
  have h2 := h.1 _ h1
  rw [← Polynomial.aeval_algHom_apply, aeval_X] at h2
  let φ : K →+* k := IntermediateField.inclusion w284538
  exact w532189 φ (fun _ => rfl) ⟨p, hp0, h2⟩

theorem w000611 {C : IntermediateField ℚ ℂ} {u v : ℂ} (h : v857391 C {u, v} ≤ 1) :
    ∃ H : MvPolynomial (Fin 2) C, H ≠ 0 ∧ aeval ![u, v] H = 0 := by
  by_cases huv : u = v
  · refine ⟨X 0 - X 1, ?_, by simp [huv]⟩
    intro h0
    have h2 := congrArg (MvPolynomial.eval (fun j : Fin 2 => if j = 0 then (1 : C) else 0)) h0
    simp at h2
  · by_contra hno
    push Not at hno
    have hind : AlgebraicIndependent C ![u, v] := by
      rw [algebraicIndependent_iff]
      intro H hH
      by_contra h0
      exact hno H h0 hH
    have h1 : (AlgebraicIndependent.matroid C ℂ).Indep {u, v} := by
      rw [AlgebraicIndependent.matroid_indep_iff]
      have := hind.to_subtype_range
      have e : Set.range ![u, v] = {u, v} := by
        ext z
        simp [Matrix.range_cons, Set.mem_insert_iff, eq_comm]
        exact or_comm
      rw [e] at this
      exact this
    have h2 := h1.eRk_eq_encard
    rw [Set.encard_pair huv] at h2
    have h3 : v857391 C {u, v} = 2 := h2
    rw [h3] at h
    exact absurd h (by decide)

theorem w395813 {L1 L2 : Type} [Field L1] [Field L2] [Algebra L1 ℂ] [Algebra L2 ℂ] (φ : L1 →+* L2)
    (hφ : ∀ c, algebraMap L2 ℂ (φ c) = algebraMap L1 ℂ c) (A : Set ℂ) : v857391 L2 A ≤ v857391 L1 A := by
  obtain ⟨B, hB⟩ := (AlgebraicIndependent.matroid L2 ℂ).exists_isBasis' A
  show (AlgebraicIndependent.matroid L2 ℂ).eRk A ≤ (AlgebraicIndependent.matroid L1 ℂ).eRk A
  rw [← hB.encard_eq_eRk]
  have h1 := hB.indep
  rw [AlgebraicIndependent.matroid_indep_iff] at h1
  have hind : (AlgebraicIndependent.matroid L1 ℂ).Indep B := by
    rw [AlgebraicIndependent.matroid_indep_iff]
    unfold AlgebraicIndepOn at h1 ⊢
    rw [algebraicIndependent_iff] at h1 ⊢
    intro p hp
    have e : (algebraMap L2 ℂ).comp φ = algebraMap L1 ℂ := RingHom.ext hφ
    have h2 := h1 (MvPolynomial.map φ p) (by
      rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_map, e, ← MvPolynomial.aeval_def]
      exact hp)
    exact MvPolynomial.map_injective φ φ.injective (by rw [h2, map_zero])
  exact hind.encard_le_eRk_of_subset hB.subset

theorem w940527 {n : ℕ} {K C : IntermediateField ℚ ℂ} (hKC : ∀ c : K, (c : ℂ) ∈ C) {J T1 I S : Finset (Fin n)}
    (w153368 : I ⊆ T1) (w159584 : Disjoint S J) {t ξ : Fin n → ℂ} {w : Option (Fin n) → ℂ} {a : Fin n → Option (Fin n)}
    (hJC : ∀ i, i ∈ J → ξ i ∈ C)
    (w630299 : ∀ i, i ∉ J → (∀ b, a i = some b → b ∈ T1 \ I) ∧ t i ∈ IntermediateField.adjoin C {w (a i)})
    (h : (S.card : ℕ∞) + 1 ≤ v857391 C (Set.range fun i : S => t i) + v857391 C (Set.range fun i : S => ξ i)) :
    S.card + w627172 K (fun i : J => ξ i) + I.card ≤ T1.card + w627172 K ξ := by
  classical
  let w696482 : Finset (Option (Fin n)) := insert none ((T1 \ I).image some)
  have w038255 : v857391 C (Set.range fun i : S => t i) ≤ (((T1 \ I).card + 1 : ℕ) : ℕ∞) := by
    have hsub : ∀ z ∈ Set.range (fun i : S => t i),
        IsAlgebraic (IntermediateField.adjoin C (w '' (w696482 : Set (Option (Fin n))))) z := by
      rintro _ ⟨i, rfl⟩
      have hi : (i : Fin n) ∉ J := fun h => Finset.disjoint_left.mp w159584 i.2 h
      obtain ⟨ha, hti⟩ := w630299 i hi
      have hw : w (a i) ∈ w '' (w696482 : Set (Option (Fin n))) := by
        refine ⟨a i, ?_, rfl⟩
        cases hai : a i with
        | none => simp [w696482]
        | some b => simpa [w696482] using ha b hai
      have hmem : t i ∈ IntermediateField.adjoin C (w '' (w696482 : Set (Option (Fin n)))) :=
        IntermediateField.adjoin.mono C _ _ (Set.singleton_subset_iff.mpr hw) hti
      exact isAlgebraic_algebraMap (R := IntermediateField.adjoin C (w '' (w696482 : Set (Option (Fin n)))))
        (A := ℂ) ⟨t i, hmem⟩
    have h1 := w211692.S.w156001.w736230 C ℂ _ _ hsub
    calc v857391 C (Set.range fun i : S => t i)
        ≤ v857391 C ((Set.range fun i : S => t i) ∪ w '' (w696482 : Set (Option (Fin n)))) :=
          (AlgebraicIndependent.matroid C ℂ).eRk_mono Set.subset_union_left
      _ = v857391 C (w '' (w696482 : Set (Option (Fin n)))) := h1
      _ ≤ (w '' (w696482 : Set (Option (Fin n)))).encard := (AlgebraicIndependent.matroid C ℂ).eRk_le_encard _
      _ ≤ (w696482 : Set (Option (Fin n))).encard := Set.encard_image_le _ _
      _ = (w696482.card : ℕ∞) := Set.encard_coe_eq_coe_finsetCard _
      _ ≤ (((T1 \ I).card + 1 : ℕ) : ℕ∞) := by
        have h2 : w696482.card ≤ (T1 \ I).card + 1 := by
          refine (Finset.card_insert_le _ _).trans ?_
          rw [Finset.card_image_of_injective _ (Option.some_injective _)]
        exact_mod_cast h2
  set A : Set ℂ := Set.range ξ with w948971
  set B : Set ℂ := Set.range fun i : J => ξ i with w332491
  have hBA : A ∪ B = A := Set.union_eq_left.mpr (by rintro _ ⟨j, rfl⟩; exact ⟨j, rfl⟩)
  have hc := w211692.S.w156001.w936375 K ℂ A B
  rw [hBA] at hc
  have hsub : ∀ z ∈ IntermediateField.adjoin K B, z ∈ C := by
    intro z hz
    have h1 : (IntermediateField.adjoin K B).toSubfield ≤ C.toSubfield := by
      rw [IntermediateField.adjoin_toSubfield]
      apply Subfield.closure_le.mpr
      rintro _ (⟨c, rfl⟩ | ⟨j, rfl⟩)
      · exact hKC c
      · exact hJC j j.2
    exact h1 hz
  let φ : IntermediateField.adjoin K B →+* C :=
    { toFun := fun c => ⟨c, hsub c c.2⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  have h2 : v857391 C A ≤ v857391 (IntermediateField.adjoin K B) A := w395813 φ (fun _ => rfl) A
  have h3 : v857391 C (Set.range fun i : S => ξ i) ≤ v857391 C A :=
    (AlgebraicIndependent.matroid C ℂ).eRk_mono (by rintro _ ⟨i, rfl⟩; exact ⟨i, rfl⟩)
  have hξ : ((w627172 K ξ : ℕ) : ℕ∞) = v857391 K A := w598703.w645496.w447801 ξ
  have w743141 : ((w627172 K (fun i : J => ξ i) : ℕ) : ℕ∞) = v857391 K B := w598703.w645496.w447801 _
  have key : ((S.card + 1 + w627172 K (fun i : J => ξ i) : ℕ) : ℕ∞) ≤
      (((T1 \ I).card + 1 + w627172 K ξ : ℕ) : ℕ∞) := by
    have e1 : ((S.card + 1 + w627172 K (fun i : J => ξ i) : ℕ) : ℕ∞) = (S.card : ℕ∞) + 1 + v857391 K B := by
      push_cast
      rw [w743141]
    have e2 : (((T1 \ I).card + 1 + w627172 K ξ : ℕ) : ℕ∞) = (((T1 \ I).card + 1 : ℕ) : ℕ∞) + v857391 K A := by
      push_cast
      rw [hξ]
    rw [e1, e2]
    calc (S.card : ℕ∞) + 1 + v857391 K B
        ≤ v857391 C (Set.range fun i : S => t i) + v857391 C (Set.range fun i : S => ξ i) + v857391 K B := add_le_add h le_rfl
      _ ≤ (((T1 \ I).card + 1 : ℕ) : ℕ∞) + v857391 (IntermediateField.adjoin K B) A + v857391 K B :=
          add_le_add (add_le_add w038255 (h3.trans h2)) le_rfl
      _ = (((T1 \ I).card + 1 : ℕ) : ℕ∞) + v857391 K A := by
          rw [hc]
          ring
  have w415429 : S.card + 1 + w627172 K (fun i : J => ξ i) ≤ (T1 \ I).card + 1 + w627172 K ξ := by exact_mod_cast key
  have w361782 : (T1 \ I).card = T1.card - I.card := Finset.card_sdiff_of_subset w153368
  have hle : I.card ≤ T1.card := Finset.card_le_card w153368
  omega

theorem w904326 (hL : w753253) (hW : w021820) (w775088 : w275580) : w166946 := by
  intro n δ K k x J T1 I w284538 pos hδ
  classical
  have hKc : Countable K := by
    have := pos.w361913
    exact Function.Injective.countable (f := fun c : K => (⟨c, w284538 c.2⟩ : k))
      (fun a b h => Subtype.ext (congrArg (fun z : k => (z : ℂ)) h))
  obtain ⟨w930011, C, D, t, P, Q, R, w, a, ξ, w520930, hCD, w706239, hKC, w462920, hξ, w378312, hQR, w646797, hJC, w630299⟩ :=
    hW n δ K k x J T1 I w284538 pos hδ
  have w923568 : w987886 K (δ ^ ex n) δ ξ x := w279357 w462920 w520930
  refine ⟨ξ, w923568, ?_, ?_⟩
  · intro i a' N hi h
    have hi' : ¬ IsAlgebraic k (x i) := fun h' => hi ((pos.mem i).mpr h')
    exact hL K hKc (Fin n) (δ ^ ex n) ξ (Nat.one_le_pow _ _ (by omega)) w923568.2.2 i a'
      (w343924 w284538 w923568 hi') N h
  · intro S w159584 w916552
    by_cases hS : S = ∅
    · subst hS
      have h1 : w627172 K (fun i : J => ξ i) ≤ w627172 K ξ :=
        w810099.w247991.w739447 _ _ fun j => isAlgebraic_algebraMap (R := IntermediateField.adjoin K (Set.range ξ))
          (A := ℂ) ⟨ξ j, IntermediateField.subset_adjoin _ _ ⟨j, rfl⟩⟩
      have h2 : I.card ≤ T1.card := Finset.card_le_card pos.sub
      simp only [Finset.card_empty]
      omega
    · have w713276 : Nonempty S := by
        obtain ⟨i, hi⟩ := Finset.nonempty_iff_ne_empty.mpr hS
        exact ⟨⟨i, hi⟩⟩
      have w273250 : ∀ i ∈ S, i ∉ J := fun i hi w028466 => Finset.disjoint_left.mp w159584 hi w028466
      have hconst : ∀ f : ℂ, D f = 0 → ∃ c : C, algebraMap C ℂ c = f := fun f hf =>
        ⟨⟨f, (hCD f).mpr hf⟩, rfl⟩
      have hA := w211692.v527048.w602814 C ℂ D hconst S (fun i : S => t i) (fun i => P i) (fun i => Q i) (fun i => R i)
        (fun i => w378312 i (w273250 i i.2)) (fun i => hQR i) (fun i => w646797 i)
      rcases hA with hrk | ⟨i, k', hik, w342257, hx2⟩
      · apply w940527 hKC pos.sub w159584 hJC w630299
        have e : (w178212 (fun i : S => Q i) (fun i : S => R i)) = fun i : S => ξ i := by
          funext i
          rw [hξ]
          rfl
        rw [e] at hrk
        simpa using hrk
      · exfalso
        obtain ⟨H, w152520, hH⟩ := w000611 w342257
        obtain ⟨G, w736210, hG⟩ := w000611 hx2
        have hR := w775088 C D ![t i, t k'] ![P i, P k'] ![Q i, Q k'] ![R i, R k'] H G
          (fun j => by
            fin_cases j
            · exact ⟨w378312 i (w273250 i i.2), hQR i, (w646797 i).1, (w646797 i).2.1, (w646797 i).2.2⟩
            · exact ⟨w378312 k' (w273250 k' k'.2), hQR k', (w646797 k').1, (w646797 k').2.1, (w646797 k').2.2⟩)
          w152520 w736210 (by simpa using hH) (by
            have e : w178212 ![Q i, Q k'] ![R i, R k'] = ![w178212 Q R i, w178212 Q R k'] := by
              funext j
              fin_cases j <;> rfl
            rw [e]
            exact hG)
        obtain ⟨N, -, hN⟩ := hR
        have e0 : w178212 ![Q i, Q k'] ![R i, R k'] 0 = ξ i := by rw [hξ]; rfl
        have e1 : w178212 ![Q i, Q k'] ![R i, R k'] 1 = ξ k' := by rw [hξ]; rfl
        rw [e0, e1] at hN
        exact w916552 i i.2 k' k'.2 (fun h => hik (Subtype.ext h)) N hN

theorem w516948 (hW : w466424 → w938007 → w021820) : w466424 → w275580 → w938007 → w364640 → w166946 :=
  fun d r l p => w904326 (w728312 r l p) (hW d l) r

end

end w510821.C
