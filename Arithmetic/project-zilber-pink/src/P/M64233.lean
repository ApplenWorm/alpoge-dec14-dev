import P.M39496

set_option autoImplicit false
noncomputable section
namespace w228282.w642562
open NumberField w810138.w557246

section
variable {κ : Type} [Fintype κ]
lemma w842983 (k : w870640) [NumberField k] {η : κ → ℂ} (h : ∀ i, IsAlgebraic ℚ (η i)) :
    NumberField (k ⊔ IntermediateField.adjoin ℚ (Set.range η) : w870640) := by
  have : Finite (Set.range η) := (Set.finite_range η).to_subtype
  have := IntermediateField.finiteDimensional_adjoin (K := ℚ) (S := Set.range η) (by rintro _ ⟨i, rfl⟩; exact (h i).isIntegral)
  exact NumberField.of_module_finite ℚ _
lemma w471619 (k : w870640) (η : κ → ℂ) (i : κ) : η i ∈ k ⊔ IntermediateField.adjoin ℚ (Set.range η) :=
  le_sup_right (a := k) (IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩)
lemma w374701 {σ : ℂ ≃+* ℂ} {k : w870640} {η : κ → ℂ} (h : ∀ a ∈ k, σ a = a) (h' : ∀ i, σ (η i) = η i) :
    ∀ a ∈ k ⊔ IntermediateField.adjoin ℚ (Set.range η), σ a = a := by
  let F : w870640 := ((σ : ℂ →+* ℂ).eqLocusField (RingHom.id ℂ)).toIntermediateField fun q => by
    change σ _ = _; simp
  exact fun a ha => (sup_le (c := F) h (IntermediateField.adjoin_le_iff.2 (by rintro _ ⟨i, rfl⟩; exact h' i))) ha
lemma w295469 (K k : w870640) [NumberField k] {ξ : κ → ℂ} (h : ∀ i, ξ i ∈ k) :
    (w773707 K ξ).Finite ∧ (w773707 K ξ).ncard ≤ Module.finrank ℚ k := by
  have s : w773707 K ξ ⊆ (fun (φ : k →+* ℂ) i => φ ⟨ξ i, h i⟩) '' Set.univ := by
    rintro _ ⟨σ, -, rfl⟩
    exact ⟨(σ : ℂ →+* ℂ).comp (algebraMap k ℂ), trivial, rfl⟩
  refine ⟨(Set.finite_univ.image _).subset s, (Set.ncard_le_ncard s).trans ((Set.ncard_image_le).trans ?_)⟩
  rw [Set.ncard_univ, Nat.card_eq_fintype_card, Embeddings.card]
lemma w518627 (A : v298013) (k : w870640) [NumberField k] {η : κ → ℂ} (h : ∀ i, IsAlgebraic ℚ (η i)) {c : ℕ}
    (hc : (w773707 k η).ncard ≤ c) :
    Module.finrank ℚ (k ⊔ IntermediateField.adjoin ℚ (Set.range η) : w870640) ≤ c * Module.finrank ℚ k := by
  have := w842983 k h
  have : Finite (Set.range η) := (Set.finite_range η).to_subtype
  let E := IntermediateField.adjoin k (Set.range η)
  have fd : FiniteDimensional k E := IntermediateField.finiteDimensional_adjoin (by
    rintro _ ⟨i, rfl⟩; exact ((h i).tower_top k).isIntegral)
  have e : k ⊔ IntermediateField.adjoin ℚ (Set.range η) = E.restrictScalars ℚ := by
    rw [IntermediateField.restrictScalars_adjoin, IntermediateField.adjoin_union, IntermediateField.adjoin_self]
  have e2 : Module.finrank ℚ (E.restrictScalars ℚ) = Module.finrank ℚ k * Module.finrank k E :=
    (Module.finrank_mul_finrank ℚ k E).symm
  have fin := (w295469 k _ (w471619 k η)).1
  rw [e, e2, mul_comm]
  refine Nat.mul_le_mul_right _ (le_trans ?_ hc)
  rw [← AlgHom.card k E ℂ, ← Nat.card_eq_fintype_card, ← Set.ncard_univ]
  refine Set.ncard_le_ncard_of_injOn (fun φ i => φ ⟨η i, IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩⟩) (fun φ _ => ?_)
    (fun φ _ ψ _ e => ?_) fin
  · obtain ⟨σ, hσ⟩ := v735154 k A E φ.toRingHom
    exact ⟨σ, fun a ha => (hσ (algebraMap k E ⟨a, ha⟩)).trans (φ.commutes ⟨a, ha⟩), funext fun i => (hσ _).symm⟩
  · exact IntermediateField.adjoin_algHom_ext k (by rintro _ ⟨i, rfl⟩; exact congrFun e i)
end

lemma w506348 {α : Type} (T : Finset α) (Q : ℕ → α → Prop) (C B : ℝ) (I : ℕ) (hB : 1 ≤ B) (hC : 0 ≤ C)
    (h : ∀ i (S : Finset α), S ⊆ T → (∀ t ∈ S, Q i t) → (S.card : ℝ) ≤ C * (B * 2 ^ i)) (hT : (T.card : ℝ) ≤ 4 ^ I) :
    ∃ j : α → ℕ, (∀ t, j t ≤ I ∧ (j t = 0 ∨ ¬ Q (j t) t)) ∧ ∑ t ∈ T, 1 / (B * 2 ^ j t) ^ 2 ≤ (1 + 4 * C) / B := by
  classical
  let j : α → ℕ := fun t => Nat.findGreatest (fun i => ¬ Q i t) I
  have le : ∀ t, j t ≤ I := fun t => Nat.findGreatest_le I
  refine ⟨j, fun t => ⟨le t, or_iff_not_imp_left.2 fun c => Nat.findGreatest_of_ne_zero (P := fun i => ¬ Q i t) rfl c⟩, ?_⟩
  have w858269 : 0 < B := by linarith
  rw [← Finset.sum_fiberwise_of_maps_to (t := Finset.range (I + 1)) (g := j)
    (fun t _ => Finset.mem_range.2 (Nat.lt_succ_of_le (le t))), Finset.sum_range_succ, add_div, add_comm]
  have e : ∀ i, ∑ t ∈ T with j t = i, 1 / (B * 2 ^ j t) ^ 2 = (T.filter fun t => j t = i).card * (1 / (B * 2 ^ i) ^ 2) :=
    fun i => by
      rw [Finset.sum_congr rfl fun t ht => by rw [(Finset.mem_filter.1 ht).2], Finset.sum_const, nsmul_eq_mul]
  refine add_le_add ?_ ?_
  · rw [e]
    have c : ((T.filter fun t => j t = I).card : ℝ) ≤ (2 ^ I) ^ 2 := by
      refine ((Nat.cast_le.2 (Finset.card_filter_le _ _)).trans hT).trans_eq ?_
      rw [← pow_mul, mul_comm, pow_mul]; norm_num
    refine (mul_le_mul_of_nonneg_right c (by positivity)).trans ?_
    rw [mul_one_div, mul_pow, div_le_div_iff₀ (by positivity) w858269]
    nlinarith [mul_le_mul_of_nonneg_left hB (show 0 ≤ B * (2 ^ I) ^ 2 by positivity)]
  · refine (Finset.sum_le_sum (g := fun i => 2 * C / B * (1 / 2) ^ i) fun i hi => ?_).trans ?_
    · rw [e]
      have c := h (i + 1) (T.filter fun t => j t = i) (Finset.filter_subset _ _) fun t ht => not_not.1
        (Nat.findGreatest_is_greatest (P := fun i => ¬ Q i t) (n := I)
          (Nat.lt_succ_of_le (Finset.mem_filter.1 ht).2.le) (Finset.mem_range.1 hi))
      refine (mul_le_mul_of_nonneg_right c (by positivity)).trans_eq ?_
      rw [one_div_pow]; field_simp; ring
    · rw [← Finset.mul_sum]
      exact (mul_le_mul_of_nonneg_left (sum_geometric_two_le I) (by positivity)).trans_eq (by ring)
end w228282.w642562
