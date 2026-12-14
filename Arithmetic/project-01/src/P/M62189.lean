import Mathlib
set_option autoImplicit false

noncomputable section

open MvPolynomial

namespace w341306.w959108

theorem v511997 {L : Type} [Field L] (O : ValuationSubring L) (x : L) :
    O.valuation x = 1 ↔ x ≠ 0 ∧ x ∈ O ∧ x⁻¹ ∈ O := by
  constructor
  · intro h
    refine ⟨fun h0 => ?_, (O.valuation_le_one_iff x).1 h.le, (O.valuation_le_one_iff _).1 ?_⟩
    · rw [h0, map_zero] at h
      exact zero_ne_one h
    · rw [map_inv₀, h, inv_one]
  · rintro ⟨h0, h1, h2⟩
    exact (O.valuation_eq_one_iff ⟨x, h1⟩).1 (IsUnit.of_mul_eq_one ⟨x⁻¹, h2⟩ (Subtype.ext (mul_inv_cancel₀ h0)))

theorem w798162 {k L : Type} [Field k] [CharZero k] [Field L] [Algebra k L] (O : ValuationSubring L)
    (hO : ∀ a : k, algebraMap k L a ∈ O) {d : ℕ} (hd : d ≠ 0) : O.valuation (d : L) = 1 := by
  rw [v511997, ← map_natCast (algebraMap k L), ← map_inv₀]
  exact ⟨(map_ne_zero _).2 (Nat.cast_ne_zero.2 hd), hO _, hO _⟩

theorem w297681 {E L : Type} [Field E] [Field L] (O : ValuationSubring L) (f : E →+* L) (x : E)
    (h : O.valuation (f x) = 1) : (O.comap f).valuation x = 1 := by
  rw [v511997] at h ⊢
  rw [ValuationSubring.mem_comap, ValuationSubring.mem_comap, map_inv₀]
  exact ⟨(map_ne_zero f).1 h.1, h.2⟩

theorem w813471 {E L : Type} [Field E] [Field L] (O : ValuationSubring L) (f : E →+* L) (x y : E) (m : ℕ)
    (h : (O.comap f).valuation x ≤ (O.comap f).valuation y ^ m) : O.valuation (f x) ≤ O.valuation (f y) ^ m := by
  rw [← map_pow, ValuationSubring.valuation_le_iff] at h ⊢
  obtain ⟨a, ha⟩ := h
  refine ⟨⟨f a, a.2⟩, ?_⟩
  rw [← ha, map_mul, map_pow]

theorem w257994 {k E ι : Type} [Field k] [Field E] [Algebra k E] {τ : ι → E} (w465623 : AlgebraicIndependent k τ)
    (h : ∀ y : E, IsAlgebraic (IntermediateField.adjoin k (Set.range τ)) y) : IsTranscendenceBasis k τ :=
  w465623.isTranscendenceBasis_iff_isAlgebraic.2 ⟨fun y => IntermediateField.isAlgebraic_adjoin_iff.1 (h y)⟩

theorem w461143 {k L : Type} [Field k] [Field L] [Algebra k L] (S : Set L) (D : Derivation k L L)
    (h : ∀ s ∈ S, D s = 0) (y : L) (hy : y ∈ IntermediateField.adjoin k S) : D y = 0 := by
  induction hy using IntermediateField.adjoin_induction with
  | mem x hx => exact h x hx
  | algebraMap x => exact D.map_algebraMap x
  | add x y _ _ hx hy => rw [map_add, hx, hy, add_zero]
  | inv x _ hx => rw [D.leibniz_inv, hx, smul_zero]
  | mul x y _ _ hx hy => rw [D.leibniz, hx, hy, smul_zero, smul_zero, add_zero]

theorem w693740 {n p : ℕ} {k L J : Type} [Field k] [Field L] [Algebra k L] [Finite J] (τ : Fin p → L)
    (F : MvPolynomial (Fin n) L) (h : J → GL (Fin n) L) : ∃ (E : IntermediateField k L) (τ₀ : Fin p → E)
      (F₀ : MvPolynomial (Fin n) E) (h₀ : J → GL (Fin n) E), (∀ a, algebraMap E L (τ₀ a) = τ a) ∧
      map (algebraMap E L) F₀ = F ∧ (∀ j, (h₀ j).val.map (algebraMap E L) = (h j).val) ∧
      (⊤ : IntermediateField k E).FG ∧ ∀ D : Derivation k L L, (∀ a, D (τ a) = 0) → (∀ α, D (F.coeff α) = 0) →
        (∀ j i i', D ((h j).val i i') = 0) → ∀ y : E, D (algebraMap E L y) = 0 := by
  classical
  let S : Set L := (Set.range τ ∪ (fun α => F.coeff α) '' F.support) ∪
    Set.range fun x : J × Fin n × Fin n => (h x.1).val x.2.1 x.2.2
  have hS : S.Finite := ((Set.finite_range _).union (F.support.finite_toSet.image _)).union (Set.finite_range _)
  have sub := IntermediateField.subset_adjoin k S
  have m1 : ∀ α, F.coeff α ∈ IntermediateField.adjoin k S := fun α => by
    by_cases hα : α ∈ F.support
    · exact sub (Or.inl (Or.inr ⟨α, hα, rfl⟩))
    · rw [notMem_support_iff.1 hα]
      exact zero_mem _
  let M : J → Matrix (Fin n) (Fin n) (IntermediateField.adjoin k S) := fun j =>
    Matrix.of fun i i' => ⟨(h j).val i i', sub (Or.inr ⟨(j, i, i'), rfl⟩)⟩
  have hM : ∀ j, (M j).map (algebraMap _ L) = (h j).val := fun j => by
    ext i i'
    rfl
  have w557112 : ∀ j, (M j).det ≠ 0 := fun j h0 => by
    have := RingHom.map_det (algebraMap _ L) (M j)
    rw [h0, map_zero, RingHom.mapMatrix_apply, hM] at this
    exact (Matrix.isUnits_det_units (h j)).ne_zero this.symm
  refine ⟨IntermediateField.adjoin k S, fun a => ⟨τ a, sub (Or.inl (Or.inl ⟨a, rfl⟩))⟩,
    ∑ α ∈ F.support, monomial α ⟨F.coeff α, m1 α⟩, fun j => Matrix.GeneralLinearGroup.mkOfDetNeZero (M j) (w557112 j),
    fun _ => rfl, ?_, hM, ?_, fun D h1 h2 h3 y => w461143 S D ?_ y y.2⟩
  · rw [map_sum]
    conv_rhs => rw [F.as_sum]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [map_monomial]
    rfl
  · exact IntermediateField.fg_top_iff.2
      (IntermediateField.essFiniteType_iff.2 (IntermediateField.fg_adjoin_of_finite hS))
  · rintro s ((⟨a, rfl⟩ | ⟨α, _, rfl⟩) | ⟨x, rfl⟩)
    · exact h1 a
    · exact h2 α
    · exact h3 _ _ _

end w341306.w959108
