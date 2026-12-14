import Mathlib
set_option autoImplicit false

noncomputable section
namespace w675311.B.w276141
open Set IntermediateField

theorem v418731 (F : Type) {R ι : Type} [Field F] [CharZero F] [Field R] [Algebra F R] [Finite ι] {w : ι → R} (h : ∀ i, IsAlgebraic F (w i)) :
    ∃ θ : R, F⟮θ⟯ = adjoin F (range w) := by
  have := finiteDimensional_adjoin (K := F) (S := range w) (forall_mem_range.2 fun i => (h i).isIntegral)
  obtain ⟨θ, e⟩ := Field.exists_primitive_element F (adjoin F (range w))
  exact ⟨θ, (lift_adjoin_simple F _ θ).symm.trans ((congrArg lift e).trans (lift_top F _))⟩

theorem w807671 {R ι : Type} [Field R] [CharZero R] [Finite ι] (S : Set R) {w : ι → R} (h : ∀ i, IsAlgebraic (Subring.closure S) (w i)) :
    ∃ θ : R, IsAlgebraic (Subring.closure S) θ ∧ ∀ E : Subfield R, S ⊆ E → θ ∈ E → ∀ i, w i ∈ E := by
  obtain ⟨θ, e⟩ := v418731 (Subfield.closure S) fun i => (h i).ringHom_of_comp_eq (S := Subfield.closure S)
    (Subring.inclusion (Subfield.subring_closure_le S)) (RingHom.id R) (Subring.inclusion_injective _) rfl
  refine ⟨θ, ?_, fun E a b i => (Subfield.closure_le (t := E)).2 (union_subset (range_subset_iff.2 fun c => Subfield.closure_le.2 a c.2)
    (singleton_subset_iff.2 b)) (e.ge (subset_adjoin _ _ ⟨i, rfl⟩))⟩
  have m := e.le (mem_adjoin_simple_self _ θ)
  clear e
  induction m using adjoin_induction with
  | mem y m => exact m.elim fun i u => u ▸ h i
  | algebraMap c =>
    obtain ⟨u, a, v, b, e⟩ := Subfield.mem_closure_iff.1 c.2
    rw [show algebraMap _ R c = u * v⁻¹ from e.symm.trans (div_eq_mul_inv u v)]
    exact (isAlgebraic_algebraMap (⟨u, a⟩ : Subring.closure S)).mul (isAlgebraic_algebraMap (⟨v, b⟩ : Subring.closure S)).inv
  | add _ _ _ _ u v => exact u.add v
  | mul _ _ _ _ u v => exact u.mul v
  | inv _ _ u => exact u.inv

theorem v044035 {n m : ℕ} {A Ω R ι : Type} [CommRing A] [Field Ω] [CharZero Ω] [Field R] [Algebra Ω R] (φ : A →+* Ω) {τ : ι → Ω}
    (hτ : ∀ i, ∃ a, φ a = τ i) {w : Fin m → R} {η : Fin n → R} (top : adjoin Ω (range w) = ⊤)
    (h : ∀ i, IsAlgebraic (Subring.closure (range (algebraMap Ω R ∘ τ) ∪ range η)) (w i)) :
    ∃ (t : Fin (n + 1) → R) (χ : MvPolynomial (Fin (n + 1)) A), adjoin Ω (range t) = ⊤ ∧ MvPolynomial.map φ χ ≠ 0 ∧
      MvPolynomial.aeval t (MvPolynomial.map φ χ) = 0 := by
  have := charZero_of_injective_algebraMap (algebraMap Ω R).injective
  obtain ⟨θ, ⟨P, P0, e⟩, hθ⟩ := w807671 _ h
  let v : Fin (n + 1) → Polynomial R := Fin.cons .X fun i => .C (η i)
  let Λ := (MvPolynomial.aeval v : _ →ₐ[Ω] Polynomial R).toRingHom.comp (MvPolynomial.map φ)
  have a : Subring.closure (range (algebraMap Ω R ∘ τ) ∪ range η) ≤ Λ.range.comap Polynomial.C := Subring.closure_le.2 (by
    rintro _ (⟨i, rfl⟩ | ⟨i, rfl⟩)
    · obtain ⟨c, u⟩ := hτ i
      exact ⟨.C c, by simp [Λ, u]⟩
    · exact ⟨.X i.succ, by simp [Λ, v]⟩)
  obtain ⟨χ, hχ⟩ : P.map (algebraMap _ R) ∈ Λ.range := by
    rw [(P.map _).as_sum_range_C_mul_X_pow]
    exact sum_mem fun i _ => mul_mem (by rw [Polynomial.coeff_map]; exact a (P.coeff i).2) (Λ.range.pow_mem ⟨.X 0, by simp [Λ, v]⟩ i)
  refine ⟨fun i => (Polynomial.aeval θ : Polynomial R →ₐ[R] R).restrictScalars Ω (v i), χ,
    top_unique (top.ge.trans (adjoin_le_iff.2 (range_subset_iff.2 (hθ (adjoin Ω _).toSubfield ?_ (subset_adjoin _ _ ⟨0, by simp [v]⟩))))),
    fun z => P0 (Polynomial.map_injective (algebraMap _ R) Subtype.val_injective ?_), ?_⟩
  · rintro _ (⟨i, rfl⟩ | ⟨i, rfl⟩)
    exacts [IntermediateField.algebraMap_mem _ _, subset_adjoin _ _ ⟨i.succ, by simp [v]⟩]
  · rw [← hχ, Polynomial.map_zero]
    exact (congrArg (MvPolynomial.aeval v) z).trans (map_zero _)
  · rw [← MvPolynomial.comp_aeval_apply]
    exact (congrArg (Polynomial.aeval θ) hχ).trans ((Polynomial.aeval_map_algebraMap R θ P).trans e)
end w675311.B.w276141
