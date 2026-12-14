module
public import P.M70835
public import P.M08212
public import P.M68380

@[expose] public section

noncomputable section
namespace w439130.w056610.w659653

open w351061 MvPolynomial w439130.V w439130.V.w618655

private theorem v610341 {σ A F : Type} [CommRing A] [CommRing F] [Algebra ℚ A] [Algebra ℚ F]
    (φ : A →ₐ[ℚ] F) (y : σ → A) (p : MvPolynomial σ ℤ) :
    aeval (fun i => φ (y i)) p = φ (aeval y p) :=
  (comp_aeval_apply y φ.toRingHom.toIntAlgHom p).symm

private theorem w219833 {σ K : Type} [CommRing K] [Algebra ℚ K] {S : Subalgebra ℚ K} (y : σ → S)
    (p : MvPolynomial σ ℤ) : ((aeval y p : S) : K) = aeval (fun i => (y i : K)) p :=
  (v610341 S.val y p).symm

private theorem w302207 {A F : Type} [CommRing A] [Field F] [Algebra ℚ A] [Algebra ℚ F]
    (φ : A →ₐ[ℚ] F) {a b : A} (hab : a * b = 1) : φ a ≠ 0 := by
  intro h
  have := congrArg φ hab
  rw [map_mul, h, zero_mul, map_one] at this
  exact zero_ne_one this

theorem w068481 (P : Pair) {N : ℕ} {f : Fin N → P.K} (U : P.w743066 f) {F : Type}
    [CommRing F] [Algebra ℚ F] (φ : U.A →ₐ[ℚ] F) :
    w440010 P.x fun i => φ ⟨P.x i, U.w548865 i⟩ := by
  intro p hp
  rw [v610341 φ (fun i => (⟨P.x i, U.w548865 i⟩ : U.A)) p]
  have h0 : aeval (fun i => (⟨P.x i, U.w548865 i⟩ : U.A)) p = 0 := by
    apply Subtype.val_injective
    rw [w219833]
    exact hp
  rw [h0, map_zero]

private theorem w765690 {σ K : Type} [Field K] [CharZero K] {y : σ → K}
    (hy : AlgebraicIndependent ℚ y) {H : MvPolynomial σ ℤ} (hH : H ≠ 0) : aeval y H ≠ 0 := by
  rw [← aeval_map_algebraMap ℚ]
  intro h
  refine hH (map_injective (algebraMap ℤ ℚ) (RingHom.injective_int _) ?_)
  exact hy (by rw [h, map_zero, map_zero])

theorem w359627 (P : Pair) {N : ℕ} (f : Fin N → P.K) {n : ℕ}
    (T : Fin n → Fin (P.M + 1))
    (hT : AlgebraicIndependent ℚ (P.x ∘ T)) (e : ℕ) {q : P.K} (hq : q ≠ 0) :
    ∃ (U : P.w743066 f) (w908310 : q ∈ U.A), ∀ (F : Type) [Field F] [Algebra ℚ F] (φ : U.A →ₐ[ℚ] F),
      φ ⟨q, w908310⟩ ≠ 0 ∧ ¬ w536890 e fun i => φ ⟨P.x (T i), U.w548865 (T i)⟩ := by
  classical
  set S := {H : MvPolynomial (Fin n) ℤ | v992012 e H}
  have hS : S.Finite := w603358 (Fin n) e
  set v : MvPolynomial (Fin n) ℤ → P.K := fun H => aeval (P.x ∘ T) H
  set G : Set P.K := {q, q⁻¹} ∪ Set.range f ∪ v '' S ∪ (fun H => (v H)⁻¹) '' S
  have hG : G.Finite :=
    (((Set.toFinite _).union (Set.finite_range f)).union (hS.image v)).union (hS.image _)
  obtain ⟨g, -, hle⟩ := w439130.V.v992012.w301048 P (Algebra.adjoin ℚ G) ⟨hG.toFinset, by simp⟩
  have mem : ∀ a ∈ G, a ∈ P.v108557 g := fun a ha => hle (Algebra.subset_adjoin ha)
  refine ⟨Pair.w743066.w707432 P g fun i => mem _ (by simp [G]), mem q (by simp [G]),
    fun F _ _ φ => ⟨?_, ?_⟩⟩
  · exact w302207 φ (b := ⟨q⁻¹, mem _ (by simp [G])⟩) (Subtype.ext (mul_inv_cancel₀ hq))
  · rintro ⟨H, w152520, w528251, hH⟩
    have w013285 : v H ∈ P.v108557 g := mem _ (Or.inl (Or.inr ⟨H, w528251, rfl⟩))
    have w394942 : (v H)⁻¹ ∈ P.v108557 g := mem _ (Or.inr ⟨H, w528251, rfl⟩)
    have hy : aeval (fun i => (⟨P.x (T i), P.w235517 g (T i)⟩ : P.v108557 g)) H = ⟨v H, w013285⟩ := by
      apply Subtype.val_injective
      rw [w219833]
      rfl
    refine w302207 φ (a := ⟨v H, w013285⟩) (b := ⟨(v H)⁻¹, w394942⟩)
      (Subtype.ext (mul_inv_cancel₀ (w765690 hT w152520))) ?_
    exact (congrArg φ hy.symm).trans ((v610341 φ _ H).symm.trans hH)

end w439130.w056610.w659653
