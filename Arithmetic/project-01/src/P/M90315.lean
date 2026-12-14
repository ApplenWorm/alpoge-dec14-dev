import P.M32477
import P.M16555
import P.M51114
import P.M75913
set_option autoImplicit false

namespace w675311.D
open MvPolynomial w675311.B

theorem w792351.v236714 {A Q Z : Type} [CommRing A] [CommRing Q] [CommRing Z] (α : A →+* Q) (β : A →+* Z) (hk : ∀ g, α g = 0 → β g = 0) :
    ∃ (B : Subring Q) (s : B →+* Z), ∀ g, ∃ h : α g ∈ B, s ⟨_, h⟩ = β g :=
  ⟨α.range, α.rangeRestrict.liftOfSurjective α.rangeRestrict_surjective ⟨β, fun g m => hk g (congrArg Subtype.val m)⟩, fun g => ⟨⟨g, rfl⟩,
    α.rangeRestrict.liftOfRightInverse_comp_apply _ (Function.rightInverse_surjInv α.rangeRestrict_surjective) _ g⟩⟩

theorem w792351.v807956 {E ι : Type} [Field E] [CharZero E] {y : ι → E} (top : IntermediateField.adjoin ℚ (Set.range y) = ⊤) {T : Set E}
    (w298886 : T.Finite) : ∃ u : MvPolynomial ι ℚ, aeval y u ≠ 0 ∧ ∀ (K : Type) [Field K] [CharZero K] (y' : ι → K), w565168 y y' → aeval y' u ≠ 0 →
      ∃ (A : Subring E) (φ : A →+* K), T ⊆ A ∧ ∀ P : MvPolynomial ι ℚ, ∃ h : aeval y P ∈ A, φ ⟨_, h⟩ = aeval y' P := by
  have := w298886.fintype
  obtain ⟨u, a, u0, ha⟩ := w027281.den top (Subtype.val : T → E)
  refine ⟨u, u0, fun K _ _ y' s n => ?_⟩
  obtain ⟨Y, w279962, rfl⟩ : ∃ Y : Option ι → E, aeval y u * Y none = 1 ∧ Y ∘ some = y :=
    ⟨fun o => o.elim (aeval y u)⁻¹ y, mul_inv_cancel₀ u0, rfl⟩
  obtain ⟨Y', w590009, rfl⟩ : ∃ Y : Option ι → K, aeval y' u * Y none = 1 ∧ Y ∘ some = y' :=
    ⟨fun o => o.elim (aeval y' u)⁻¹ y', mul_inv_cancel₀ n, rfl⟩
  obtain ⟨A, φ, h⟩ := w792351.v236714 (aeval Y : _ →ₐ[ℚ] E).toRingHom (aeval Y' : _ →ₐ[ℚ] K).toRingHom (w027281.v807956 u s w279962 w590009)
  refine ⟨A, φ, fun z m => ?_, fun P => ?_⟩
  · have : aeval Y (rename some (a ⟨z, m⟩) * X none) ∈ A := (h _).1
    rwa [map_mul, aeval_rename, aeval_X, ← ha, mul_assoc, w279962, mul_one] at this
  · rw [← aeval_rename, ← aeval_rename]
    exact h _

theorem w792351.w124419 {E ι κ : Type} [Field E] [CharZero E] [Finite κ] {y : ι → E} (top : IntermediateField.adjoin ℚ (Set.range y) = ⊤)
    (z : κ → AlgebraicClosure E) : ∃ u : MvPolynomial ι ℚ, aeval y u ≠ 0 ∧ ∀ (K L : Type) [Field K] [CharZero K] [Field L] [IsAlgClosed L]
      (f : K →+* L) (y' : ι → K), w565168 y y' → aeval y' u ≠ 0 → ∃ (A : Subring (AlgebraicClosure E)) (ψ : A →+* L), (∀ i, z i ∈ A) ∧
        ∀ P : MvPolynomial ι ℚ, ∃ h : algebraMap E (AlgebraicClosure E) (aeval y P) ∈ A, ψ ⟨_, h⟩ = f (aeval y' P) := by
  obtain ⟨T, w298886, hT⟩ := w176604.spec z
  obtain ⟨u, u0, h⟩ := w792351.v807956 top w298886
  refine ⟨u, u0, fun K L _ _ _ _ f y' s n => ?_⟩
  obtain ⟨A, φ, a, b⟩ := h K y' s n
  obtain ⟨w, hw⟩ := hT A A.subtype A.subtype_injective (fun t m => ⟨⟨t, a m⟩, rfl⟩) L (f.comp φ)
  obtain ⟨B, ψ, c⟩ := w792351.v236714 (eval₂Hom ((algebraMap E (AlgebraicClosure E)).comp A.subtype) z) (eval₂Hom (f.comp φ) w) hw
  refine ⟨B, ψ, fun i => ?_, fun P => ?_⟩
  · have := (c (X i)).1
    rwa [eval₂Hom_X'] at this
  · obtain ⟨m, e⟩ := b P
    have := c (C ⟨_, m⟩)
    rw [eval₂Hom_C, eval₂Hom_C] at this
    exact this.imp fun _ t => t.trans (congrArg f e)

theorem w792351.v387518 {K L ι : Type} [Field K] [CharZero K] [Field L] [CharZero L] (f : K →+* L) (v : ι → K) :
    (aeval fun a => f (v a) : MvPolynomial ι ℚ →ₐ[ℚ] L).toRingHom = f.comp (aeval v : MvPolynomial ι ℚ →ₐ[ℚ] K).toRingHom :=
  ringHom_ext' (Subsingleton.elim _ _) fun a => by simp

theorem w240707 : w211197 → w627523 := by
  intro o N n d E J ι _ _ _ _ y G top hom p τ u₀ w R' _ _ x hw w507285 tr w309973
  obtain ⟨t, χ, t1, t2, w823203⟩ := o.w251863 n p _ R' _ tr w309973
  obtain ⟨T, w298886, hT⟩ := o.w002901 N n d _ R' J _ x t _ (fun j => ((hom j).map _).map _) w507285 t1 w823203
  obtain ⟨β, hβ⟩ := ne_zero_iff.1 t2
  have := w298886.to_subtype
  obtain ⟨v, w573381⟩ := (IsUnit.mk0 _ hβ).exists_right_inv
  obtain ⟨u, u0, h⟩ := w792351.w124419 (κ := Fin p ⊕ Option T) top (Sum.elim (fun a => algebraMap E _ (τ a)) fun a => a.elim v Subtype.val)
  refine ⟨u, χ, u0, fun F _ _ y' hy' n0 ⟨_, R, _, _, x₁, g1, w586492, g2, _⟩ => ?_⟩
  rw [map_mul] at n0
  obtain ⟨A, ψ, w377402, hP⟩ := h F (AlgebraicClosure F) (algebraMap F _) y' hy' (left_ne_zero_of_mul n0)
  obtain ⟨μ, ν, e1, e2, w694113, w033666⟩ := w038967.w844287 (algebraMap E (AlgebraicClosure E)) (algebraMap F (AlgebraicClosure F)) ψ hw
    (right_ne_zero_of_mul n0) (fun a => w377402 (.inl a)) hP
  obtain ⟨⟨R₂, _, _, j, w526082⟩, up⟩ := (o.w689634 N d F R J _ x₁ (fun j => (hom j).map _) g1).2.2.2 _ (algebraMap F (AlgebraicClosure F))
  have w731638 := (up R₂ j g2 w526082).1
  have w574061 : w910061 ψ (w910061 μ G) = w910061 (algebraMap F (AlgebraicClosure F)) (v892529 G y') := _root_.funext fun i =>
    (map_map μ ψ _).trans ((congrArg (map · (G i)) e2).trans (map_map _ _ _).symm)
  have w727708 : map A.subtype (map ν χ) = _ := (map_map ν A.subtype χ).trans (congrArg (map · χ) w694113)
  obtain ⟨t', w747348, w583709⟩ := hT A (w910061 μ G) (map ν χ) _ R₂ ψ _ (fun z m => w377402 (.inr (some ⟨z, m⟩))) (_root_.funext fun i =>
    (map_map μ A.subtype _).trans ((congrArg (map · (G i)) e1).trans (map_map _ _ _).symm)) w727708 (w574061.symm ▸ w731638)
  have w462446 : map ψ (map ν χ) ≠ 0 := ne_zero_iff.2 ⟨β, by
    rw [← w727708, coeff_map] at w573381
    rw [coeff_map]
    exact left_ne_zero_of_mul_eq_one ((map_mul ψ _ ⟨v, w377402 (.inr none)⟩).symm.trans ((congrArg ψ (Subtype.ext w573381)).trans (map_one ψ)))⟩
  rw [map_map, w033666.trans (w792351.v387518 _ _), ← map_map] at w583709 w462446
  have w511031 : w785506.w199692 (v609327 (gen (w910061 (algebraMap F (AlgebraicClosure F)) (v892529 G y')))) (j ∘ x₁) := ⟨w731638.1.2, w731638.2⟩
  rw [((o.gen N F _ (v892529 G y')).2.2.2 _ _).1, (o.field N F _ _).2.1] at w511031
  exact ⟨fun z => w462446 ((congrArg _ z).trans (map_zero _)), R₂, inferInstance, inferInstance, _, t', w511031, w526082.2.2.trans w586492, w747348, w583709⟩

end w675311.D
