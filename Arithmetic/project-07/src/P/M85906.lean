module
public import P.M17393
public import P.M03178

@[expose] public section

namespace w387988

open WeierstrassCurve WeierstrassCurve.Affine Polynomial

section Galois

variable {F : Type} [Field F] [NumberField F] (W : WeierstrassCurve F)
  (g : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F)

omit [NumberField F] in
private theorem w508264 (T : w316265 W) :
    w612997 (w465311 W g T) = g (w612997 T) := by
  rcases T with _ | ⟨x, y, h⟩
  · exact (map_zero g).symm
  · rfl

omit [NumberField F] in
private theorem w511126 (T : w316265 W) :
    w202729 (w465311 W g T) = g (w202729 T) := by
  rcases T with _ | ⟨x, y, h⟩
  · exact (map_zero g).symm
  · rfl

omit [NumberField F] in
open Classical in
private theorem w172735 : Function.Injective (w465311 W g) :=
  Point.map_injective (W' := W) (f := (g : AlgebraicClosure F →ₐ[F] AlgebraicClosure F))

end Galois

private theorem w233821 {K : Type} [Field K] {W : WeierstrassCurve K}
    {Q : W.toAffine.Point} (hQ : Q ≠ 0) : Q.xRep 0 = w612997 Q := by
  rcases Q with _ | ⟨x, y, h⟩
  · exact absurd rfl hQ
  · rw [Point.xRep_some]
    rfl

theorem w877716 (hU : w778656) (hF : w513139) :
    w081749 := by
  classical
  intro F _ _ W₁ W₂ hΔ₁ w214667 ⟨σ, L₁, L₂, α, hL₁, hL₂, hα, hmul⟩
  obtain ⟨φ, S, hS, w779677, hx⟩ :=
    w480134 hU hF W₁ W₂ hΔ₁ σ hL₁ hL₂ hα hmul
  have himage : ∀ g, S.image (w465311 W₁ g) = S := fun g ↦ by
    refine Finset.eq_of_subset_of_card_le (fun T hT ↦ ?_)
      (Finset.card_image_of_injective S (w172735 W₁ g)).ge
    obtain ⟨T', hT', rfl⟩ := Finset.mem_image.mp hT
    obtain ⟨w713276, hφ⟩ := (hS T').mp hT'
    refine (hS _).mpr ⟨fun h ↦ w713276 ?_, by rw [w779677, hφ, map_zero]⟩
    exact w172735 W₁ g (h.trans (map_zero _).symm)
  have w105040 : ∀ g : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F,
      (w787782 S).map (g : AlgebraicClosure F →+* AlgebraicClosure F) = w787782 S := fun g ↦ by
    rw [← w746981 _ (w465311 W₁ g) (w172735 W₁ g) (w508264 W₁ g),
      himage]
  have w762611 : ∀ g : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F,
      (w488802 S).map (g : AlgebraicClosure F →+* AlgebraicClosure F) = w488802 S := fun g ↦ by
    have hW : (W₁.baseChange (AlgebraicClosure F)).map
        (g : AlgebraicClosure F →+* AlgebraicClosure F) = W₁.baseChange (AlgebraicClosure F) :=
      WeierstrassCurve.map_baseChange W₁ (g : AlgebraicClosure F →ₐ[F] AlgebraicClosure F)
    rw [← w097048 _ hW (w465311 W₁ g) (w172735 W₁ g) (w508264 W₁ g)
      (w511126 W₁ g), himage]
  have hcg : ∀ g : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F,
      g (∑ T ∈ S, w612997 T) = ∑ T ∈ S, w612997 T := fun g ↦ by
    rw [map_sum]
    conv_rhs => rw [← himage g]
    rw [Finset.sum_image fun _ _ _ _ h ↦ w172735 W₁ g h]
    simp only [w508264]
  let Q : Polynomial (AlgebraicClosure F) :=
    C (algebraMap F _ (α⁻¹ ^ 2)) * ((X + C (algebraMap F _ (W₁.b₂ / 12)) - C (∑ T ∈ S, w612997 T)) *
      w787782 S + C (algebraMap F _ (1 / 2)) * w488802 S) -
      C (algebraMap F _ (W₂.b₂ / 12)) * w787782 S
  have w850544 : ∀ g : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F,
      Q.map (g : AlgebraicClosure F →+* AlgebraicClosure F) = Q := fun g ↦ by
    simp only [Q, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_add, map_X, map_C, w105040,
      w762611, RingHom.coe_coe, AlgEquiv.commutes, hcg]
  obtain ⟨g₀, hg₀⟩ := w521110 w105040
  obtain ⟨f₀, hf₀⟩ := w521110 w850544
  refine ⟨φ, f₀, g₀, ?_, w779677, fun P hP ↦ ?_⟩
  · refine Set.Finite.to_subtype ((S.finite_toSet.union (Set.finite_singleton 0)).subset
      fun T hT ↦ ?_)
    by_cases h0 : T = 0
    · exact Or.inr h0
    · exact Or.inl ((hS T).mpr ⟨h0, AddMonoidHom.mem_ker.mp hT⟩)
  obtain ⟨hu, w365541⟩ := hx P hP
  rcases P with _ | ⟨u, v, h⟩
  · exact (hP (map_zero φ)).elim
  have h0 : (0 : w316265 W₁) ∉ S := fun h ↦ ((hS 0).mp h).1 rfl
  have hneg : ∀ T ∈ S, -T ∈ S := fun T hT ↦ by
    obtain ⟨w713276, hφ⟩ := (hS T).mp hT
    exact (hS _).mpr ⟨neg_ne_zero.mpr w713276, by rw [map_neg, hφ, neg_zero]⟩
  have hsum := w401901 S h0 hneg h hu
  rw [w233821 hP, Point.xRep_some, Matrix.cons_val_zero, ← eval_map_algebraMap,
    ← eval_map_algebraMap, hg₀, hf₀]
  refine ⟨w918894 S hu, ?_⟩
  rw [w365541]
  have hpx : w612997 (Point.some u v h : w316265 W₁) = u := rfl
  simp only [Q, hpx, eval_sub, eval_mul, eval_add, eval_pow, eval_X, eval_C, Finset.sum_sub_distrib,
    map_pow, map_inv₀, map_div₀, map_ofNat, map_one]
  linear_combination ((algebraMap F (AlgebraicClosure F) α)⁻¹ ^ 2 / 2) * hsum

end w387988
