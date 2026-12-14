import P.M09847

noncomputable section

namespace w439130.w893729.v010040

open Module w902588 NumberField w848704 Polynomial Val IntermediateField
open scoped NNReal Classical

namespace w117590

variable {F K : Type} [Field F] [Algebra F w687479] [Field K] [Algebra w687479 K] {n : ℕ} (C : w209440 F K n)

theorem v259204 (γ : w687479 ≃ₐ[F] w687479) (x : K) (hx : C.ρ γ x = x) (p : w687479[X]) :
    C.ρ γ (aeval x p) = aeval x (p.map (γ : w687479 →+* w687479)) := by
  have h1 : ((C.ρ γ : K ≃+* K) : K →+* K).comp (algebraMap w687479 K) =
      (algebraMap w687479 K).comp (γ : w687479 →+* w687479) := RingHom.ext fun c => C.w144029 γ c
  calc C.ρ γ (aeval x p) = ((C.ρ γ : K ≃+* K) : K →+* K) (p.eval₂ (algebraMap w687479 K) x) := by
        rw [aeval_def]; rfl
    _ = p.eval₂ (((C.ρ γ : K ≃+* K) : K →+* K).comp (algebraMap w687479 K)) (C.ρ γ x) := Polynomial.hom_eval₂ _ _ _ _
    _ = aeval x (p.map (γ : w687479 →+* w687479)) := by rw [h1, hx, aeval_def, Polynomial.eval₂_map]

theorem v959090 (x : K) (τ : K ≃+* K) (h1 : τ x = x)
    (h2 : ∀ c, ∃ c', τ (algebraMap w687479 K c) = algebraMap w687479 K c') : ∀ a ∈ w687479⟮x⟯, τ a ∈ w687479⟮x⟯ := by
  intro a ha
  let S' : IntermediateField w687479 K := ((w687479⟮x⟯).toSubfield.comap (τ : K →+* K)).toIntermediateField
    (fun c => by
      obtain ⟨c', hc'⟩ := h2 c
      show τ (algebraMap w687479 K c) ∈ w687479⟮x⟯
      rw [hc']
      exact (w687479⟮x⟯).algebraMap_mem c')
  have hle : w687479⟮x⟯ ≤ S' := adjoin_simple_le_iff.2 (show τ x ∈ w687479⟮x⟯ by
    rw [h1]; exact mem_adjoin_simple_self w687479 x)
  exact hle ha

end w117590

theorem w607284 : w117590 := by
  intro V F K _ _ _ _ _ _ n C X s N b hP
  have hγ : ∀ γ : w687479 ≃ₐ[F] w687479, ∀ a : F, γ (up a) = up a := fun γ a => γ.commutes a
  refine ⟨fun γ _ => ?_, fun φ hφ ht γ => ?_⟩
  · have hx : C.ρ γ X.x = X.x := hP.rat γ (hγ γ)
    have hs := hP.points.w050415 γ
    choose τ hτ using hs
    have hinj : Function.Injective τ := fun i j h => hP.points.inj (γ.injective (by rw [hτ, hτ, h]))
    unfold v809484
    rw [map_prod]
    simp only [map_sub, C.w144029, hx]
    exact Fintype.prod_bijective τ (Finite.injective_iff_bijective.1 hinj) _ _ (fun i => by rw [hτ])
  · have hx : C.ρ γ X.x = X.x := hP.rat γ (hγ γ)
    have hxs : (C.ρ γ).symm X.x = X.x := (C.ρ γ).symm_apply_eq.2 hx.symm
    have hcs : ∀ c, (C.ρ γ).symm (algebraMap w687479 K c) = algebraMap w687479 K (γ.symm c) := fun c =>
      (C.ρ γ).symm_apply_eq.2 (by rw [C.w144029, γ.apply_symm_apply])
    have hA := w117590.v959090 X.x (C.ρ γ) hx (fun c => ⟨γ c, C.w144029 γ c⟩)
    have hA' := w117590.v959090 X.x (C.ρ γ).symm hxs (fun c => ⟨γ.symm c, hcs c⟩)
    let e₁ : w687479⟮X.x⟯ ≃+* w687479⟮X.x⟯ :=
      { toFun := fun a => ⟨C.ρ γ a, hA a.1 a.2⟩
        invFun := fun a => ⟨(C.ρ γ).symm a, hA' a.1 a.2⟩
        left_inv := fun a => Subtype.ext ((C.ρ γ).symm_apply_apply a.1)
        right_inv := fun a => Subtype.ext ((C.ρ γ).apply_symm_apply a.1)
        map_mul' := fun a b => Subtype.ext (map_mul (C.ρ γ) a.1 b.1)
        map_add' := fun a b => Subtype.ext (map_add (C.ρ γ) a.1 b.1) }
    have he : (algebraMap w687479⟮X.x⟯ K).comp (e₁ : w687479⟮X.x⟯ →+* w687479⟮X.x⟯) =
        ((C.ρ γ : K ≃+* K) : K →+* K).comp (algebraMap w687479⟮X.x⟯ K) := RingHom.ext fun a => rfl
    have w592256 := Algebra.trace_eq_of_equiv_equiv e₁ (C.ρ γ) he φ
    rw [hφ γ (hγ γ)] at w592256
    have h2 : e₁ (Algebra.trace w687479⟮X.x⟯ K φ) = Algebra.trace w687479⟮X.x⟯ K φ := by
      conv_lhs => rw [w592256]
      exact e₁.apply_symm_apply _
    have h3 : C.ρ γ ((Algebra.trace w687479⟮X.x⟯ K φ : w687479⟮X.x⟯) : K) = (Algebra.trace w687479⟮X.x⟯ K φ : K) :=
      congrArg Subtype.val h2
    have h4 : aeval X.x (v159054 X φ) = ((Algebra.trace w687479⟮X.x⟯ K φ : w687479⟮X.x⟯) : K) := by
      calc aeval X.x (v159054 X φ) = aeval (algebraMap w687479⟮X.x⟯ K (AdjoinSimple.gen w687479 X.x)) (v159054 X φ) := rfl
        _ = algebraMap w687479⟮X.x⟯ K (aeval (AdjoinSimple.gen w687479 X.x) (v159054 X φ)) :=
          Polynomial.aeval_algebraMap_apply K _ _
        _ = _ := by rw [ht]; rfl
    have h5 : aeval X.x ((v159054 X φ).map (γ : w687479 →+* w687479)) = aeval X.x (v159054 X φ) := by
      rw [← w117590.v259204 C γ X.x hx, h4, h3]
    have w208364 := (V.w308158 w687479 K X s b hP.branch).1
    exact transcendental_iff_injective.1 w208364 h5

end w439130.w893729.v010040
