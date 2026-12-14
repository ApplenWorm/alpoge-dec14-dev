module
public import P.M50438

@[expose] public section

namespace w387988

open IsDedekindDomain NumberField WeierstrassCurve Module

open Classical in
private noncomputable def w445631 {F : Type} [Field F] {W : WeierstrassCurve F} :
    w316265 W → Finset (AlgebraicClosure F)
  | .zero => ∅
  | .some x y _ => {x, y}

open Classical in
private lemma w249525 {F : Type} [Field F] {W : WeierstrassCurve F}
    (L : IntermediateField F (AlgebraicClosure F)) (T : w316265 W)
    (hT : ∀ x ∈ w445631 T, x ∈ L) : T ∈ (Affine.Point.map (W' := W) L.val).range := by
  rcases T with _ | ⟨x, y, h⟩
  · exact ⟨0, rfl⟩
  have hx : x ∈ L := hT x (by simp [w445631])
  have hy : y ∈ L := hT y (by simp [w445631])
  have hL : (W.baseChange L).toAffine.Nonsingular ⟨x, hx⟩ ⟨y, hy⟩ :=
    (Affine.baseChange_nonsingular W L.val.injective _ _).mp h
  exact ⟨.some _ _ hL, rfl⟩

open Classical in
theorem w607578 (F : Type) [Field F] [NumberField F] (W : WeierstrassCurve F)
    (p : ℕ) [Fact p.Prime] (e : (Fin 2 → ZMod p) →+ w316265 W) (he : Function.Injective e)
    (hs : ∀ σ, ∃ c : ZMod p, ∀ a, w465311 W σ (e a) = e (c • a)) (u : AlgebraicClosure F) :
    ∃ (L : Type) (_ : Field L) (_ : NumberField L) (_ : Algebra F L) (_ : IsGalois F L)
      (ι : L →ₐ[F] AlgebraicClosure F) (w977210 : L)
      (eL : (Fin 2 → ZMod p) →+ (W.baseChange L).toAffine.Point),
      ι w977210 = u ∧ (∀ a, Affine.Point.map (W' := W) ι (eL a) = e a) ∧ Function.Injective eL ∧
      ∀ σ : L ≃ₐ[F] L, ∃ c : ZMod p, c ≠ 0 ∧
        ∀ a, Affine.Point.map (W' := W) (σ : L →ₐ[F] L) (eL a) = eL (c • a) := by
  classical
  obtain ⟨w763331, hfin, w779677, hS⟩ := w723916 F
    (insert u (Finset.univ.biUnion fun a ↦ w445631 (e a)))
  have : NumberField w763331 := NumberField.of_module_finite F w763331
  let _ : DecidableEq w763331 := fun a b ↦ Classical.propDecidable (a = b)
  have hrange : ∀ a, e a ∈ (Affine.Point.map (W' := W) w763331.val).range := fun a ↦
    w249525 w763331 (e a) fun x hx ↦
      hS x (Finset.mem_insert_of_mem (Finset.mem_biUnion.2 ⟨a, Finset.mem_univ _, hx⟩))
  have hinj : Function.Injective (Affine.Point.map (W' := W) w763331.val) :=
    Affine.Point.map_injective _
  choose g hg using hrange
  let eL : (Fin 2 → ZMod p) →+ (W.baseChange w763331).toAffine.Point :=
    { toFun := g
      map_zero' := hinj (by rw [hg, map_zero, map_zero])
      map_add' := fun a b ↦ hinj (by rw [map_add, hg, hg, hg, map_add]) }
  have w842380 : ∀ a, Affine.Point.map (W' := W) w763331.val (eL a) = e a := hg
  have w289537 : Function.Injective eL := fun a b hab ↦ he (by rw [← w842380, ← w842380, hab])
  refine ⟨w763331, inferInstance, inferInstance, inferInstance, w779677, w763331.val,
    ⟨u, hS u (Finset.mem_insert_self _ _)⟩, eL, rfl, w842380, w289537, fun σ ↦ ?_⟩
  let τ := σ.liftNormal (AlgebraicClosure F)
  have hτ : (τ : AlgebraicClosure F →ₐ[F] AlgebraicClosure F).comp w763331.val =
      w763331.val.comp (σ : w763331 →ₐ[F] w763331) := by
    ext x
    exact σ.liftNormal_commutes (AlgebraicClosure F) x
  obtain ⟨c, hc⟩ := hs τ
  have key : ∀ a, Affine.Point.map (W' := W) (σ : w763331 →ₐ[F] w763331) (eL a) = eL (c • a) := fun a ↦
    hinj (by
      rw [Affine.Point.map_map, ← hτ, ← Affine.Point.map_map, w842380, w842380]
      exact hc a)
  refine ⟨c, fun hc0 ↦ ?_, key⟩
  obtain ⟨a, ha⟩ := exists_ne (0 : Fin 2 → ZMod p)
  have w460497 : Function.Injective (Affine.Point.map (W' := W) (σ : w763331 →ₐ[F] w763331)) :=
    Affine.Point.map_injective _
  exact ha (w289537 (w460497 (by rw [key, hc0, zero_smul, map_zero, map_zero])))

end w387988
