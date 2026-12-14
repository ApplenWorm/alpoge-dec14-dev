import P.M35447
import P.M15039
import P.M17168

namespace w439130.w902588.w647378

open w439130.w902588 w671421 IntermediateField

theorem w624220 : w501271 := by
  intro L Ω F _ _ _ _ hC hg σ hσ
  choose τ hτ using hσ
  obtain ⟨x, hx, -⟩ := hC.w059386
  have hnc : ∀ c : Ω, x ≠ algebraMap Ω F c := fun c h => hx (h ▸ isAlgebraic_algebraMap c)
  obtain ⟨D, hD⟩ := L.w348956 Ω F x hnc
  let X : Frame Ω F := ⟨x, D, hD⟩
  have : FiniteDimensional Ω (X.R 3 0) := L.w581873 Ω F _
  let b := Module.finBasis Ω (X.R 3 0)
  have hrep : ∀ v ∈ X.R 3 0, ∃ c : Fin (Module.finrank Ω (X.R 3 0)) → Ω,
      v = ∑ k, algebraMap Ω F (c k) * (b k : F) := by
    intro v w573381
    refine ⟨b.repr ⟨v, w573381⟩, ?_⟩
    have := congrArg Subtype.val (b.sum_repr ⟨v, w573381⟩)
    simp only [AddSubmonoidClass.coe_finsetSum, SetLike.val_smul, Algebra.smul_def] at this
    exact this.symm
  have hτi : ∀ n c, (τ n).symm (algebraMap Ω F c) = algebraMap Ω F ((σ n).symm c) := fun n c => by
    apply (τ n).injective
    simp [hτ]
  have w881442 := fun n => w536295 L X (σ n).toRingEquiv (τ n) (hτ n)
  have w066701 := fun n => w536295 L X (σ n).toRingEquiv.symm (τ n).symm (hτi n)
  have w502249 : ∀ (ρ : F ≃+* F) (d q q' : F), d ≠ 0 → q' ≠ 0 →
      ρ (q / q') = (ρ q * d ^ 3) / (ρ q' * d ^ 3) := fun ρ d q q' hd hq' => by
    rw [map_div₀, mul_div_mul_right _ _ (pow_ne_zero 3 hd)]
  have hT := L.w592436 Ω F X 3 (Or.inr ⟨rfl, hg⟩)
  let ρ : w116702 Ω →+* w116702 F := w369126 fun _ => algebraMap Ω F
  let : Algebra (w116702 Ω) (AlgebraicClosure (w116702 F)) :=
    ((algebraMap (w116702 F) (AlgebraicClosure (w116702 F))).comp ρ).toAlgebra
  let lift : AlgebraicClosure (w116702 Ω) →ₐ[w116702 Ω] AlgebraicClosure (w116702 F) := IsAlgClosed.lift
  let : Algebra (AlgebraicClosure (w116702 Ω)) (AlgebraicClosure (w116702 F)) := lift.toRingHom.toAlgebra
  have : IsScalarTower (w116702 Ω) (AlgebraicClosure (w116702 Ω)) (AlgebraicClosure (w116702 F)) :=
    IsScalarTower.of_algebraMap_eq fun a => (lift.commutes a).symm
  let κ : w116702 Ω →+* AlgebraicClosure (w116702 Ω) := algebraMap _ _
  let G : w116702 F →+* AlgebraicClosure (w116702 F) := algebraMap _ _
  have hG : ∀ w, G (w369126 (fun _ => algebraMap Ω F) w) =
      algebraMap (AlgebraicClosure (w116702 Ω)) (AlgebraicClosure (w116702 F)) (κ w) :=
    fun w => (lift.commutes w).symm
  let w148712 : F →+* AlgebraicClosure (w116702 F) := G.comp (v930599 F)
  let w956601 : F →+* AlgebraicClosure (w116702 F) := G.comp ((w369126 fun n => (τ n).toRingHom).comp (v930599 F))
  have w706711 : ∀ f, w148712 f = G ((fun _ => f : ℕ → F) : w116702 F) := fun f => rfl
  have w052356 : ∀ f, w956601 f = G ((fun n => τ n f : ℕ → F) : w116702 F) := fun f => rfl
  set S := adjoin (AlgebraicClosure (w116702 Ω)) (Set.range w148712) with hS
  set S' := adjoin (AlgebraicClosure (w116702 Ω)) (Set.range w956601) with hS'
  have w058072 : ∀ f, w956601 f ∈ S := by
    refine w256947 _ hT w956601 S (fun c => ?_) ?_
    · rw [w052356]
      have e1 : (fun n => τ n (algebraMap Ω F c) : ℕ → F) =
          fun n => algebraMap Ω F (σ n c) := funext fun n => hτ n c
      rw [e1, ← w344204, hG]
      exact S.algebraMap_mem _
    · rintro t ⟨q, hq, q', hq', w944487, rfl⟩
      have e1 : (fun n => τ n (q / q') : ℕ → F) = fun n =>
          (τ n q * X.D (τ n X.x) ^ 3) / (τ n q' * X.D (τ n X.x) ^ 3) :=
        funext fun n => w502249 (τ n) _ q q' (w881442 n).1 w944487
      rw [w052356, e1, w262212, map_div₀]
      have hb : ∀ k, G ((fun _ => RingHom.id F (b k : F)) : ℕ → F) ∈ S :=
        fun k => subset_adjoin _ _ ⟨(b k : F), rfl⟩
      exact S.div_mem
        (w761242 (fun k => (b k : F)) (fun _ => RingHom.id F) (fun _ => RingHom.id Ω)
          (fun _ _ => rfl) G κ hG S hb _ fun n => hrep _ ((w881442 n).2 q hq))
        (w761242 (fun k => (b k : F)) (fun _ => RingHom.id F) (fun _ => RingHom.id Ω)
          (fun _ _ => rfl) G κ hG S hb _ fun n => hrep _ ((w881442 n).2 q' hq'))
  have w403626 : ∀ f, w148712 f ∈ S' := by
    refine w256947 _ hT w148712 S' (fun c => ?_) ?_
    · have h1 := hG ((fun _ => c : ℕ → Ω) : w116702 Ω)
      rw [w344204] at h1
      rw [w706711, h1]
      exact S'.algebraMap_mem _
    · rintro t ⟨q, hq, q', hq', w944487, rfl⟩
      have e1 : (fun _ => q / q' : ℕ → F) = fun n =>
          τ n ((τ n).symm q * X.D ((τ n).symm X.x) ^ 3) /
            τ n ((τ n).symm q' * X.D ((τ n).symm X.x) ^ 3) := by
        funext n
        rw [← map_div₀, ← w502249 (τ n).symm _ q q' (w066701 n).1 w944487, RingEquiv.apply_symm_apply]
      rw [w706711, e1, w262212, map_div₀]
      have hb : ∀ k, G ((fun n => (τ n).toRingHom (b k : F)) : ℕ → F) ∈ S' :=
        fun k => subset_adjoin _ _ ⟨(b k : F), rfl⟩
      exact S'.div_mem
        (w761242 (fun k => (b k : F)) (fun n => (τ n).toRingHom)
          (fun n => (σ n).toRingEquiv.toRingHom) (fun n c => hτ n c) G κ hG S' hb _
          fun n => hrep _ ((w066701 n).2 q hq))
        (w761242 (fun k => (b k : F)) (fun n => (τ n).toRingHom)
          (fun n => (σ n).toRingEquiv.toRingHom) (fun n c => hτ n c) G κ hG S' hb _
          fun n => hrep _ ((w066701 n).2 q' hq'))
  have w962639 : S' = S := le_antisymm
    (adjoin_le_iff.mpr (by rintro _ ⟨f, rfl⟩; exact w058072 f))
    (adjoin_le_iff.mpr (by rintro _ ⟨f, rfl⟩; exact w403626 f))
  let j : F →+* S := w148712.codRestrict S fun f => subset_adjoin _ _ ⟨f, rfl⟩
  let j' : F →+* S := w956601.codRestrict S w058072
  let w591455 : Algebra ℂ (AlgebraicClosure (w116702 Ω)) :=
    (κ.comp ((v930599 Ω).comp (algebraMap ℂ Ω))).toAlgebra
  let i : Ω →ₐ[ℂ] AlgebraicClosure (w116702 Ω) :=
    { toRingHom := κ.comp (v930599 Ω), commutes' := fun c => rfl }
  let e : Ω →ₐ[ℂ] AlgebraicClosure (w116702 Ω) :=
    { toRingHom := κ.comp ((w369126 fun n => (σ n).toRingEquiv.toRingHom).comp (v930599 Ω))
      commutes' := fun c => by
        show κ ((fun n => σ n (algebraMap ℂ Ω c) : ℕ → Ω) : w116702 Ω) =
          κ ((fun _ => algebraMap ℂ Ω c : ℕ → Ω) : w116702 Ω)
        simp only [AlgEquiv.commutes] }
  have w592256 : ∀ t : ℕ → F, (∀ n, Transcendental Ω (t n)) →
      Transcendental (AlgebraicClosure (w116702 Ω)) (G (t : w116702 F)) := fun t ht =>
    (Algebra.IsAlgebraic.transcendental_iff (w116702 Ω) (AlgebraicClosure (w116702 Ω))).mp
      (w357541 G rfl t ht)
  refine ⟨AlgebraicClosure (w116702 Ω), S, inferInstance, inferInstance, w591455, inferInstance,
    inferInstance, i, e, j, j', ⟨fun a => Subtype.ext (hG (v930599 Ω a)), w067298 S j rfl,
      ⟨x, (transcendental_algebraMap_iff (algebraMap S _).injective).mp (w592256 _ fun _ => hx)⟩⟩,
    ⟨fun a => Subtype.ext ?_, w067298 S j' w962639,
      ⟨x, (transcendental_algebraMap_iff (algebraMap S _).injective).mp
        (w592256 _ fun n => w653551 (σ n).toRingEquiv (τ n) (hτ n) hx)⟩⟩, ?_⟩
  · show w956601 (algebraMap Ω F a) = _
    rw [w052356, show (fun n => τ n (algebraMap Ω F a) : ℕ → F) = fun n => algebraMap Ω F (σ n a)
      from funext fun n => hτ n a]
    exact hG ((fun n => σ n a : ℕ → Ω) : w116702 Ω)
  · intro μ μ' h
    exact w393495 (a := fun n => σ n μ) (b := fun _ => μ') (κ.injective h)

end w439130.w902588.w647378
