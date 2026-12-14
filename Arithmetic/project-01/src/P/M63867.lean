module
public import P.M76138

@[expose] public section

noncomputable section

namespace w439130.w611278

open CategoryTheory AlgebraicGeometry Filter Topology Module

private theorem w212810 {g : ℕ} {ι : Type*}
    (f : ι → (Fin g → ℂ) → ℂ) (z₀ : Fin g → ℂ)
    (hstrict : ∀ s, HasStrictFDerivAt (f s) (fderiv ℂ (f s) z₀) z₀)
    (hsep : ∀ v : Fin g → ℂ, v ≠ 0 → ∃ s, fderiv ℂ (f s) z₀ v ≠ 0) :
    ∃ (s : Fin g → ι) (L : (Fin g → ℂ) ≃L[ℂ] (Fin g → ℂ)),
      HasStrictFDerivAt (fun z i => f (s i) z) (L : (Fin g → ℂ) →L[ℂ] (Fin g → ℂ)) z₀ := by
  let D : ι → Dual ℂ (Fin g → ℂ) := fun s => (fderiv ℂ (f s) z₀ : (Fin g → ℂ) →ₗ[ℂ] ℂ)
  have w477261 : Submodule.span ℂ (Set.range D) = ⊤ :=
    Submodule.span_eq_top_of_ne_zero fun z hz => by
      obtain ⟨s, hs⟩ := hsep z hz
      exact ⟨D s, ⟨s, rfl⟩, hs⟩
  obtain ⟨b, w418262, w847326, w148642⟩ := exists_linearIndependent ℂ (Set.range D)
  let B : Basis b ℂ (Dual ℂ (Fin g → ℂ)) :=
    Basis.mk w148642 (by rw [Subtype.range_coe_subtype, Set.ofPred_mem_eq, w847326, w477261])
  let e : Fin g ≃ b := ((Pi.basisFun ℂ (Fin g)).dualBasis).indexEquiv B
  have hex : ∀ i, ∃ s, D s = (e i : Dual ℂ (Fin g → ℂ)) := fun i => w418262 (e i).2
  choose s hs using hex
  let w368530 : (Fin g → ℂ) →ₗ[ℂ] (Fin g → ℂ) := LinearMap.pi fun i => D (s i)
  have hinj : Function.Injective w368530 := by
    rw [← LinearMap.ker_eq_bot, eq_bot_iff]
    intro z hz
    rw [LinearMap.mem_ker] at hz
    have hb : ∀ φ ∈ b, φ z = 0 := by
      intro φ hφ
      obtain ⟨i, hi⟩ := e.surjective ⟨φ, hφ⟩
      have := congrFun hz i
      simp only [w368530, LinearMap.pi_apply, Pi.zero_apply, hs] at this
      rw [hi] at this
      exact this
    have w264725 : ∀ φ : Dual ℂ (Fin g → ℂ), φ z = 0 := by
      intro φ
      have hle : Submodule.span ℂ b ≤ LinearMap.ker (Dual.eval ℂ (Fin g → ℂ) z) :=
        Submodule.span_le.2 fun φ hφ => by simpa using hb φ hφ
      rw [w847326, w477261] at hle
      simpa using hle (Submodule.mem_top (x := φ))
    exact (Submodule.mem_bot ℂ).2 ((forall_dual_apply_eq_zero_iff ℂ z).1 w264725)
  refine ⟨s, (LinearEquiv.ofInjectiveEndo w368530 hinj).toContinuousLinearEquiv, ?_⟩
  rw [hasStrictFDerivAt_pi']
  intro i
  convert hstrict (s i) using 1
  ext x
  simp [w368530, D]

theorem w492953 : w807443 := by
  intro hA hB F _ A σ U t u N M hM hu hN W hW w752705 z₀ hz
  let G : (Fin A.dim → ℂ) →L[ℂ] (Fin A.dim → ℂ) :=
    LinearMap.toContinuousLinearMap (Matrix.toLin' N ∘ₗ ((M : ℂ)⁻¹ • LinearMap.id))
  have hG : ∀ z, G z = N.mulVec ((M : ℂ)⁻¹ • z) := fun z => by
    simp [G, Matrix.toLin'_apply, Matrix.mulVec_smul]
  refine w212810 _ z₀ (fun s => ?_)
    (hB F A σ U t u N M hM hu hN W hW w752705 z₀ hz)
  obtain ⟨hO, hd⟩ := hu.w357069 W s
  have hcomp : (fun z => w864268.w331436 (Additive.toMul (A.w679184 u N M z)).left W s)
      = (fun w => w864268.w331436 (Additive.toMul (u w)).left W s) ∘ G := by
    funext z
    simp only [Function.comp_apply, hG, w864268.w679184]
  have hz₀ : z₀ ∈ G ⁻¹' {w | ⊤ ≤ (Additive.toMul (u w)).left ⁻¹ᵁ W} := by
    have := hz.self_of_nhds
    simpa only [Set.mem_preimage, Set.mem_ofPred_eq, hG, w864268.w679184] using this
  rw [hcomp]
  exact hA _ _ _ z₀ (hO.preimage G.continuous) hz₀
    (hd.comp G.differentiableOn fun z hz => hz)

end w439130.w611278
