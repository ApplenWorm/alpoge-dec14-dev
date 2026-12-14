import Mathlib

set_option autoImplicit false
noncomputable section
open Filter Topology
open scoped ContDiff
namespace w675311.w776185.v297605

theorem v284890 {X V : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
    (D : (X →L[ℝ] V) →ₗ[ℂ] V) (e : (X →L[ℝ] ℂ) → V →L[ℂ] V) (Γ : (X →L[ℝ] X) → V →L[ℂ] V) (w819849 : V)
    (cyc : ∀ W : Submodule ℂ V, w819849 ∈ W → (∀ ξ, ∀ u ∈ W, e ξ u ∈ W) → W = ⊤) (h1 : ∀ A, Γ A w819849 = w819849) (h2 : ∀ A ξ, Γ A * e ξ = e (ξ ∘L A) * Γ A)
    (w942729 : ContDiff ℝ ∞ Γ) (law : ∀ (f : X → V) y, ContDiffAt ℝ ∞ f y → ∀ φ : X → ℂ, ContDiffAt ℝ ∞ φ y →
      D (fderiv ℝ (fun z => φ z • f z) y) = φ y • D (fderiv ℝ f y) + e (fderiv ℝ φ y) (f y) ∧
        D (fderiv ℝ (fun z => e (fderiv ℝ φ z) (f z)) y) = -e (fderiv ℝ φ y) (D (fderiv ℝ f y)))
    {f : X → V} {τ : X → X} {y : X} (hτ : ContDiffAt ℝ ∞ τ y) (hf : ContDiffAt ℝ ∞ f (τ y)) :
    ContDiffAt ℝ ∞ (fun z => Γ (fderiv ℝ τ z) (f (τ z))) y ∧
      D (fderiv ℝ (fun z => Γ (fderiv ℝ τ z) (f (τ z))) y) = Γ (fderiv ℝ τ y) (D (fderiv ℝ f (τ y))) := by
  have n0 : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  have g2 : ∀ A ξ u, Γ A (e ξ u) = e (ξ ∘L A) (Γ A u) := fun A ξ u => DFunLike.congr_fun (h2 A ξ) u
  have s1 : ContDiffAt ℝ ∞ (fun z => Γ (fderiv ℝ τ z)) y := w942729.contDiffAt.comp y (hτ.fderiv_right (le_of_eq rfl))
  have s2 : ∀ g : X → V, ContDiffAt ℝ ∞ g y → ContDiffAt ℝ ∞ (fun z => Γ (fderiv ℝ τ z) (g z)) y := fun g hg =>
    ((isBoundedBilinearMap_apply (𝕜 := ℂ) (E := V) (F := V)).contDiff.restrict_scalars ℝ).contDiffAt.comp y (s1.prodMk hg)
  have w624511 : ∀ u, ContDiffAt ℝ ∞ (fun z => Γ (fderiv ℝ τ z) u) y := fun u => s2 _ contDiffAt_const
  have c0 : ∀ u, D (fderiv ℝ (fun z => Γ (fderiv ℝ τ z) u) y) = 0 := fun u => by
    let W : Submodule ℂ V := ⟨⟨⟨{u | D (fderiv ℝ (fun z => Γ (fderiv ℝ τ z) u) y) = 0}, fun {a b} p q => by
      simp only [Set.mem_ofPred_eq, map_add] at p q ⊢
      rw [fderiv_fun_add ((w624511 a).differentiableAt n0) ((w624511 b).differentiableAt n0), map_add, p, q, add_zero]⟩, by simp⟩, fun c a p => by
      simp only [Set.mem_ofPred_eq, map_smul] at p ⊢
      rw [fderiv_fun_const_smul ((w624511 a).differentiableAt n0), map_smul, p, smul_zero]⟩
    refine (cyc W ?_ fun ξ u hu => ?_).ge (Submodule.mem_top (x := u))
    · change D (fderiv ℝ (fun z => Γ (fderiv ℝ τ z) w819849) y) = 0
      simp [h1]
    · change D (fderiv ℝ (fun z => Γ (fderiv ℝ τ z) (e ξ u)) y) = 0
      have k := (law _ y (w624511 u) (ξ ∘ τ) (ξ.contDiff.contDiffAt.comp y hτ)).2
      rw [show D (fderiv ℝ (fun z => Γ (fderiv ℝ τ z) u) y) = 0 from hu, map_zero, neg_zero] at k
      rw [← k]
      refine congrArg D (EventuallyEq.fderiv_eq ?_)
      filter_upwards [(hτ.of_le (m := 1) (by simp)).eventually (by simp)] with z hz
      rw [g2, (ξ.hasFDerivAt.comp z (hz.differentiableAt one_ne_zero).hasFDerivAt).fderiv]
  refine ⟨s2 _ (hf.comp y hτ), ?_⟩
  let b := Module.finBasis ℂ V
  obtain ⟨φ, p1, p2⟩ : ∃ φ : _ → X → ℂ, (∀ k, ContDiffAt ℝ ∞ (φ k) (τ y)) ∧ f = fun z => ∑ k, φ k z • b k :=
    ⟨fun k z => b.coord k (f z), fun k => (((b.coord k).toContinuousLinearMap.restrictScalars ℝ).contDiff.contDiffAt.comp _ hf :), funext fun z => (b.sum_repr _).symm⟩
  subst p2
  simp only [map_sum, map_smul]
  rw [fderiv_fun_sum (A := fun k z => φ k (τ z) • Γ (fderiv ℝ τ z) (b k)) fun k _ => (((p1 k).comp y hτ).smul (w624511 _)).differentiableAt n0,
    fderiv_fun_sum (A := fun k z => φ k z • b k) fun k _ => ((p1 k).smul contDiffAt_const).differentiableAt n0, map_sum, map_sum, map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [(law _ y (w624511 (b k)) (fun z => φ k (τ z)) ((p1 k).comp y hτ)).1, (law (fun _ => b k) _ contDiffAt_const _ (p1 k)).1, c0, fderiv_fun_const, Pi.zero_apply, map_zero, smul_zero,
    zero_add, zero_add, g2, fderiv_comp' y ((p1 k).differentiableAt n0) (hτ.differentiableAt n0)]

end w675311.w776185.v297605
