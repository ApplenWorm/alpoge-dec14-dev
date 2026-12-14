import Mathlib
import P.M59757
set_option autoImplicit false
namespace w810138.w468798

open Module Topology

variable {g : ℕ}

private theorem w622025 (z : w541248 g) : (sym z).IsSymm := by
  ext i j
  simp only [Matrix.transpose_apply, sym, Matrix.of_apply]
  by_cases h1 : j ≤ i <;> by_cases h2 : i ≤ j
  · obtain rfl := le_antisymm h2 h1
    rfl
  · simp only [h1, h2, dite_true, dite_false]
  · simp only [h1, h2, dite_true, dite_false]
  · exact absurd (le_total i j) (by tauto)

private theorem w061398 (v z : w541248 g) (t : ℂ) : sym v + t • sym z = sym (v + t • z) := by
  ext i j
  simp only [sym, Matrix.of_apply, Matrix.add_apply, Matrix.smul_apply, Pi.add_apply, Pi.smul_apply]
  split_ifs <;> rfl

private theorem w403156 (z : w541248 g) (p : w612121 g) : sym z p.1.1 p.1.2 = z p := by
  simp [sym, p.2]

private theorem w872726 {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ]
    [DecidableEq κ] (φ : ι → Dual ℂ (κ → ℂ)) (h : ∀ z : κ → ℂ, (∀ i, φ i z = 0) → z = 0) :
    ∃ f : κ → ι, ∀ z : κ → ℂ, (∀ p, φ (f p) z = 0) → z = 0 := by
  let T : (κ → ℂ) →ₗ[ℂ] ι → ℂ := LinearMap.pi φ
  have hT : Function.Injective T := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    exact fun z hz => h z fun i => congrFun hz i
  have w477261 : Submodule.span ℂ (Set.range φ) = ⊤ := by
    refine Submodule.eq_top_iff'.mpr fun ψ => ?_
    obtain ⟨χ, rfl⟩ := LinearMap.dualMap_surjective_of_injective hT ψ
    have hχ : T.dualMap χ = ∑ i, χ (fun j => if i = j then 1 else 0) • φ i := by
      refine LinearMap.ext fun z => ?_
      simp [LinearMap.dualMap_apply, LinearMap.pi_apply_eq_sum_univ χ (T z), T, mul_comm]
    rw [hχ]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  obtain ⟨μ, a, -, hs, hli⟩ := exists_linearIndependent' ℂ φ
  let B : Basis μ ℂ (Dual ℂ (κ → ℂ)) := Basis.mk hli (by rw [hs, w477261])
  let e : μ ≃ κ := B.indexEquiv (Pi.basisFun ℂ κ).dualBasis
  refine ⟨fun p => a (e.symm p), fun z hz => ?_⟩
  have hB : ∀ k, Dual.eval ℂ (κ → ℂ) z (B k) = 0 := fun k => by
    simpa [B] using hz (e k)
  have h0 : Dual.eval ℂ (κ → ℂ) z = 0 := B.ext fun k => by simpa using hB k
  exact (forall_dual_apply_eq_zero_iff ℂ z).mp fun ψ => by
    simpa using LinearMap.congr_fun h0 ψ

theorem w080070 : w971625 := by
  intro _ w030388 g M 𝒯 hL c₀ v w573381 h0
  obtain ⟨-, -, c, c', η, -, -, -, -, -, hB⟩ := hL
  let N : w529675 g M → w541248 g → ℂ := fun c y => w814753 M (sym y) c
  have hA : ∀ c, AnalyticAt ℂ (N c) v := fun c => (w030388 g fun i => ((c i : ℕ) : ℚ) / M).1.1 v w573381
  have hR : ∀ c, DifferentiableAt ℂ (fun y => v455516 M c₀ (sym y) c) v := fun c => by
    simp only [v455516, div_eq_mul_inv]
    exact (hA c).differentiableAt.mul ((hA c₀).differentiableAt.inv h0)
  have w441061 : ∀ z : w541248 g, (∀ c, fderiv ℂ (fun y => v455516 M c₀ (sym y) c) v z = 0) → z = 0 := by
    intro z hz
    let ℓ : ℂ → w541248 g := fun t => v + t • z
    have hℓ : HasDerivAt ℓ z 0 := by
      simpa [ℓ] using ((hasDerivAt_id (0 : ℂ)).smul_const z).const_add v
    have w122429 : ℓ 0 = v := by simp [ℓ]
    have w595136 : HasDerivAt (fun t => N c₀ (ℓ t)) (fderiv ℂ (N c₀) v z) 0 :=
      (hA c₀).differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq 0 hℓ w122429.symm
    have hsym : sym z = 0 := by
      refine hB.w729444 (sym v) w573381 (sym z) (fderiv ℂ (N c₀) v z / N c₀ v) (w622025 z) fun c => ?_
      have w114305 : HasDerivAt (fun t => v455516 M c₀ (sym (ℓ t)) c) 0 0 := by
        have := (hR c).hasFDerivAt.comp_hasDerivAt_of_eq 0 hℓ w122429.symm
        rw [hz c] at this
        exact this
      have w000881 : (fun t => N c (ℓ t)) =ᶠ[𝓝 0] fun t => v455516 M c₀ (sym (ℓ t)) c * N c₀ (ℓ t) :=
        (w595136.continuousAt.eventually_ne (by simpa [w122429, N] using h0)).mono fun t ht =>
          (div_mul_cancel₀ _ ht).symm
      have w291209 := (w114305.mul w595136).congr_of_eventuallyEq w000881
      have w990265 : (fun t : ℂ => w814753 M (sym v + t • sym z) c) = fun t => N c (ℓ t) := by
        funext t
        simp only [N, ℓ, w061398]
      rw [w990265, w291209.deriv, w122429]
      simp only [N, v455516]
      field_simp
      ring
    funext p
    rw [← w403156 z p, hsym]
    rfl
  obtain ⟨f, hf⟩ := w872726
    (fun c => (fderiv ℂ (fun y => v455516 M c₀ (sym y) c) v : w541248 g →ₗ[ℂ] ℂ)) w441061
  refine ⟨f, ?_⟩
  rw [fderiv_pi fun p => hR (f p)]
  refine (injective_iff_map_eq_zero _).mpr fun z hz => hf z fun p => ?_
  simpa using congrFun hz p

end w810138.w468798
