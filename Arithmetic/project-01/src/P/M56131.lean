import Mathlib

set_option autoImplicit false
noncomputable section
open Polynomial
namespace w341306.w406518
theorem w642268 {k B G : Type} [Field k] [Algebra k ℂ] [CommRing B] [Algebra k B] [Group G] [Finite G] (ρ : G →* B ≃ₐ[k] B) (x : B) (h : ∀ b, (∀ g, ρ g b = b) → b ∈ Algebra.adjoin k {x}) (b : B) :
    ∃ P : ℂ[X][X], P.Monic ∧ ∀ φ : B →ₐ[k] ℂ, P.eval₂ (evalRingHom (φ x)) (φ b) = 0 := by
  have := Fintype.ofFinite G
  have v : ∀ a, (∏ g, (X - C (ρ g b))).map (ρ a : B →+* B) = ∏ g, (X - C (ρ g b)) := fun a => by
    rw [Polynomial.map_prod]
    exact Fintype.prod_equiv (Equiv.mulLeft a) _ _ fun g => by simp
  obtain ⟨Q, e, -, m⟩ := lifts_and_natDegree_eq_and_monic (f := (aeval x : k[X] →ₐ[k] B).toRingHom) ((lifts_iff_coeff_lifts _).2 fun n =>
    Algebra.adjoin_mem_exists_aeval k x (h _ fun a => (coeff_map (ρ a : B →+* B) n).symm.trans (congrArg (·.coeff n) (v a)))) (monic_prod_of_monic _ _ fun g _ => monic_X_sub_C _)
  refine ⟨Q.map (mapRingHom (algebraMap k ℂ)), m.map _, fun φ => ?_⟩
  have c : (evalRingHom (φ x)).comp (mapRingHom (algebraMap k ℂ)) = (φ : B →+* ℂ).comp (aeval x : k[X] →ₐ[k] B).toRingHom := by ext <;> simp
  rw [eval₂_map, c, ← eval₂_map, e, eval₂_finsetProd]
  exact Finset.prod_eq_zero (Finset.mem_univ 1) (by simp)
theorem v569708 {ι : Type} {U : ι → Set ℂ} {V : Set ℂ} (o : ∀ a, IsOpen (U a)) (F : ι → ℂ → ℂ) (d : ∀ a, DifferentiableOn ℂ (F a) (U a)) (e : ∀ a b, ∀ t ∈ U a ∩ U b, F b t = F a t) (l : ∀ a, U a ⊆ V)
    (α : ℂ → ι) (h : ∀ t ∈ V, t ∈ U (α t)) : DifferentiableOn ℂ (fun t => F (α t) t) V := fun t m =>
  (((d (α t)).differentiableAt ((o _).mem_nhds (h t m))).congr_of_eventuallyEq (Filter.mem_of_superset ((o _).mem_nhds (h t m)) fun u q => e _ _ u ⟨q, h u (l _ q)⟩)).differentiableWithinAt
end w341306.w406518
