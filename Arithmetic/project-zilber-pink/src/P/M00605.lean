import Mathlib
import P.M84076

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace w733392.w556726.w047935

open MvPowerSeries w733392.w556726 w733392.w556726.Z w733392.w556726.w649762 w733392.w556726.w123888

noncomputable section

theorem v708517 {l : ℂ} (Λ : v885827 l) (J : Finset (Fin 4)) (N w : ℕ) {m : ℕ} {ι κ : Type}
    [Fintype ι] [Fintype κ] (Φ : ι → w704041 →+* MvPowerSeries (Fin m) ℂ)
    (hΦ : ∀ x (c : ℂ) q, Φ x (c • q) = c • Φ x q)
    (w459568 : ∀ x, ∀ i ∈ J, Φ x (w491099 i ^ 2 - Polynomial.aeval (w139685 i) (Λ.w249014 i)) = 0)
    (μ : κ → Fin m →₀ ℕ) (hμ : Function.Injective μ) (w895879 : Fin m → ℕ)
    (w953384 : ∀ ν, Finsupp.weight w895879 (μ ν) < w)
    (w926297 : ∀ t : ι → MvPowerSeries (Fin m) ℂ, ∃ q ∈ w131897 J N, ∀ x, t x - Φ x q ∈ w459961 w895879 w) :
    Fintype.card ι * Fintype.card κ ≤ (N + 1) ^ J.card := by
  classical
  let Ψ : w704041 →ₗ[ℂ] (ι × κ → ℂ) :=
    { toFun := fun q p => coeff (μ p.2) (Φ p.1 q)
      map_add' := fun a b => by
        funext p
        simp [map_add]
      map_smul' := fun c q => by
        funext p
        simp [hΦ] }
  have hΨ : ∀ q, ∀ i ∈ J, Ψ (q * (w491099 i ^ 2 - Polynomial.aeval (w139685 i) (Λ.w249014 i))) = 0 := by
    intro q i hi
    funext p
    show coeff (μ p.2) (Φ p.1 _) = 0
    rw [map_mul, w459568 p.1 i hi, mul_zero, map_zero]
  have w186381 : ∀ q ∈ w131897 J N, Ψ q ∈ Submodule.span ℂ (Set.range fun n => Ψ (v040221 J N n)) := by
    intro q hq
    have hle : Submodule.map Ψ (w131897 J N) ≤ Submodule.span ℂ (Set.range fun n => Ψ (v040221 J N n)) := by
      rw [w131897, Submodule.map_span, Submodule.span_le]
      rintro _ ⟨_, ⟨a, b, h, rfl⟩, rfl⟩
      exact reduce Λ J N Ψ hΨ a b h
    exact hle (Submodule.mem_map_of_mem hq)
  have htop : Submodule.span ℂ (Set.range fun n => Ψ (v040221 J N n)) = ⊤ := by
    rw [eq_top_iff]
    rintro v -
    obtain ⟨q, hq, hqt⟩ := w926297 fun x => ∑ ν, v (x, ν) • monomial (μ ν) (1 : ℂ)
    have w573381 : Ψ q = v := by
      funext p
      obtain ⟨x, w095620⟩ := p
      have h1 := hqt x (μ w095620) (w953384 w095620)
      rw [map_sub, sub_eq_zero] at h1
      show coeff (μ w095620) (Φ x q) = v (x, w095620)
      rw [← h1, map_sum, Finset.sum_eq_single w095620]
      · rw [coeff_smul, coeff_monomial_same, mul_one]
      · intro ν _ hν
        rw [coeff_smul, coeff_monomial, if_neg (fun h => hν (hμ h).symm), mul_zero]
      · intro h
        exact absurd (Finset.mem_univ _) h
    rw [← w573381]
    exact w186381 q hq
  have := w495776 J N Ψ
  rw [htop, finrank_top, Module.finrank_fintype_fun_eq_card, Fintype.card_prod] at this
  exact this

variable {l : ℂ} (Λ : v885827 l) {m : ℕ}

def v392561 (u : Fin m → Fin 4 → ℂ) (p1 : Fin 4 → ℂ) (Γ : Finset (Fin 4 → ℂ)) (J : Finset (Fin 4))
    (N : ℕ) (w895879 : Fin m → ℕ) (W : ℕ) (t : (Fin 4 → ℂ) → MvPowerSeries (Fin m) ℂ) : Prop :=
  ∃ q ∈ w131897 J N, ∀ γ ∈ Γ, t γ - w389865 Λ u (p1 + γ) q ∈ w459961 w895879 W

section w767388

variable (u : Fin m → Fin 4 → ℂ) (p1 : Fin 4 → ℂ) (Γ : Finset (Fin 4 → ℂ)) (J : Finset (Fin 4))
  (N : ℕ) (w895879 : Fin m → ℕ) (W : ℕ)

theorem w052427 (t1 t2 : (Fin 4 → ℂ) → MvPowerSeries (Fin m) ℂ)
    (h1 : v392561 Λ u p1 Γ J N w895879 W t1) (h2 : v392561 Λ u p1 Γ J N w895879 W t2) :
    v392561 Λ u p1 Γ J N w895879 W (t1 + t2) := by
  obtain ⟨w087246, w094685, e1⟩ := h1
  obtain ⟨w105579, w423175, e2⟩ := h2
  refine ⟨w087246 + w105579, Submodule.add_mem _ w094685 w423175, fun γ hγ => ?_⟩
  rw [Pi.add_apply, map_add, show ∀ a b c d : MvPowerSeries (Fin m) ℂ,
    a + b - (c + d) = (a - c) + (b - d) from fun a b c d => by ring]
  exact Ideal.add_mem _ (e1 γ hγ) (e2 γ hγ)

theorem w081718 : v392561 Λ u p1 Γ J N w895879 W 0 :=
  ⟨0, Submodule.zero_mem _, fun γ _ => by rw [map_zero, sub_zero]; exact Submodule.zero_mem _⟩

theorem w771508 {α : Type} (s : Finset α) (t : α → (Fin 4 → ℂ) → MvPowerSeries (Fin m) ℂ)
    (h : ∀ a ∈ s, v392561 Λ u p1 Γ J N w895879 W (t a)) : v392561 Λ u p1 Γ J N w895879 W (∑ a ∈ s, t a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using w081718 Λ u p1 Γ J N w895879 W
  | insert x s hx ih =>
    rw [Finset.sum_insert hx]
    exact w052427 Λ u p1 Γ J N w895879 W _ _ (h x (Finset.mem_insert_self x s))
      (ih fun a ha => h a (Finset.mem_insert_of_mem ha))

theorem w015950 (t t' : (Fin 4 → ℂ) → MvPowerSeries (Fin m) ℂ)
    (h : v392561 Λ u p1 Γ J N w895879 W t') (he : ∀ γ ∈ Γ, t γ = t' γ) : v392561 Λ u p1 Γ J N w895879 W t := by
  obtain ⟨q, hq, e⟩ := h
  exact ⟨q, hq, fun γ hγ => by rw [he γ hγ]; exact e γ hγ⟩

end w767388

end

end w733392.w556726.w047935

