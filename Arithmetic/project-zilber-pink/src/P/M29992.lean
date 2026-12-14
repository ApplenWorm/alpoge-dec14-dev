module
public import P.M16865
public import P.M58801

@[expose] public section

noncomputable section
namespace w357961.w560388.w846893
open MvPolynomial

theorem w626513 : ∃ s₀ : ℕ, ∀ l : ℕ, ∃ m κ : ℕ, ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K]
    [Infinite K] [CharP K p] (r : ℕ), r < p → κ < p → ∃ (h : MvPolynomial (Fin 2) K) (δ : ℕ),
      h ≠ 0 ∧ h.IsHomogeneous δ ∧ δ ≤ κ ∧
      w199037 p _ K h ∈ w693388 p K m r l (8 * (m + 1) ^ 2 : ℕ) s₀ δ := by
  obtain ⟨s, hs⟩ := w019377
  refine ⟨s + 1, fun l => ?_⟩
  obtain ⟨m, hm⟩ := hs l
  have w578199 : ∀ i : Fin 2, 1 ≤ w158898 2 (m + 1) i := fun _ => Nat.succ_pos m
  obtain ⟨κ, hκ⟩ := w245915 (2 * m) (2 * (8 * (m + 1) ^ 2 * (l + s)))
  refine ⟨m, κ, fun p _ K _ _ _ r hr w493947 => ?_⟩
  obtain ⟨P, hP0, hP⟩ := hm p K r (8 * (m + 1) ^ 2) hr (by nlinarith)
  obtain ⟨Q, γ, w307765, hQ, w900559⟩ := w165295 hP hP0
  have hγ : γ ≤ ((2 * (8 * (m + 1) ^ 2 * (l + s)) : ℕ) : ℝ) := by
    obtain ⟨a, ha⟩ := support_nonempty.2 w307765
    have hle := w606670.1 (w440543 hQ) a ha
    have heq := w423200.1 w900559 a ha
    push_cast at hle ⊢
    linarith
  obtain ⟨h, δ, w767044, hh, hδ, hI⟩ :=
    hκ p w493947 K (Fin 2) (w158898 2 (m + 1)) Q γ w578199 (by simp) w307765 w900559 hγ
  refine ⟨h, δ, w767044, hh, hδ, Submodule.span_mono ?_ (w202732 w900559 (w952297 w578199 hh) hI)⟩
  rintro _ ⟨I, hIc, A, hA, rfl⟩
  have hI' : 2 * (m + 1) * v957260 p 1 I ≤ ((8 * (m + 1) ^ 2 : ℕ) : ℝ) := by
    push_cast at hIc ⊢
    have hm0 : (0 : ℝ) ≤ 2 * (m + 1) := by positivity
    nlinarith [mul_le_mul_of_nonneg_left hIc hm0]
  have hD := w307208 hQ hI'
  exact ⟨_, by exact_mod_cast hD, A, hA, rfl⟩

end w357961.w560388.w846893
