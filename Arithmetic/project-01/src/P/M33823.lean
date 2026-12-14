import P.M80089
import P.M28528

namespace w277889

open w595962

private theorem w624957.v021012 {n : ℕ} {z : ℂ} (h : w624957 n z) : IsAlgebraic ℚ z := by
  obtain ⟨l, -, hl, rfl⟩ := h
  refine (IsIntegral.multiset_sum fun ζ hζ => ?_).isAlgebraic
  obtain ⟨k, hk, e⟩ := isOfFinOrder_iff_pow_eq_one.1 (hl ζ hζ)
  exact IsIntegral.of_pow hk (e ▸ isIntegral_one)

theorem System.w091992 {σ ι S κ : Type} [Fintype σ] [Fintype ι] [Fintype S] [Fintype κ] {B : ℕ}
    (X : System σ ι S B) {y : κ → ι} {f : ι} {l : κ} (hκ : Fintype.card κ ≤ B) (hy : X.w332782 y)
    (hl : X.w685947 y (y l)) (w713276 : ∃ p ∈ X.v439092, p (y l) ≠ 0) {C : ℝ}
    (bound : ∀ s, ∀ ξ ∈ X.reduced, ‖X.value s ξ f‖ ≤ C * ‖X.value s ξ ∘ y‖) :
    w135217 X.v439092 (fun p => p ∘ y) fun p => p f := by
  obtain ⟨p₀, hp₀, h₀⟩ := w713276
  obtain ⟨G, h₁, h₂, h₃⟩ := w382734 (τ := Option σ) (E := ℂ × (σ → ℂ))
    (T := X.w703836 y f) (by simp [add_comm]) (r := w742928 B) (C := C) (by
      rintro _ ⟨_, ⟨s, ξ, hξ, c, hc, rfl⟩, rfl⟩ d hd
      exact ⟨_, ⟨s, ξ, hξ, d * c, mul_ne_zero hd hc, rfl⟩, by funext o; simp [mul_assoc]⟩)
    (System.w655408 X.v950055 hy hl) (o := some l) ⟨_, ⟨p₀, hp₀, rfl⟩, h₀⟩
    (System.w995712 X.v950055 (some l) hl) (by
      rintro _ ⟨_, ⟨s, ξ, hξ, c, -, rfl⟩, rfl⟩
      obtain ⟨s', w005195, w474137, d, -, e⟩ := X.reduce s ξ hξ
      rw [e, smul_smul]
      change ‖(c * d) • X.value s' w005195 f‖ ≤ C * ‖(c * d) • (X.value s' w005195 ∘ y)‖
      rw [norm_smul, norm_smul, mul_left_comm]
      exact mul_le_mul_of_nonneg_left (bound s' w005195 w474137) (norm_nonneg _))
    (System.w879734 X.v950055) fun L => by
      obtain ⟨P, h₁, h₂, h₃⟩ := w307082 σ ι S B X (L ∘ₗ LinearMap.funLeft ℂ ℂ fun o : Option κ => o.elim f y)
      exact ⟨P, h₁, h₂, by rintro _ ⟨p, hp, rfl⟩; exact h₃ p hp⟩
  obtain ⟨Q, k₁, k₂, k₃, k₄⟩ := X.w140375 ⟨p₀, hp₀⟩ (fun o : Option κ => o.elim f y)
    (by simpa using hκ) (P := G) h₁ (fun p hp => h₃ _ ⟨p, hp, rfl⟩) (e := Finsupp.single none (w742928 B)) h₂
  refine w135217.w545209 k₁ k₂ (fun d => (k₃ d).v021012) fun p hp => ?_
  refine Eq.trans (congrArg (fun x => MvPolynomial.eval x Q) (funext fun o => ?_)) (k₄ p hp)
  cases o <;> rfl

end w277889
