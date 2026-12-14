import P.M21499

namespace w277889

structure w650972 (σ α β γ S : Type) [Fintype σ] [Fintype α] [Fintype β] (k m : ℕ) where
  domain : Set (σ → ℂ)
  reduced : Set (σ → ℂ)
  base : S → (σ → ℂ) → α → ℂ
  fibre : S → (σ → ℂ) → β → ℂ
  form : S → (σ → ℂ) → ℂ
  denominator : σ →₀ ℕ
  w013419 : γ → α
  isOpen : IsOpen domain
  isPreconnected : IsPreconnected domain
  w633720 : reduced ⊆ domain
  w270036 : ∀ ξ ∈ domain, ∀ t : ℂ, 0 ≤ t.im → (fun j => ξ j + t) ∈ domain
  w102492 : ∀ s a, ∃ B, w787938 domain B fun ξ => base s ξ a
  w158924 : ∀ s b, ∃ B, w787938 domain B fun ξ => w759223 denominator ξ * fibre s ξ b
  w400264 : ∀ s, ∃ B, w787938 domain B fun ξ => w759223 denominator ξ ^ m * form s ξ
  conjugate : ∀ s s', ∀ ξ ∈ domain, ∃ w005195 ∈ domain, ∃ c d : ℂ, c ≠ 0 ∧ d ≠ 0 ∧ base s ξ = c • base s' w005195 ∧
    fibre s ξ = d • fibre s' w005195 ∧ form s ξ = c ^ k * d ^ m * form s' w005195
  reduce : ∀ s, ∀ ξ ∈ domain, ∃ s', ∃ w005195 ∈ reduced, ∃ c d : ℂ, c ≠ 0 ∧ d ≠ 0 ∧ base s ξ = c • base s' w005195 ∧
    fibre s ξ = d • fibre s' w005195 ∧ form s ξ = c ^ k * d ^ m * form s' w005195
  upper : ∃ (R : ℕ) (C : ℝ) (U : Set (σ → ℂ)), reduced ⊆ U ∧ U ⊆ domain ∧
    (∀ ξ ∈ reduced, ∀ B : ℕ, R ≤ B → ∀ t : ℂ, t.im = -1 / B → (fun j => ξ j + t) ∈ U) ∧
    ∀ s, ∀ ξ ∈ U, (∀ a, ‖base s ξ a‖ ≤ C) ∧ (∀ b, ‖fibre s ξ b‖ ≤ C) ∧ ‖form s ξ‖ ≤ C
  lower : ∀ s, ∀ ξ ∈ reduced, (∃ a, 1 / 2 ≤ ‖base s ξ a‖) ∧ ∃ b, 1 / 2 ≤ ‖fibre s ξ b‖
  compact : ∀ δ > (0 : ℝ), ∃ K, IsCompact K ∧ K ⊆ domain ∧
    ∀ s, ∀ ξ ∈ reduced, (∀ c, δ ≤ ‖base s ξ (w013419 c)‖) → ξ ∈ K
  w586958 : ∃ s, ∃ ξ ∈ domain, ∀ c, base s ξ (w013419 c) ≠ 0
  w232633 : ∀ s, ∀ ξ ∈ reduced, ∀ (c d : ℂ) (v : σ → ℂ),
    (∀ a, HasDerivAt (fun t : ℂ => base s (ξ + t • v) a) (c * base s ξ a) 0) →
    (∀ b, HasDerivAt (fun t : ℂ => fibre s (ξ + t • v) b) (d * fibre s ξ b) 0) → v = 0

noncomputable def w650972.w993968 {σ α β γ S : Type} [Fintype σ] [Fintype α] [Fintype β] {k m : ℕ}
    (X : w650972 σ α β γ S k m) (K L e : ℕ) (s : S) (ξ : σ → ℂ) (o : Option ((Fin K → α) × (Fin L → β))) : ℂ :=
  w759223 X.denominator ξ ^ L *
    o.elim (X.form s ξ ^ e) fun u => (∏ i, X.base s ξ (u.1 i)) * ∏ i, X.fibre s ξ (u.2 i)

end w277889
