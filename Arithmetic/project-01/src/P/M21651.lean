import P.M19365
set_option autoImplicit false

namespace w249175.Poly
open Module w439130.w611278

def v783589 (T : ∀ {K : w186652} [NumberField K] {A : w864268 K} {m : ℕ}, v106995 A m → ℕ → Prop) : Prop :=
  ∀ (K : w186652) [NumberField K] (A : w864268 K) (m : ℕ) (c : v106995 A m), T c ((2 * finrank ℚ K) ^ ack 32 A.dim)

def w662277 : Prop := v783589 fun {_ _ A _} c B => A.dim ≠ 0 → ∀ P, v129616 {P} → w098372 A (B * c.v599583 P)

def w389455 : Prop := v783589 fun {_ _ A _} c B => A.dim ≠ 0 → ∀ t, v129616 {P | c.v599583 P ≤ t} → w098372 A (B * t)

def w551207 : Prop := v783589 fun {_ _ A _} c B => (∀ P, ¬ IsOfFinAddOrder P → 1 ≤ B * c.v599583 P) ∧
  ∀ (r T : ℕ) (Γ : AddSubgroup (v542217 A)), Module.rank ℤ Γ ≤ r →
    {P ∈ Γ | c.v599583 P ≤ T}.encard ≤ (B * ((B * T).sqrt + 1) ^ r : ℕ)

def v442581 : Prop := v783589 fun {_ _ A _} c B => ∀ (r : ℕ) (P : Fin r → v542217 A), LinearIndependent ℤ P →
  1 ≤ (B * r) ^ r * c.v675756 P ∧ (A.dim ≠ 0 → v129616 (Set.range P) → w098372 A ((B * r) ^ r * c.v675756 P))

end w249175.Poly
