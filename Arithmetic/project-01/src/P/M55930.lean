import P.M38740
set_option autoImplicit false

namespace w858682

def v419420 : Prop := ∀ N δ, 2 ≤ δ → ∀ (K : Type) [Field K] [NumberField K] (f : w985791.w201436 K N δ),
  {x : Projectivization K (Fin (N + 1) → K) | f.v930451 x.rep}.encard ≤ (ack 7 (N + δ + Module.finrank ℚ K) : ℕ)
def v721114 : Prop := ∀ N δ, 2 ≤ δ → ∀ (K : Type) [Field K] [NumberField K] (f : w985791.w201436 K N δ),
  {x : Projectivization K (Fin (N + 1) → K) | (ack 7 (N + δ + Module.finrank ℚ K) : ℕ) * f.v599583 x.rep ≤ 1}.encard ≤
    (ack 7 (N + δ + Module.finrank ℚ K) : ℕ)
def w551207 : Prop := ∀ N δ, 2 ≤ δ → ∀ (K : Type) [Field K] [NumberField K] (f : w985791.w201436 K N δ) (x : Fin (N + 1) → K), x ≠ 0 → ¬ f.v930451 x →
  1 < (ack 7 (N + δ + Module.finrank ℚ K) * δ ^ ack 7 (N + δ + Module.finrank ℚ K) : ℕ) * f.v599583 x

end w858682
