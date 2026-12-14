import P.M49067

noncomputable section
namespace w439130.w078010
open NumberField Module w439130.V w439130.V.v817492 w439130.V.w618655 w439130.w906888 w439130.w906888.w487073
  w439130.v274497
open w351061 (ht w647290)

def w694436 (d : ℕ) : ℕ := 8 * (d + 3) + 1460 * (d + 11)

def w903182 (d L : ℕ) : ℕ := v538031 d 3 (2 ^ 2 ^ (L + 8 * (d + 3)))

def w821661 (d n L : ℕ) : ℕ := w281435 (w439130.One.w006416 d ^ 3) (2 * (n + 2)) (L + 8
  * (d + 3)) d

def w057651 (d n : ℕ) : ℕ → ℕ → ℕ
  | 0, L => v538031 d 3 (2 ^ 2 ^ L)
  | s + 1, L => 2 ^ 2 ^ w821661 d n L * (w903182 d L + 1) ^ (d + 1) *
      w057651 d n s (L + w694436 d)

def w799444 (d n : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | s + 1, L => max (2 ^ w821661 d n L) (w799444 d n s (L + w694436 d))

def w700055 : Prop := ∀ (σ : Type) (r : ℕ) (𝓛 : v963597 σ r) (g g' : ℕ), g ≤ g' → 𝓛.v074912 g →
  𝓛.v074912 g'

def w732270 : Prop := ∀ (k : Type) [Field k] [NumberField k] (d : ℕ), ∃ (𝓛 : v963597 (Fin d) 0)
  (c : 𝓛.γ → k),
  𝓛.s = d ∧ 𝓛.v074912 0 ∧ v319926 c = 1 ∧ ∀ a, w960950 𝓛 c a

def w376003 : Prop := ∀ d b : ℕ, b ≤ v538031 d 3 b

def w012988 : Prop := ∀ d b b' : ℕ, b ≤ b' → v538031 d 3 b ≤ v538031 d 3 b'

def w312853 : Prop := ∀ d L : ℕ, (w903182 d L + 2) ^ (d + 3) ≤ 2 ^ 2 ^ (L + w694436 d)

def w189600 : Prop := ∀ (k F : Type) [Field k] [NumberField k] [Field F] [NumberField F] [Algebra
  k F]
  (d n L s : ℕ) (x₀ : F) (𝓛 : v963597 (Fin d) 0) (c : 𝓛.γ → k), finrank k F = d → x₀ ≠ 0 → x₀ ≠ 1 →
  𝓛.s = s + 1 → 𝓛.v074912 (2 ^ 2 ^ L) → w960950 𝓛 c (w913974 k d x₀) → d + n + 2 ≤ L →
  ht x₀ / (n + 2) ≤ w481695 x₀ →
  (2 ^ 2 ^ w821661 d n L : ℕ) * (v319926 c + w067547 (2 ^ w821661 d n L) k) ≤
    ht x₀ →
  ∃ (w172253 : v963597 (Fin d) 0) (c' : w172253.γ → k), w172253.s = s ∧ w172253.v074912 (2 ^ 2 ^ (L + w694436 d)) ∧
    w960950 w172253 c' (w913974 k d x₀) ∧ v319926 c' ≤ ((w903182 d L + 1) ^ (d + 1) : ℕ) *
      v319926 c

def w864028 : Prop := ∀ (k F : Type) [Field k] [NumberField k] [Field F] [NumberField F]
  [Algebra k F]
  (d n s L : ℕ) (x₀ : F) (𝓛 : v963597 (Fin d) 0) (c : 𝓛.γ → k), finrank k F = d → x₀ ≠ 0 → x₀ ≠ 1 →
  𝓛.s = s → 𝓛.v074912 (2 ^ 2 ^ L) → w960950 𝓛 c (w913974 k d x₀) → d + n + 2 ≤ L →
  ht x₀ / (n + 2) ≤ w481695 x₀ →
  (w057651 d n s L : ℝ) * (v319926 c + w067547 (w799444 d n s L) k) ≤ ht x₀ → False

def w085940 : Prop := ∀ (F : Type) [Field F] [NumberField F] (n : ℕ) (x₀ : F) (Y : ℝ), 0 ≤
  Y →
  (1 + 1 / ((n : ℝ) + 1)) * (w647290 x₀ + Real.log |(discr F : ℝ)| / finrank ℚ F) + Y < ht x₀ →
  ht x₀ / (n + 2) ≤ w481695 x₀ ∧ Y < ht x₀

def w906187 : Prop := ∀ r n : ℕ,
  w891780 r n (2 * w057651 r n r (r + n + 2)) (w799444 r n r (r + n + 2))

def w522788 : Prop := ∀ d n s L : ℕ,
  w057651 d n s L ≤ 2 ^ 2 ^ (w821661 d n (L + (s + 1) * w694436 d) + s + 2)

def w784114 : Prop := ∀ d n s L : ℕ, w799444 d n s L ≤ 2 ^ w821661 d n (L + s *
  w694436 d)

def w637763 : Prop := ∀ d n : ℕ, 1 ≤ d →
  w821661 d n (d + n + 2 + (d + 1) * w694436 d) + d + 3 ≤ (d + 3).factorial ^ 160 * (n
    + 2) ^ 2

def w401232 : Prop := w575420 → w376003
def w215125 : Prop := w575420 → w012988
def w242755 : Prop := w575420 → w312853
def w046173 : Prop := w155274 → w634614 → w151413 → w376003 → w312853 →
  w700055 → w189600
def w562379 : Prop := w155274 → w376003 → w189600 → (∀ d, w336088 d (v538031 d 3)) →
  w111832 → w864028
def w121342 : Prop := w155274 → w732270 → w700055 → w085940 →
  w864028 →
  w906187
def w355583 : Prop := w012988 → w312853 → w522788
def w710874 : Prop := w155274 → w906187 → w522788 → w784114 →
  w637763 →
  w558521

end w439130.w078010
