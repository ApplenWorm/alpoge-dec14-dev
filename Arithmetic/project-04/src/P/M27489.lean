module
public import P.M96912

@[expose] public section

namespace w439130.V.v992012.w451509

open w351061 NumberField Height Module w439130.V.w618655

def w729326 (d b : ℕ) : ℕ := 3 ^ b * (2 * (2 ^ d * 9 ^ (b * d)) + 1) ^ (d + 1) * d

def w906817 (G : ℕ → ℕ) : ℕ → ℕ := w126701 (w126701^[3] G)

def w019979 (G : ℕ → ℕ) : ℕ → ℕ := (w906817 G)^[99]

def w159155 (E : ℕ → ℕ) (g d Δ B : ℕ) : ℕ := d * (E g * B + E (g + d) * (1 + Δ))

def w128818 (E : ℕ → ℕ) (g d Δ B : ℕ) : ℕ := (w729326 d (w159155 E g d Δ B) + 1) ^ (g + 1)

def w540101 (G : ℕ → ℕ) (g d Δ B : ℕ) : ℕ := w128818 (w019979 G) g d Δ B

def w034800 (E : ℕ → ℕ) (K : ℕ → ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ (g : ℕ) (P : Pair) (T : Fin P.n → Fin (P.M + 1)) (m : ℕ) (f : Fin (P.n + 1) → P.K) (𝒞 : w874488.v748001 P m 0 f),
    w260337 g P T → w855163 g 𝒞 → (AlgebraicIndependent ℚ fun i : Fin P.n => f i.succ / f 0) →
    (∀ i, w913216 g P.x (f i / f 0)) → ∀ (d Δ B : ℕ) (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
      |(discr F : ℝ)| ≤ Δ →
      {y : Fin (P.M + 1) → F | w440010 P.x y ∧ ¬ w536890 (E g) (y ∘ T) ∧ P.w372658 y ≤ B}.Finite ∧
      {y : Fin (P.M + 1) → F | w440010 P.x y ∧ ¬ w536890 (E g) (y ∘ T) ∧ P.w372658 y ≤ B}.ncard ≤
        K g d Δ B

end w439130.V.v992012.w451509
