import P.M95527

noncomputable section
namespace w439130.F
open NumberField Module w439130.v896959
open w357961.w560388.w574028 (ex)

def w370835 {F : Type} [Field F] [NumberField F] (x : 𝓞 F) : ℝ :=
  Real.log |((Algebra.norm ℤ x : ℤ) : ℝ)|

def w538677 {F : Type} [Field F] [NumberField F] (I : Ideal (𝓞 F)) : ℝ :=
  ∑ P ∈ (UniqueFactorizationMonoid.normalizedFactors I).toFinset, Real.log (Ideal.absNorm P : ℝ)

def w287648 : Prop := ∀ (F : Type) [Field F] [NumberField F] (x y : 𝓞 F),
  w168457 (x * y) ≤ w168457 x + w168457 y ∧ w168457 (x + y) ≤ max (w168457 x) (w168457 y) + 1 ∧ w168457 (-x) = w168457 x ∧ 0 ≤ w168457 x ∧
  (y ≠ 0 → w168457 x ≤ w168457 (x * y) + ((finrank ℚ F : ℝ) - 1) * w168457 y) ∧
  (x ≠ 0 → 0 ≤ w370835 x ∧ w370835 x ≤ finrank ℚ F * w168457 x) ∧
      (x ≠ 0 → y ≠ 0 → w370835 (x * y) = w370835 x + w370835 y) ∧
  ∀ n : ℤ, w168457 (n : 𝓞 F) = v023688 n ∧ w370835 (n : 𝓞 F) = finrank ℚ F * Real.log |(n : ℝ)|

def w912693 : Prop := ∀ (F : Type) [Field F] [NumberField F] (a c : 𝓞 F), c ≠ 0 →
  finrank ℚ F * w351061.ht ((a : F) / c) + Real.log (Ideal.absNorm (Ideal.span {a, c}) : ℝ) =
    w370835 c + ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.log (max 1 (w ((a : F) / c)))

def w475321 : Prop := ∀ (F : Type) [Field F] [NumberField F] (r : ℕ), 2 ≤ r → ∀ I :
    Ideal (𝓞 F), I ≠ ⊥ →
  ∃ U : Fin (r ^ 2 + 1) → Ideal (𝓞 F), (∏ j, U j ^ ex r j) ∣ I ∧
    (1 - 2 / (r : ℝ)) * Real.log (Ideal.absNorm I : ℝ) - w538677 I ≤
      ∑ j, ((ex r j : ℝ) - 1) * Real.log (Ideal.absNorm (U j) : ℝ)

def w339979 : Prop := ∀ (F : Type) [Field F] [NumberField F] (y : F),
  w351061.ht (y + 1) ≤ w351061.ht y + Real.log 2 ∧ w351061.ht (2 * y) ≤ w351061.ht y + Real.log 2 ∧
  w351061.ht y⁻¹ = w351061.ht y ∧ w351061.ht (y ^ 2) = 2 * w351061.ht y ∧ w351061.ht (-y) = w351061.ht y

end w439130.F
