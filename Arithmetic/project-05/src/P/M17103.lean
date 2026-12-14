module
public import P.M04432

@[expose] public section

namespace w439130.w859866.w451509
open Polynomial w439130.w409989.w451509

def w660403 : Prop :=
  ∀ T : ℕ → ℕ → ℕ, w710278 T → ∀ f : ℤ[X], (f.map (Int.castRingHom ℚ)).Separable → 2 ≤ f.natDegree →
    ∀ H n : ℕ, (∀ i, |f.coeff i| ≤ (H : ℤ)) → ∀ a b : ℤ, IsCoprime a b → b * w387988.w808530 f a b ≠ 0 →
      max |(a : ℝ)| |(b : ℝ)| ^ ((f.natDegree : ℝ) - 1 - 1 / ((n : ℝ) + 1)) ≤
        Real.exp (((f.natDegree : ℝ) - 1 - 1 / ((n : ℝ) + 1)) * T (f.natDegree + 1) n * (1 + Real.log H)) *
          (w351061.w856042 (b * w387988.w808530 f a b).natAbs : ℝ)

def w136541 : Prop :=
  ∀ f : ℤ[X], f.natDegree ≤ 1 → ∀ (n : ℕ) (a b : ℤ), b * w387988.w808530 f a b ≠ 0 →
    max |(a : ℝ)| |(b : ℝ)| ^ ((f.natDegree : ℝ) - 1 - 1 / ((n : ℝ) + 1)) ≤
      (w351061.w856042 (b * w387988.w808530 f a b).natAbs : ℝ)

def w329392 : Prop :=
  ∀ d H A n : ℕ, Real.exp (((d : ℝ) - 1 - 1 / ((n : ℝ) + 1)) * A * (1 + Real.log H)) ≤ ((3 ^ (d * A * (1 + H)) : ℕ) : ℝ)

def w786600 : Prop :=
  ∀ q H A n : ℕ, 2 ≤ H → Real.exp (((q : ℝ) - 1 - 1 / ((n : ℝ) + 1)) * A * (1 + Real.log H)) ≤ (H : ℝ) ^ (3 * q * A)

def w853421 : Prop := ∀ T : ℕ → ℕ → ℕ, w710278 T → w793295 (w218176 T)

def w598404 : Prop := ∀ T : ℕ → ℕ → ℕ, w710278 T → w086084 (w430385 T)

end w439130.w859866.w451509
