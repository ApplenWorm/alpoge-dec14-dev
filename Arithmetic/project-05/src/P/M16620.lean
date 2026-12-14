module
public import P.M95130

@[expose] public section

noncomputable section

namespace w387988

open NumberField Real Polynomial w351061

def w793295 (K : ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ f : ℤ[X], (f.map (Int.castRingHom ℚ)).Separable → ∀ H n : ℕ, (∀ i, |f.coeff i| ≤ (H : ℤ)) →
    ∀ a b : ℤ, IsCoprime a b → b * w808530 f a b ≠ 0 →
      max |(a : ℝ)| |(b : ℝ)| ^ ((f.natDegree : ℝ) - 1 - 1 / ((n : ℝ) + 1)) ≤
        (K f.natDegree H n : ℝ) * (w856042 (b * w808530 f a b).natAbs : ℝ)

def w324264 (K : ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ f : ℤ[X], (f.map (Int.castRingHom ℚ)).Separable → ∀ H n : ℕ, (∀ i, |f.coeff i| ≤ (H : ℤ)) →
    ∀ a b : ℤ, IsCoprime a b → w808530 f a b ≠ 0 →
      max |(a : ℝ)| |(b : ℝ)| ^ ((f.natDegree : ℝ) - 2 - 1 / ((n : ℝ) + 1)) ≤
        (K f.natDegree H n : ℝ) * (w856042 (w808530 f a b).natAbs : ℝ)

def w437712 (K : ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ f : ℤ[X], (f.map (Int.castRingHom ℚ)).Separable → ∀ H n : ℕ, (∀ i, |f.coeff i| ≤ (H : ℤ)) →
    ∀ m : ℤ, m ≠ 0 → f.eval m ≠ 0 →
      |(m : ℝ)| ^ ((f.natDegree : ℝ) - 1 - 1 / ((n : ℝ) + 1)) ≤
        (K f.natDegree H n : ℝ) * (w856042 (f.eval m).natAbs : ℝ)

def w385720 (D C : ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ f : ℤ[X], (f.map (Int.castRingHom ℚ)).Separable → ∀ H n : ℕ, (∀ i, |f.coeff i| ≤ (H : ℤ)) →
    ∀ (F : Type) [Field F] [NumberField F] (B : ℝ),
      w643302 F (1 / ((D f.natDegree H n : ℝ) + 1)) B →
        w958199 F (f.map (Int.castRingHom ℚ)) (1 / ((n : ℝ) + 1)) (B + C f.natDegree H n)

def w295008 (A : ℕ → ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ f : ℤ[X], (f.map (Int.castRingHom ℚ)).Separable → ∀ H d n : ℕ, (∀ i, |f.coeff i| ≤ (H : ℤ)) →
    v084879 (f.map (Int.castRingHom ℚ)) d (1 / ((n : ℝ) + 1)) (fun L => (A f.natDegree H d n : ℝ) * (1 + L))

def w300303 (C : ℕ → ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ f : ℤ[X], (f.map (Int.castRingHom ℚ)).Separable → ∀ H d n : ℕ, (∀ i, |f.coeff i| ≤ (H : ℤ)) →
    v084879 (f.map (Int.castRingHom ℚ)) d (1 / ((n : ℝ) + 1)) (fun L => L / d + (C f.natDegree H d n : ℝ))

def w000510 (F : Type) [Field F] [NumberField F] (K : ℕ → ℕ) : Prop :=
  ∀ n : ℕ, ∀ x : F, x ≠ 0 → x ≠ 1 → ht x ≤ (1 + 1 / ((n : ℝ) + 1)) * w647290 x + K n

def w114378 (F : Type) [Field F] [NumberField F] (C : ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ f : ℤ[X], (f.map (Int.castRingHom ℚ)).Separable → ∀ H n : ℕ, (∀ i, |f.coeff i| ≤ (H : ℤ)) →
    w958199 F (f.map (Int.castRingHom ℚ)) (1 / ((n : ℝ) + 1)) (C f.natDegree H n)

end w387988
