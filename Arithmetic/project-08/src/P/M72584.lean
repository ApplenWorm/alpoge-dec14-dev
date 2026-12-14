module
public import P.M94151

@[expose] public section

noncomputable section

namespace w439130.w290523.w945044

open w351061 w387988 IsDedekindDomain NumberField Real Module

def w642005 : Prop :=
  ∀ (K : Type) [Field K] [CharZero K] (a b x y : K) (t : Fin 4 → K), 4 * a ^ 3 + 27 * b ^ 2 ≠ 0 →
    y ^ 2 = x ^ 3 + a * x + b → w387988.w827083 a x y t → Function.Injective t

def w878874 : Prop := w387988.w426440 → w642005

def w843656 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (t : Fin 4 → F), Function.Injective t →
    ∀ (v : HeightOneSpectrum (𝓞 F)) (j k : Fin 4), j ≠ k →
      ∀ q ∈ [(t 0 - t 1) * (t 2 - t 3), (t 0 - t 2) * (t 3 - t 1), (t 0 - t 3) * (t 1 - t 2)],
        (∑ i, min (w387988.w698702 v (t (i + 1) - t (i + 2))) (w387988.w698702 v (t (i + 3) - t (i + 2))) ≤
          w387988.w698702 v q + 2 * w387988.w698702 v (t j - t k)) ∧
        ∑ i, min (w387988.w698702 v (t (i + 1) - t (i + 2))) (w387988.w698702 v (t (i + 3) - t (i + 2))) ≤
          2 * w387988.w698702 v q

def w810281 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (a b x y : F) (t : Fin 4 → F), y ^ 2 = x ^ 3 + a * x + b →
    w387988.w827083 a x y t → Function.Injective t → ∀ v : HeightOneSpectrum (𝓞 F),
      (a ≠ 0 → ∃ q ∈ [(t 0 - t 1) * (t 2 - t 3), (t 0 - t 2) * (t 3 - t 1)],
        2 * w387988.w698702 v q ≤ w387988.w698702 v (48 * a)) ∧
      (b ≠ 0 → ∃ q ∈ [(t 0 - t 1) * (t 2 - t 3), (t 0 - t 2) * (t 3 - t 1)],
        3 * w387988.w698702 v q ≤ w387988.w698702 v (1728 * b)) ∧
      (x ≠ 0 → ∃ j k : Fin 4, j ≠ k ∧ 2 * w387988.w698702 v (t j - t k) ≤ w387988.w698702 v (48 * x))

def w622329 : Prop := w387988.w426440 → w810281

def w087701 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (v : HeightOneSpectrum (𝓞 F)), ∃ p : ℕ, p.Prime ∧
    0 < w387988.w698702 v (p : F) ∧
      ∀ z : ℤ, z ≠ 0 → w387988.w698702 v (z : F) = padicValInt p z * w387988.w698702 v (p : F)

def w778242 : Prop :=
  w642005 → w843656 → w810281 → w087701 → w387988.w801581

end w439130.w290523.w945044
