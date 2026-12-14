import Mathlib
import P.M28223
import P.M62824
import P.M56924

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace w733392.w556726.A

open w733392.w556726
open scoped Polynomial

noncomputable section

structure v724991 {l : ℂ} (Λ : v885827 l) (ℓ : ℕ) (K1 : Type) [Field K1] [NumberField K1]
    (ι : K1 →+* ℂ) (l1 : K1) (r : Fin 3 → K1) : Prop where
  hl : ι l1 = l
  hg : Λ.w249014 2 = ∏ i : Fin 3, (Polynomial.X - Polynomial.C (ι (r i)))
  hh : Height.logHeight (w619250 l1 r) / (Module.finrank ℚ K1 : ℝ) ≤ v750528 l1 Λ.N
  hd : 1000 * (Module.finrank ℚ K1 : ℝ) * v750528 l1 Λ.N ≤ ℓ
  w006114 : 46000 ≤ ℓ

def w687699 (ℓ : ℕ) : ℝ := (ℓ : ℝ) ^ 2

def w545725 (ℓ : ℕ) : ℝ := (ℓ : ℝ) ^ 7

def v153280 (ℓ : ℕ) : ℝ := Real.exp (-w687699 ℓ)

def v874003 (ℓ : ℕ) : ℝ := Real.exp (-(3 * w687699 ℓ * w445784 ℓ))

def w064955 (ℓ : ℕ) : ℝ := Real.exp (w687699 ℓ * w445784 ℓ / 2)

def w771482 : Prop :=
  ∀ (φ : ℂ → ℂ) (Y M ε : ℝ) (n : ℕ), Odd n → 1 / (n : ℝ) ≤ Y → 0 ≤ ε →
    DifferentiableOn ℂ φ {t : ℂ | |t.im| ≤ Y} →
    (∀ t : ℂ, |t.im| ≤ Y → φ (t + 1) = φ t) →
    (∀ t : ℂ, |t.im| ≤ Y → ‖φ t‖ ≤ M) →
    (∀ j : ℕ, j < n → ‖φ ((j : ℂ) / (n : ℂ))‖ ≤ ε) →
      ∀ t : ℂ, |t.im| ≤ 1 / (n : ℝ) →
        ‖φ t‖ ≤ 24 * n * ε +
          12 * (M + n * ε * Real.exp (Real.pi * n * Y)) / Real.sinh (Real.pi * n * Y)

def w312113 : Prop :=
  ∀ (φ : ℂ → ℂ) (M ε r : ℝ) (n : ℕ), 0 < n → 0 < r → r ≤ 1 / 2 → 0 ≤ ε →
    DifferentiableOn ℂ φ (Metric.closedBall (0 : ℂ) 1) →
    (∀ s : ℂ, ‖s‖ ≤ 1 → ‖φ s‖ ≤ M) →
    (∀ j : ℕ, j < n →
      ‖φ ((r : ℂ) * Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (j : ℂ) / (n : ℂ)))‖ ≤ ε) →
      ∀ s : ℂ, ‖s‖ ≤ r → ‖φ s‖ ≤ 5 * n * ε + 4 * M * r ^ n

def w206145 : Prop :=
  ∀ L : PeriodPair, v354052 L →
    (∀ m n : ℤ, Real.sqrt 3 / 2 * max |(m : ℝ)| |(n : ℝ)| * ‖L.ω₁‖ ≤
      ‖(m : ℂ) * L.ω₁ + (n : ℂ) * L.ω₂‖) ∧
    ∀ w ∈ L.lattice, w ≠ 0 → ‖L.ω₁‖ ≤ ‖w‖

def w078340 : Prop :=
  ∀ L : PeriodPair, v354052 L →
    Summable (fun w : L.lattice => ‖(w : ℂ)‖⁻¹ ^ 3) ∧
      ∑' w : L.lattice, ‖(w : ℂ)‖⁻¹ ^ 3 ≤ 21 * ‖L.ω₁‖⁻¹ ^ 3

def w073182 : Prop :=
  ∀ L : PeriodPair, v354052 L → ∀ z : ℂ, z ≠ 0 → (∀ w ∈ L.lattice, ‖z‖ ≤ ‖z - w‖) →
    (∀ w ∈ L.lattice, ‖w‖ ≤ 2 * ‖w - z‖) ∧ ‖z / L.ω₁‖ ≤ ‖L.ω₂ / L.ω₁‖ ∧
      ‖PeriodPair.weierstrassP L z - 1 / z ^ 2‖ ≤
        252 * max ‖z / L.ω₁‖ (‖z / L.ω₁‖ ^ 2) * ‖L.ω₁‖⁻¹ ^ 2

def w061739 : Prop :=
  ∀ (l : ℂ) (Λ : v885827 l), ‖Λ.L1.ω₁‖⁻¹ ^ 2 ≤ 21 * max 1 ‖l‖ ∧ ‖Λ.L1.ω₁‖ ≤ Λ.N * ‖Λ.L2.ω₁‖

def w400043 : Prop :=
  ∀ (l : ℂ) (Λ : v885827 l) (ℓ : ℕ) (K1 : Type) [Field K1] [NumberField K1] (ι : K1 →+* ℂ) (l1 : K1)
    (r : Fin 3 → K1), v724991 Λ ℓ K1 ι l1 r →
      ‖Λ.L1.ω₁‖⁻¹ ≤ Real.exp (ℓ / 100) ∧ ‖Λ.L2.ω₁‖⁻¹ ≤ Real.exp (ℓ / 100)

def w240517 : Prop :=
  ∀ (l : ℂ) (Λ : v885827 l) (ℓ : ℕ) (K1 : Type) [Field K1] [NumberField K1] (ι : K1 →+* ℂ) (l1 : K1)
    (r : Fin 3 → K1), v724991 Λ ℓ K1 ι l1 r →
      ‖Λ.L1.ω₂ / Λ.L1.ω₁‖ ≤ ℓ ∧ ‖Λ.L2.ω₂ / Λ.L2.ω₁‖ ≤ ℓ

def w311539 : Prop :=
  ∀ (l : ℂ) (Λ : v885827 l) (ℓ : ℕ) (K1 : Type) [Field K1] [NumberField K1] (ι : K1 →+* ℂ) (l1 : K1)
    (r : Fin 3 → K1), v724991 Λ ℓ K1 ι l1 r →
      ∀ i j : Fin 2, |(Λ.M i j : ℝ)| ≤ 2 * Λ.N * ℓ

section Defs

variable {l : ℂ} (Λ : v885827 l)

def w222087 : Fin 4 → ℂ :=
  ![Λ.L1.ω₂ / Λ.L1.ω₁, Λ.L1.ω₁ / Λ.L1.ω₂, Λ.L2.ω₂ / Λ.L2.ω₁, Λ.L2.ω₁ / Λ.L2.ω₂]

def w176945 (ℓ : ℕ) (i : Fin 4) : ℕ := ⌊(w545725 ℓ + 2) / |(w222087 Λ i).im|⌋₊

def w312367 (ℓ : ℕ) (i : Fin 4) (ζ : ℂ) : ℂ :=
  ∏ k ∈ Finset.Icc (-(w176945 Λ ℓ i : ℤ)) (w176945 Λ ℓ i),
    Complex.sin ((Real.pi : ℂ) * (ζ - (k : ℂ) * w222087 Λ i))

open Classical in
def w715144 (ℓ : ℕ) (i : Fin 4) (ζ : ℂ) : ℂ :=
  if Λ.w722624 i * ζ ∈ (Λ.w683382 i).lattice then deriv (w312367 Λ ℓ i) ζ ^ 2 / Λ.w722624 i ^ 2
  else w312367 Λ ℓ i ζ ^ 2 * Λ.v617636 i (Λ.w722624 i * ζ)

def v066965 (ℓ : ℕ) : ℝ := ‖Λ.L2.ω₁‖ / (2 * Λ.N * ℓ)

def ev (ℓ : ℕ) : Fin 4 → ℂ := fun k => (v066965 Λ ℓ : ℂ) * Λ.w187560 k

def w882505 (ℓ : ℕ) (i : Fin 4) (t s : ℂ) : ℂ := 1 / 2 + t + s * ev Λ ℓ i / Λ.w722624 i

def w825127 (ℓ : ℕ) (F : MvPolynomial (Fin 4) ℤ) (t s : ℂ) : ℂ :=
  ∑ m ∈ F.support, ((F.coeff m : ℤ) : ℂ) *
    ∏ i, w312367 Λ ℓ i (w882505 Λ ℓ i t s) ^ (2 * (w407988 ℓ - m i)) * w715144 Λ ℓ i (w882505 Λ ℓ i t s) ^ (m i)

def w868153 (F : MvPolynomial (Fin 4) ℤ) (a k : ℕ) : ℂ :=
  MvPolynomial.aeval Λ.v918797 ((⇑(Λ.w269440 (Λ.w247127 + (a : ℂ) • Λ.w187560)))^[k]
    (w843103 (MvPolynomial.map (Int.castRingHom ℂ) F)))

end Defs

def w389244 : Prop :=
  ∀ (l : ℂ) (Λ : v885827 l) (ℓ : ℕ) (K1 : Type) [Field K1] [NumberField K1] (ι : K1 →+* ℂ) (l1 : K1)
    (r : Fin 3 → K1), v724991 Λ ℓ K1 ι l1 r → ∀ i : Fin 4,
      1 / (2 * (ℓ : ℝ)) ≤ |(w222087 Λ i).im| ∧ (2 * w176945 Λ ℓ i + 1 : ℝ) ≤ 5 * ℓ * w545725 ℓ

def w193129 : Prop :=
  ∀ (l : ℂ) (Λ : v885827 l) (ℓ : ℕ) (i : Fin 4) (ζ : ℂ),
    w312367 Λ ℓ i (ζ + 1) ^ 2 = w312367 Λ ℓ i ζ ^ 2 ∧ w715144 Λ ℓ i (ζ + 1) = w715144 Λ ℓ i ζ

def w649044 : Prop :=
  ∀ (l : ℂ) (Λ : v885827 l) (ℓ : ℕ) (K1 : Type) [Field K1] [NumberField K1] (ι : K1 →+* ℂ) (l1 : K1)
    (r : Fin 3 → K1), v724991 Λ ℓ K1 ι l1 r → ∀ i : Fin 4,
      DifferentiableOn ℂ (w715144 Λ ℓ i) {ζ : ℂ | |ζ.im| ≤ w545725 ℓ + 1} ∧
      ∀ ζ : ℂ, |ζ.im| ≤ w545725 ℓ + 1 →
        ‖w312367 Λ ℓ i ζ‖ ^ 2 ≤ Real.exp (71 * ℓ * w545725 ℓ ^ 2) ∧
          ‖w715144 Λ ℓ i ζ‖ ≤ Real.exp (71 * ℓ * w545725 ℓ ^ 2)

def w467504 : Prop :=
  ∀ (l : ℂ) (Λ : v885827 l) (ℓ : ℕ) (K1 : Type) [Field K1] [NumberField K1] (ι : K1 →+* ℂ) (l1 : K1)
    (r : Fin 3 → K1), v724991 Λ ℓ K1 ι l1 r → ∀ (i : Fin 4) (ζ : ℂ), ‖ζ - 1 / 2‖ ≤ 1 / (4 * (ℓ : ℝ)) →
      (4 * (ℓ : ℝ)) ^ (-(5 * (ℓ : ℝ) * w545725 ℓ)) ≤ ‖w312367 Λ ℓ i ζ‖

def w266832 : Prop :=
  ∀ (l : ℂ) (Λ : v885827 l) (ℓ : ℕ) (F : MvPolynomial (Fin 4) ℤ) (t s : ℂ),
    (∀ i, F.degreeOf i < w407988 ℓ) →
    (∀ i, Λ.w722624 i * w882505 Λ ℓ i t s ∉ (Λ.w683382 i).lattice) →
      w825127 Λ ℓ F t s = (∏ i, w312367 Λ ℓ i (w882505 Λ ℓ i t s) ^ (2 * w407988 ℓ)) *
        MvPolynomial.aeval (Λ.v034202 fun i => Λ.w722624 i * w882505 Λ ℓ i t s)
          (w843103 (MvPolynomial.map (Int.castRingHom ℂ) F))

def w371817 : Prop :=
  ∀ (l : ℂ) (Λ : v885827 l) (ℓ : ℕ) (K1 : Type) [Field K1] [NumberField K1] (ι : K1 →+* ℂ) (l1 : K1)
    (r : Fin 3 → K1), v724991 Λ ℓ K1 ι l1 r → ∀ F : MvPolynomial (Fin 4) ℤ,
      (∀ i, F.degreeOf i < w407988 ℓ) → (∀ m, |F.coeff m| ≤ 2 ^ w445784 ℓ) →
        (∀ s : ℂ, ‖s‖ ≤ 1 →
          DifferentiableOn ℂ (fun t => w825127 Λ ℓ F t s) {t : ℂ | |t.im| ≤ w545725 ℓ}) ∧
        (∀ t : ℂ, |t.im| ≤ w545725 ℓ →
          DifferentiableOn ℂ (fun s => w825127 Λ ℓ F t s) (Metric.closedBall (0 : ℂ) 1)) ∧
        (∀ t s : ℂ, w825127 Λ ℓ F (t + 1) s = w825127 Λ ℓ F t s) ∧
        ∀ t s : ℂ, |t.im| ≤ w545725 ℓ → ‖s‖ ≤ 1 → ‖w825127 Λ ℓ F t s‖ ≤ w064955 ℓ

def w389014 : Prop :=
  ∀ ℓ : ℕ, 46000 ≤ ℓ → ∃ n1 : ℕ, Odd n1 ∧ 2 * w687699 ℓ * w445784 ℓ / w545725 ℓ ≤ n1 ∧
    (n1 : ℝ) ≤ 3 * w687699 ℓ * w445784 ℓ / w545725 ℓ

def w551990 : Prop :=
  ∀ ℓ n1 : ℕ, 46000 ≤ ℓ → (n1 : ℝ) ≤ 3 * w687699 ℓ * w445784 ℓ / w545725 ℓ →
    (4 * w064955 ℓ / v874003 ℓ) ^ (4 * w445784 ℓ * n1) < (2 : ℝ) ^ (w445784 ℓ * w407988 ℓ ^ 4)

def w029086 : Prop :=
  ∀ (l : ℂ) (Λ : v885827 l) (ℓ : ℕ) (K1 : Type) [Field K1] [NumberField K1] (ι : K1 →+* ℂ) (l1 : K1)
    (r : Fin 3 → K1), v724991 Λ ℓ K1 ι l1 r → ∀ n1 : ℕ, Odd n1 →
      2 * w687699 ℓ * w445784 ℓ / w545725 ℓ ≤ n1 → (n1 : ℝ) ≤ 3 * w687699 ℓ * w445784 ℓ / w545725 ℓ →
        ∃ F : MvPolynomial (Fin 4) ℤ, F ≠ 0 ∧ (∀ i, F.degreeOf i < w407988 ℓ) ∧
          (∀ m, |F.coeff m| ≤ 2 ^ w445784 ℓ) ∧
          ∀ j : ℕ, j < n1 → ∀ k : ℕ, k < 2 * w445784 ℓ →
            ‖w825127 Λ ℓ F ((j : ℂ) / (n1 : ℂ))
              ((v153280 ℓ : ℂ) * Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) /
                ((2 * w445784 ℓ : ℕ) : ℂ)))‖ ≤ v874003 ℓ

def w439083 : Prop :=
  ∀ (l : ℂ) (Λ : v885827 l) (ℓ : ℕ) (K1 : Type) [Field K1] [NumberField K1] (ι : K1 →+* ℂ) (l1 : K1)
    (r : Fin 3 → K1), v724991 Λ ℓ K1 ι l1 r → ∀ n1 : ℕ, Odd n1 →
      2 * w687699 ℓ * w445784 ℓ / w545725 ℓ ≤ n1 → (n1 : ℝ) ≤ 3 * w687699 ℓ * w445784 ℓ / w545725 ℓ →
        ∀ F : MvPolynomial (Fin 4) ℤ, (∀ i, F.degreeOf i < w407988 ℓ) →
          (∀ m, |F.coeff m| ≤ 2 ^ w445784 ℓ) →
          (∀ j : ℕ, j < n1 → ∀ k : ℕ, k < 2 * w445784 ℓ →
            ‖w825127 Λ ℓ F ((j : ℂ) / (n1 : ℂ))
              ((v153280 ℓ : ℂ) * Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) /
                ((2 * w445784 ℓ : ℕ) : ℂ)))‖ ≤ v874003 ℓ) →
            ∀ t s : ℂ, ‖t‖ ≤ v153280 ℓ → ‖s‖ ≤ v153280 ℓ →
              ‖w825127 Λ ℓ F t s‖ ≤ Real.exp (-(14 / 10 * w687699 ℓ * w445784 ℓ))

def w436334 : Prop :=
  ∀ (l : ℂ) (Λ : v885827 l) (ℓ : ℕ) (K1 : Type) [Field K1] [NumberField K1] (ι : K1 →+* ℂ) (l1 : K1)
    (r : Fin 3 → K1), v724991 Λ ℓ K1 ι l1 r → ∀ F : MvPolynomial (Fin 4) ℤ,
      (∀ i, F.degreeOf i < w407988 ℓ) →
      (∀ t s : ℂ, ‖t‖ ≤ v153280 ℓ → ‖s‖ ≤ v153280 ℓ →
        ‖w825127 Λ ℓ F t s‖ ≤ Real.exp (-(14 / 10 * w687699 ℓ * w445784 ℓ))) →
        ∀ a : ℕ, a ≤ w445784 ℓ → ∀ k : ℕ, k < w445784 ℓ → ‖w868153 Λ F a k‖ ≤ Real.exp (-(w687699 ℓ * w445784 ℓ / 4))

def w427811 : Prop :=
  ∀ (l : ℂ) (Λ : v885827 l) (ℓ : ℕ) (K1 : Type) [Field K1] [NumberField K1] (ι : K1 →+* ℂ) (l1 : K1)
    (r : Fin 3 → K1), v724991 Λ ℓ K1 ι l1 r → ∀ F : MvPolynomial (Fin 4) ℤ,
      (∀ i, F.degreeOf i < w407988 ℓ) → (∀ m, |F.coeff m| ≤ 2 ^ w445784 ℓ) →
        ∀ a : ℕ, a ≤ w445784 ℓ → ∀ k : ℕ, k < w445784 ℓ →
          ‖w868153 Λ F a k‖ ≤ Real.exp (-(w687699 ℓ * w445784 ℓ / 4)) → w868153 Λ F a k = 0

def w638644 : Prop :=
  ∀ (l : ℂ) (Λ : v885827 l) (T : ℕ) (P : w704041),
    (∀ a : ℕ, a ≤ T → ∀ k : ℕ, k < T →
      MvPolynomial.aeval Λ.v918797 ((⇑(Λ.w269440 (Λ.w247127 + (a : ℂ) • Λ.w187560)))^[k] P) = 0) →
      ∀ κ : Fin 2 → ℕ, κ 0 + κ 1 < T → MvPolynomial.aeval Λ.v918797 (Λ.w635076 κ P) = 0

theorem w363665 (w300638 : w389014) (h4 : w029086) (w041676 : w439083) (w632523 : w436334) (w363163 : w427811) (w378989 : w638644) : w098713 := by
  intro l Λ ℓ K1 _ _ ι l1 r hl hg hh hd w006114
  have H : v724991 Λ ℓ K1 ι l1 r := ⟨hl, hg, hh, hd, w006114⟩
  obtain ⟨n1, hodd, hlo, hhi⟩ := w300638 ℓ w006114
  obtain ⟨F, hF0, w795580, w639332, w494155⟩ := h4 l Λ ℓ K1 ι l1 r H n1 hodd hlo hhi
  refine ⟨F, hF0, w795580, ?_⟩
  have w740289 := w041676 l Λ ℓ K1 ι l1 r H n1 hodd hlo hhi F w795580 w639332 w494155
  have hγ := w632523 l Λ ℓ K1 ι l1 r H F w795580 w740289
  exact w378989 l Λ (w445784 ℓ) _ fun a ha k hk => w363163 l Λ ℓ K1 ι l1 r H F w795580 w639332 a ha k hk (hγ a ha k hk)

end

end w733392.w556726.A
