import P.M99866

noncomputable section
namespace w439130.w000119
open MvPolynomial NumberField Module w439130.v896959 w439130.F
open w357961.w560388.w574028 (ex)

def w369340 : Prop := ∀ (F : Type) [Field F] [NumberField F] (q : ℕ) (G : MvPolynomial (Fin 2) (𝓞 F)) (B : ℝ)
  (a b : 𝓞 F), G ≠ 0 → G.IsHomogeneous q → 0 ≤ B → (∀ i, w168457 (G.coeff i) ≤ B) → b ≠ 0 → w009707 G a b ≠ 0 →
    ∃ (num den : 𝓞 F) (j : ℕ), ((num : 𝓞 F) - j * den) * b = den * a ∧ den ≠ 0 ∧
      w009707 (w381272 (j : 𝓞 F) G) num den ≠ 0 ∧ w009707 (w381272 (j : 𝓞 F) G) 0 1 ≠ 0 ∧
      (∀ i, w168457 ((w381272 (j : 𝓞 F) G).coeff i) ≤ B + q * Real.log (2 * (finrank ℚ F + q + 1)) + Real.log (q + 1)) ∧
      (∀ w : InfinitePlace F, w351061.ht ((a : F) / b) - finrank ℚ F * w627752 F -
        Real.log (2 * (finrank ℚ F + q + 1)) ≤ Real.log (w (num : F))) ∧
      w168457 num ≤ w351061.ht ((a : F) / b) + w627752 F + Real.log (finrank ℚ F + q + 1) ∧
      w168457 den ≤ w351061.ht ((a : F) / b) + w627752 F ∧
      Real.log (Ideal.absNorm (Ideal.span {num, den}) : ℝ) ≤ finrank ℚ F * w627752 F

def w903215 : Prop := ∀ (F : Type) [Field F] [NumberField F] (q : ℕ) (G : MvPolynomial (Fin 2) (𝓞 F)) (B' : ℝ),
  1 ≤ q → G.IsHomogeneous q → Squarefree (map (algebraMap (𝓞 F) F) G) → w009707 G 0 1 ≠ 0 → 0 ≤ B' →
    (∀ i, w168457 (G.coeff i) ≤ B') →
    ∃ (w965044 : 𝓞 F) (u w : Polynomial (𝓞 F)), w965044 ≠ 0 ∧
      u * w193011 G + w * Polynomial.derivative (w193011 G) = Polynomial.C w965044 ∧
      w168457 w965044 ≤ 8 * q ^ 2 * (B' + 1)

def w321777 : Prop := ∀ (F : Type) [Field F] [NumberField F] (q r : ℕ) (G : MvPolynomial (Fin 2) (𝓞 F)) (B : ℝ)
  (a b : 𝓞 F), 3 ≤ q → 2 ≤ r → G.IsHomogeneous q → Squarefree (map (algebraMap (𝓞 F) F) G) → 0 ≤ B →
    (∀ i, w168457 (G.coeff i) ≤ B) → b ≠ 0 → w009707 G a b ≠ 0 → ∃ R : w826054 F r, R.w767388 q G a b B

def w796095 : Prop := ∀ (F : Type) [Field F] [NumberField F] (q r K' : ℕ) (G : MvPolynomial (Fin 2) (𝓞 F))
  (B : ℝ) (a b : 𝓞 F) (R : w826054 F r), R.w767388 q G a b B →
    ∀ i, eval (R.w223371 G K') (v748800 (𝓞 F) r K' (R.v489398 G) R.w379329 R.w717333 R.w627731 i) = 0

def w568884 : Prop := ∀ (F : Type) [Field F] [NumberField F] (q r : ℕ) (G : MvPolynomial (Fin 2) (𝓞 F))
  (B : ℝ) (a b : 𝓞 F) (R : w826054 F r), 3 ≤ q → 2 ≤ r → 0 ≤ B → R.w767388 q G a b B →
  (w316249 (finrank ℚ F) q r : ℝ) * (w627752 F + B) ≤ w351061.ht ((a : F) / b) →
    (∀ i, w168457 ((R.v489398 G).coeff i) ≤ w316249 (finrank ℚ F) q r * (w627752 F + B)) ∧
    r * v023688 R.w379329 ≤ w316249 (finrank ℚ F) q r * (w627752 F + B) ∧
    v023688 R.w717333 ≤ w316249 (finrank ℚ F) q r * (w627752 F + B) ∧
    v023688 R.w627731 ≤ w316249 (finrank ℚ F) q r * (w627752 F + B) ∧
    w168457 (R.v565426 G) ≤ w316249 (finrank ℚ F) q r * (w627752 F + B) ∧
    R.num ≠ 0 ∧ R.v565426 G ≠ 0 ∧
    w168457 R.num ≤ w351061.ht ((a : F) / b) + w316249 (finrank ℚ F) q r * (w627752 F + B) ∧
    w168457 R.den ≤ w351061.ht ((a : F) / b) + w316249 (finrank ℚ F) q r * (w627752 F + B) ∧
    finrank ℚ F * (w351061.ht ((a : F) / b) - w316249 (finrank ℚ F) q r * (w627752 F + B)) ≤
      v023688 (Algebra.norm ℤ R.num)

def w813041 : Prop := ∀ (F : Type) [Field F] [NumberField F] (q r : ℕ) (G : MvPolynomial (Fin 2) (𝓞 F))
  (B : ℝ) (a b : 𝓞 F) (R : w826054 F r), 3 ≤ q → 2 ≤ r → 0 ≤ B → R.w767388 q G a b B →
  (w316249 (finrank ℚ F) q r : ℝ) * (w627752 F + B) ≤ w351061.ht ((a : F) / b) →
    0 ≤ w370835 (R.v080867 G) / finrank ℚ F ∧
    w370835 (R.v080867 G) / finrank ℚ F ≤
      q * w351061.ht ((a : F) / b) + w316249 (finrank ℚ F) q r * (w627752 F + B) ∧
    w168457 R.beta ≤ (q * w351061.ht ((a : F) / b) - w370835 (R.v080867 G) / finrank ℚ F +
      w316249 (finrank ℚ F) q r * (w627752 F + B)) / r ∧
    w168457 (R.v080867 G * R.zeta ^ r) ≤
      w370835 (R.v080867 G) / finrank ℚ F + w316249 (finrank ℚ F) q r * (w627752 F + B)

def w239887 : Prop := ∀ (F : Type) [Field F] [NumberField F] (q r K' : ℕ) (G : MvPolynomial (Fin 2) (𝓞 F))
  (B : ℝ) (a b : 𝓞 F) (R : w826054 F r), 3 ≤ q → 2 ≤ r → 0 ≤ B → R.w767388 q G a b B →
  (w316249 (finrank ℚ F) q r : ℝ) * (w627752 F + B) ≤ w351061.ht ((a : F) / b) →
    finrank ℚ F * (K' * (w351061.ht ((a : F) / b) - w316249 (finrank ℚ F) q r * (w627752 F + B)) +
      (1 - 2 / (r : ℝ)) * (w370835 (R.v080867 G) / finrank ℚ F) - w708932 q G a b -
      w316249 (finrank ℚ F) q r * (w627752 F + B)) ≤ v023688 (Algebra.norm ℤ (R.num ^ K' * R.w464261))

def w912372 : Prop := ∀ (F : Type) [Field F] [NumberField F] (q r K' : ℕ) (G : MvPolynomial (Fin 2) (𝓞 F))
  (B : ℝ) (a b : 𝓞 F) (R : w826054 F r), 3 ≤ q → 2 ≤ r → 0 ≤ B → R.w767388 q G a b B →
  (w316249 (finrank ℚ F) q r : ℝ) * (w627752 F + B) ≤ w351061.ht ((a : F) / b) →
    ∀ x, w168457 (R.w223371 G K' x) ≤ (2 * K' + 9 * finrank ℚ F * q) * w351061.ht ((a : F) / b)

def w598411 : Prop :=
  w340264 → w841131 → w834516 → w574053 → w907107 → w287648 → w369340
def w124485 : Prop := w608369 → w760882 → w177925 → w903215
def w831775 : Prop := w369340 → w903215 → w574053 → w151706 → w676265 → w056333 →
  w964054 → w107227 → v265048 → v727225 → w321777
def w081109 : Prop := w096725 → w287648 → w813041
def w734298 : Prop := w287648 → w239887
def w681811 : Prop := w096725 → w287648 → w912372

end w439130.w000119
