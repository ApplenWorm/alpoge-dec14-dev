import P.M71087

noncomputable section
namespace w439130.w906888
open NumberField IsDedekindDomain Module

def w836812 (F : Type) [Field F] [NumberField F] : ℝ := Real.log |(discr F : ℝ)| / finrank ℚ F

def v088870 (B : ℕ) (F : Type) [Field F] [NumberField F] : ℝ :=
  B * ((1 + Real.log (finrank ℚ F)) ^ B + w836812 F)

def w172014 (ε : ℝ) (B : ℕ) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (x : F), x ≠ 0 → x ≠ 1 →
    w351061.ht x ≤ (1 + ε) * w351061.w647290 x + v088870 B F

def w151770 (B : ℕ → ℕ) : Prop := ∀ n : ℕ, w172014 (1 / (n + 1)) (B n)

def w213915 (A : ℕ → ℕ) : Prop := ∀ n d : ℕ, w351061.w588642 d (1 / (n + 1)) (A n)

def w517469 : Prop := ∀ ε > 0, ∃ A : ℝ, ∀ d : ℕ, w351061.w588642 d ε A

def w327718 : Prop := ∃ A : ℕ → ℕ, Computable A ∧ w213915 A

def w426654 {F : Type} [Field F] [NumberField F] (q : ℕ) (G : MvPolynomial (Fin 2) (𝓞 F)) (a b : 𝓞 F) : ℝ :=
  (∑ᶠ (v : HeightOneSpectrum (𝓞 F))
    (_ : v.intValuation (MvPolynomial.eval ![a, b] G) < max (v.intValuation a) (v.intValuation b) ^ q),
    Real.log (Ideal.absNorm v.asIdeal)) / finrank ℚ F

def w074723 (q : ℕ) (δ : ℝ) (B : ℕ) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (G : MvPolynomial (Fin 2) (𝓞 F)) (H : ℝ), G.IsHomogeneous q →
    Squarefree (MvPolynomial.map (algebraMap (𝓞 F) F) G) → 0 ≤ H →
    (∀ i, house ((G.coeff i : 𝓞 F) : F) ≤ Real.exp H) →
    ∀ a b : 𝓞 F, b ≠ 0 → MvPolynomial.eval ![a, b] G ≠ 0 → B * H + v088870 B F ≤ w351061.ht ((a : F) / b) →
      ((q : ℝ) - 2 - δ) * w351061.ht ((a : F) / b) ≤ w426654 q G a b

def w785342 (B : ℕ → ℕ → ℕ) : Prop := ∀ q n : ℕ, 3 ≤ q → w074723 q (1 / (n + 1)) (B q n)

def w616639 : Prop := ∀ n B : ℕ, w074723 3 (1 / ((n + 1 : ℕ) + 1)) B → w172014 (1 / (n + 1)) B

def w593466 : Prop := ∀ (B : ℕ) (F : Type) [Field F] [NumberField F],
  v088870 B F ≤ (9 * B * B.factorial : ℕ) * (1 + Real.log |(discr F : ℝ)|)

def w249830 : Prop := ∀ (F : Type) [Field F] [NumberField F], 0 ≤ w836812 F ∧
  (∀ B B' : ℕ, B ≤ B' → v088870 B F ≤ v088870 B' F) ∧ (∀ B : ℕ, (B : ℝ) ≤ v088870 B F) ∧
  (∀ B c : ℕ, c ≤ B → B * ((1 + Real.log (finrank ℚ F)) ^ c + w836812 F) ≤ v088870 B F) ∧
  ∀ B c : ℕ, c * v088870 B F ≤ v088870 (c * B) F

theorem w696168 (h : w593466) {B : ℕ → ℕ} (hB : w151770 B) :
    w213915 fun n => 9 * B n * (B n).factorial := by
  intro n d F _ _ _ x h0 h1
  have h2 := hB n F x h0 h1
  have h3 := h (B n) F
  linarith

end w439130.w906888
