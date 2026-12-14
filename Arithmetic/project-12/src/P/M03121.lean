import P.M53959
import P.M29179

noncomputable section
namespace w439130.w559789.Field
open Classical MvPolynomial w439130.w469703 w439130.w057554 w439130.w559789.w451509 IntermediateField NumberField Height Module
open IsDedekindDomain w208215

section w771794
def w302033 (e : ℕ → ℕ) (C : ℕ → ℕ → ℕ) : Prop :=
  ∀ g n : ℕ, n ≤ g → ∀ (F : Type) [Field F] [NumberField F] (x : Fin n → F),
    (∃ H : MvPolynomial (Fin n) ℤ, H ≠ 0 ∧ v992012 (e g) H ∧ aeval x H = 0) ∨
    logHeight (Fin.cons 1 x : Fin (n + 1) → F) ≤ (1 + 1 / (g + 1) : ℝ) *
      (∑ᶠ (w : FinitePlace F) (_ : w (1 + ∑ i, x i) ≠ 1 ∨ ∃ i, w (x i) ≠ 1),
        Real.log (Ideal.absNorm w.maximalIdeal.asIdeal)) + C g (finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|)
def ht {F : Type} [Field F] [NumberField F] (x : F) : ℝ := logHeight₁ x / finrank ℚ F
def v655071 {F : Type} [Field F] [NumberField F] (P : HeightOneSpectrum (𝓞 F) → Prop) : ℝ :=
  ∑ᶠ (v : HeightOneSpectrum (𝓞 F)) (_ : P v), Real.log (Ideal.absNorm v.asIdeal)
def w295008 (A : ℕ → ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ f : Polynomial ℤ, (f.map (Int.castRingHom ℚ)).Separable → ∀ H d n : ℕ, (∀ i, |f.coeff i| ≤ (H : ℤ)) →
    ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d → ∀ x : F,
      Polynomial.aeval x (f.map (Int.castRingHom ℚ)) ≠ 0 →
      (((f.map (Int.castRingHom ℚ)).natDegree : ℝ) - 1 - 1 / ((n : ℝ) + 1)) * ht x ≤
        (v655071 fun v : HeightOneSpectrum (𝓞 F) => 1 < v.valuation F x ∨
          v.valuation F (Polynomial.aeval x (f.map (Int.castRingHom ℚ))) < 1) / finrank ℚ F +
        (A f.natDegree H d n : ℝ) * (1 + Real.log |(discr F : ℝ)|)
def w583472 : Prop := ∀ (F M : Type) [Field F] [NumberField F] [Field M] [NumberField M] (i : F →+* M) (x : F),
  ht (i x) = ht x
def w342707 (G : ℕ → ℕ) : Prop := ∀ (m : ℕ) (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E],
  finrank ℚ F * finrank ℚ E ≤ m → ∃ (M : Type) (_ : Field M) (_ : NumberField M) (_ : F →+* M) (_ : E →+* M),
    w769429 m (G m * (1 + Real.log |(discr F : ℝ)| + Real.log |(discr E : ℝ)|)) M
end w771794

def w611714 {F : Type} [Field F] [NumberField F] (s : Fin 4 → F) : ℝ := v655071 fun v : HeightOneSpectrum (𝓞 F) =>
  ∃ i j, (∀ k, v.valuation F (s k) ≤ v.valuation F (s j)) ∧ v.valuation F (s i / s j) < 1 ∧
    WithZero.exp (-7 : ℤ) < v.valuation F (s i / s j)
def bound (k n d : ℕ) (G G' : ℕ → ℕ) (A : ℕ → ℕ → ℕ → ℕ → ℕ) : ℕ :=
  5 * k + d * (2 * v258725 n * ((Finset.range (6 * n ^ 2 + 1) ×ˢ Finset.range (d * w771071 G n + 1)).sup fun p =>
    A p.1 (w123713 n) p.2 (2 * v258725 n)) * (1 + G' (d * w771071 G n) * (1 + w771071 G n)) + (w771071 G n + w354734 n) ^ 7)
def v534810 (e : ℕ → ℕ) (C : ℕ → ℕ → ℕ) (G G' : ℕ → ℕ) (A : ℕ → ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (s : Fin 4 → F), v774258 s →
    (w619517 fun i => algebraMap F (AlgebraicClosure F) (s i)) ∨ logHeight s ≤ (2 * v258725 ((e 3 + 3) ^ 3) : ℕ) * w611714 s +
      bound (C 3 (finrank ℚ F)) ((e 3 + 3) ^ 3) (finrank ℚ F) G G' A * (1 + Real.log |(discr F : ℝ)|)

section
variable (n : ℕ) (Ψ : MvPolynomial (Fin 2) ℤ) (c : Fin 4 → Fin 3 → ℤ) (f : Polynomial ℤ) {k : Type} [Field k]
structure Frame (s : Fin 4 → k) (b x y : k) : Prop where
  size : v992012 n Ψ ∧ ∀ i j, (c i j).natAbs ≤ 2 ^ n
  w403806 : Irreducible (map (Int.castRingHom ℚ) Ψ)
  inf : (top Ψ).natDegree = Ψ.totalDegree ∧ (top Ψ).Separable ∧ ∀ i, IsCoprime (top Ψ) (v957874 c 0 1 Polynomial.X i)
  sum : ∀ j, ∑ i, c i j = 0
  w069986 : ∀ v : Fin 4 → ℤ, ∑ i, v i = 0 → ∃ z x y, v = v957874 c z x y
  point : v774258 s ∧ (∀ i, s i = b * v957874 c 1 x y i) ∧ aeval ![x, y] Ψ = 0
def v721114 : Prop := (f.map (Int.castRingHom ℚ)).Separable ∧ f.natDegree ≤ 6 * n ^ 2 ∧ ∀ i, |f.coeff i| ≤ w123713 n
variable (Φ : MvPolynomial (Fin 2) k) (Q : k → Prop)
def v665085 : Prop := ∀ x y : k, eval ![x, y] Φ = 0 → (eval ![x, y] (pderiv 1 Φ) = 0 ∨ ∃ i, v957874 c 1 x y i = 0) →
  Polynomial.aeval x f = 0
structure v932501 (L : Type) [Field L] [Algebra k L] (x y : L) : Prop where
  w403806 : Irreducible Φ ∧ Φ.totalDegree ≤ n
  inf : ∀ t : Polynomial k, t = aeval ![1, Polynomial.X] (homogeneousComponent Φ.totalDegree Φ) →
    t.natDegree = Φ.totalDegree ∧ t.Separable ∧ ∀ i, IsCoprime t (v957874 c 0 1 Polynomial.X i)
  w069986 : ∀ v : Fin 4 → ℤ, ∑ i, v i = 0 → ∃ z x y, v = v957874 c z x y
  cover : v721114 n f ∧ v665085 c f Φ
  field : w030724 k L ∧ Transcendental k x ∧ k⟮x, y⟯ = ⊤ ∧ aeval ![x, y] Φ = 0 ∧ v774258 (v957874 c 1 x y)
def w133511 {L : Type} [Field L] [Algebra k L] (x y : L) : Prop := ∃ (T : Finset (Valuation L Γ))
  (cl : _ → Fin 4 × Fin 7), (∀ v, v ∈ T ↔ w877358 k v ∧ (∃ t, w875373 (v t) = 1) ∧ v (Polynomial.aeval x f) < 1) ∧
  (∀ v ∈ T, (cl v).2 = 0 ∨ w875373 (v (v957874 c 1 x y (cl v).1)) = (cl v).2) ∧
  ∑ v ∈ T, 84 / v490912 (cl v).2 + 168 * Φ.totalDegree < 84 * Φ.totalDegree * f.natDegree
def w112121 (P : MvPolynomial (Fin 2) k) : Prop := v364617 n k Q P ∧ ∃ r : Fin n → Polynomial k,
  (∀ j, v364617 n k Q (Polynomial.aeval (X 0) (r j))) ∧
    Φ ∣ P ^ n + ∑ j, Polynomial.aeval (X 0) (r j) * P ^ (j : ℕ) * (up f k ^ (2 * n ^ 2)) ^ (n - j)
def v692232 : Prop := ∃ (π g h A U : MvPolynomial (Fin 2) k) (r : Polynomial k)
    (E : Fin 4 → Fin 7 → Fin 7 → MvPolynomial (Fin 2) k),
  let F := up f k; let φ := F ^ (2 * n ^ 2); let Z := fun P => Φ ∣ P
  (∀ P ∈ [π, g, h], w112121 n f Φ Q P) ∧ (∀ i a j, w112121 n f Φ Q (E i a j)) ∧ v364617 n k Q A ∧ v364617 n k Q U ∧
  A.totalDegree + 2 * v258725 n < v258725 n * f.natDegree ∧ r.Monic ∧ v364617 n k Q (Polynomial.aeval (X 0) r) ∧
  Z (U * A - Polynomial.aeval (X 0) r) ∧ Z (π ^ n - F * g * φ ^ (n - 1)) ∧ Z (∑ i, ∑ a, E i a 0 - φ - F * h) ∧
  ∀ i a, (a ≠ 0 → Z (E i a 0 * v957874 c 1 (X 0) (X 1) i * φ - π * E i a 1 - F * E i a 2 * φ) ∧
      Z (E i a 0 * π ^ (a : ℕ) - (v957874 c 1 (X 0) (X 1) i * E i a 3 + F ^ 7 * E i a 4) * φ ^ (a : ℕ))) ∧
    Z ((E i a 0 * A - F ^ v258725 n * E i a 6) * φ ^ (v258725 n / v490912 a) - π ^ (v258725 n / v490912 a) * E i a 5)
def w015133 (P : MvPolynomial (Fin 2) k → Prop) : Prop := ∃ r ≤ n, ∃ Φ : Fin r → MvPolynomial (Fin 2) k,
  ∏ j, Φ j = map (Int.castRingHom k) Ψ ∧ ∀ j, P (Φ j)
end

def w461013 (P : ∀ {F : Type} [Field F] [NumberField F], ℕ → MvPolynomial (Fin 2) ℤ → (Fin 4 → Fin 3 → ℤ) →
    (Fin 4 → F) → F → F → Prop) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] n Ψ c (s : Fin 4 → F) b x y, Frame n Ψ c s b x y → P n Ψ c s x y

def w932892 : Prop := ∀ e C, w302033 e C → ∀ (F : Type) [Field F] [NumberField F] (s : Fin 4 → F), v774258 s →
  (∃ H : MvPolynomial (Fin 2) ℤ, H ≠ 0 ∧ v992012 (e 3) H ∧ aeval ![s 1 / s 0, s 2 / s 0] H = 0) ∨
    logHeight s ≤ 5 * w611714 s + 5 * C 3 (finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|) + finrank ℚ F * 20
def w065918 : Prop := ∀ (F : Type) [Field F] [NumberField F] m (H : MvPolynomial (Fin 2) ℤ) (s : Fin 4 → F), H ≠ 0 →
  v992012 m H → aeval ![s 1 / s 0, s 2 / s 0] H = 0 → v774258 s → ∃ Ψ c b x y, Frame ((m + 3) ^ 3) Ψ c s b x y
def v782116 : Prop := w461013 fun n Ψ c _ _ _ => ∃ f, v721114 n f ∧ v665085 c f (map (Int.castRingHom ℂ) Ψ)
def v265048 : Prop := w461013 fun n Ψ c _ _ _ => ∀ f, v721114 n f → v665085 c f (map (Int.castRingHom ℂ) Ψ) →
  w015133 n Ψ fun Φ : MvPolynomial (Fin 2) ℂ => ∃ (L : Type) (_ : Field L) (_ : Algebra ℂ L) (x y : L), v932501 n c f Φ L x y
def v028199 : Prop := ∀ n c f (Φ : MvPolynomial (Fin 2) ℂ) (L : Type) [Field L] [Algebra ℂ L] (x y : L),
  v932501 n c f Φ L x y → w133511 c f Φ x y ∨ w619517 fun i => algebraMap L (AlgebraicClosure L) (v957874 c 1 x y i)
def w806347 : Prop := ∀ n c f (Φ : MvPolynomial (Fin 2) ℂ) (L : Type) [Field L] [Algebra ℂ L] (x y : L),
  v932501 n c f Φ L x y → w133511 c f Φ x y → v692232 n c f Φ fun _ => True
def w733592 : Prop := w461013 fun {F} _ _ _ Ψ c s _ _ => ∀ (L : Type) [Field L] [CharZero L] (x y : L),
  Transcendental ℚ x → aeval ![x, y] Ψ = 0 → w619517 (v957874 c 1 x y) → w619517 fun i => algebraMap F (AlgebraicClosure F) (s i)
def v472481 : Prop := w461013 fun n Ψ c _ _ _ => ∀ G f, w830581 G → v721114 n f →
  (w015133 n Ψ fun Φ : MvPolynomial (Fin 2) ℂ => v692232 n c f Φ fun _ => True) →
  ∃ (E : Type) (_ : Field E) (_ : NumberField E), w769429 (w771071 G n) (w771071 G n) E ∧
    w015133 n Ψ fun Φ : MvPolynomial (Fin 2) E => v692232 n c f Φ fun q => logHeight₁ q ≤ w771071 G n
def v743419 : Prop := ∀ n c f (E M : Type) [Field E] [Field M] (i : E →+* M) Φ (Q : E → Prop) (Q' : M → Prop),
  (∀ q, Q q → Q' (i q)) → v692232 n c f Φ Q → v692232 n c f (map i Φ) Q'
def w766825 : Prop := ∀ (F M : Type) [Field F] [NumberField F] [Field M] [NumberField M] (i : F →+* M) (s : Fin 4 → F),
  (∀ k, s k ≠ 0) → w611714 (i ∘ s) / finrank ℚ M ≤ w611714 s / finrank ℚ F
def w777685 : Prop := w461013 fun {F} _ _ n _ c s x y => ∀ (J : ℕ) f Φ, v721114 n f → eval ![x, y] Φ = 0 →
  (v692232 n c f Φ fun q => ht q ≤ J) → Polynomial.aeval x f ≠ 0 → ht x ≤ (J + w354734 n) ^ 3 ∨
    v258725 n * (v655071 fun v : HeightOneSpectrum (𝓞 F) => 1 < v.valuation F x ∨
        v.valuation F (Polynomial.aeval x f) < 1) / finrank ℚ F + (v258725 n + 1) * ht x ≤
      v258725 n * w611714 s / finrank ℚ F + (J + w354734 n) ^ 6 + v258725 n * f.natDegree * ht x
def v687229 : Prop := w461013 fun {F} _ _ n _ _ s x _ => logHeight s ≤ logHeight₁ x + finrank ℚ F * (3 * n + 2) ∧
  ∀ f, v721114 n f → Polynomial.aeval x f = 0 → ht x ≤ w354734 n

def w625959 : Prop := w216952 → w040873 → w165290.w598138 → v028199
def w893810 : Prop := ∀ e C G G' A, w302033 e C → w295008 A → w830581 G → w342707 G' → w583472 → w932892 → w065918 →
  v782116 → v265048 → v028199 → w806347 → w733592 → v472481 → v743419 → w766825 → w777685 → v687229 → v534810 e C G G' A

end w439130.w559789.Field
