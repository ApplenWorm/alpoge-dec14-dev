import Mathlib
import P.M28223
import P.M38332
import P.M22590
import P.M14070
import P.M83831
import P.M15397

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace w211692.w849443

open w211692

noncomputable section

def w119097 {n k : ℕ} (p : Ideal (w840895 n k)) : Set (Fin n ⊕ Fin k) :=
  {w | ∀ a : w099071.w340002, (MvPolynomial.X w - MvPolynomial.C a : w840895 n k) ∉ p}

def w043532 {n k : ℕ} (p : Ideal (w840895 n k)) : Ideal (MvPolynomial (Fin n) w099071.w340002) :=
  p.comap (MvPolynomial.rename (R := w099071.w340002) (Sum.inl : Fin n → Fin n ⊕ Fin k))

def w675115 {k : ℕ} (a : Fin k → ℤ) : ℕ :=
  Finset.univ.sup fun j => (a j).natAbs

def w887763 {k : ℕ} (a a' : Fin k → ℤ) (j j' : Fin k) : ℤ :=
  a j * a' j' - a j' * a' j

def w825489 : Prop :=
  ∀ (n k : ℕ) (p : Ideal (w840895 n k)), w228761 p → ∀ v ∈ w119097 p, ∀ F : w840895 n k, F ∉ p →
    ∃ (w : Polynomial w099071.w340002) (G : Polynomial (Polynomial w099071.w340002)), w ≠ 0 ∧
      Polynomial.aeval (MvPolynomial.X v : w840895 n k) w -
          F * Polynomial.evalEval (MvPolynomial.X v) F
            (G.map (Polynomial.mapRingHom (algebraMap w099071.w340002 (w840895 n k)))) ∈ p

def w851296 : Prop :=
  ∀ (n k : ℕ) (p : Ideal (w840895 n k)), w228761 p → ∀ F : w840895 n k, F ∉ p →
    {P | P ∈ w245186 p ∧ MvPolynomial.aeval P F = 0}.Finite ∧
      ∀ P ∈ w245186 p, MvPolynomial.aeval P F = 0 → ∀ v, IsAlgebraic ℚ (P v)

def w270066 : Prop :=
  ∀ (k : ℕ) (θ : Fin k → ℝ) (Q : ℕ), 1 ≤ Q →
    ∃ (u : ℕ) (b : Fin k → ℤ), 1 ≤ u ∧ u ≤ Q ^ k ∧
      ∀ j : Fin k, |(u : ℝ) * θ j - (b j : ℝ)| < 1 / (Q : ℝ)

def w984777 : Prop :=
  ∀ u v : ℂ, IsAlgebraic ℚ u → IsAlgebraic ℚ v → w733392.v818239 (u * v) ≤ w733392.v818239 u + w733392.v818239 v

def w516508 : Prop :=
  ∀ u v : ℂ, IsAlgebraic ℚ u → IsAlgebraic ℚ v →
    w733392.v818239 (u + v) - Real.log 2 ≤ w733392.v818239 u + w733392.v818239 v

def w372765 : Prop :=
  ∀ (u : ℂ) (m : ℤ), IsAlgebraic ℚ u → w733392.v818239 (u ^ m) = |(m : ℝ)| * w733392.v818239 u

def w692867 : Prop :=
  ∀ u : ℂ, IsAlgebraic ℚ u → ∀ u' : ℂ, Polynomial.aeval u' (minpoly ℚ u) = 0 →
    Real.log ‖u'‖ ≤ ((minpoly ℚ u).natDegree : ℝ) * w733392.v818239 u

def w433652 : Prop :=
  ∀ f : Polynomial ℂ, f ≠ 0 → (∀ i : ℕ, IsAlgebraic ℚ (f.coeff i)) →
    ∀ α : ℂ, f.eval α = 0 →
      w733392.v818239 α ≤ (∑ i ∈ Finset.range (f.natDegree + 1), w733392.v818239 (f.coeff i)) +
        Real.log (f.natDegree : ℝ)

def w566453 : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ (e : ℕ) (R : Polynomial ℂ) (B : ℝ), R.natDegree ≤ e →
    (∀ a : ℕ, a ≤ e → IsAlgebraic ℚ (R.eval (a : ℂ)) ∧ w733392.v818239 (R.eval (a : ℂ)) ≤ B) →
      ∀ i : ℕ, IsAlgebraic ℚ (R.coeff i) ∧
        w733392.v818239 (R.coeff i) ≤ C * ((e : ℝ) + 1) ^ 2 * (B + Real.log ((e : ℝ) + 2))

def v019152 : Prop := w984777 ∧ w516508 ∧ w372765 ∧ w692867 ∧ w433652 ∧ w566453

def v998734 : Prop :=
  ∀ N : ℕ, 1 ≤ N → ∃ (m : ℕ) (Φ : Polynomial (Polynomial ℂ)), m ≤ N ^ 4 ∧ Φ.Monic ∧
    Φ.natDegree ≤ m ∧ (∀ i : ℕ, (Φ.coeff i).natDegree ≤ m) ∧
      ∀ x y : ℂ, Polynomial.evalEval x y Φ = 0 ↔ w099071.w528275 N x y

def v342601 : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ (N : ℕ) (x y : ℂ), w099071.w528275 N x y → IsAlgebraic ℚ x →
    w733392.v818239 y ≤ C * (w733392.v818239 x + Real.log (N : ℝ) + 1)

def w478572 : Prop :=
  ∀ (n k : ℕ) (p : Ideal (w840895 n k)), w228761 p → w488770 p →
    ∃ C : ℝ, 0 < C ∧ ∀ P ∈ w172572 p, ∀ (i i' : Fin n) (N : ℕ), w099071.v667774 N (w029248 P) i i' →
      ∃ v : Fin n, (v = i ∨ v = i') ∧ Sum.inl v ∈ w119097 p ∧
        w733392.v818239 (P (Sum.inl v)) ≤ C * (N : ℝ) ^ 40

def w836303 : Prop :=
  ∀ (n k : ℕ) (p : Ideal (w840895 n k)), w228761 p → ∀ v ∈ w119097 p,
    ∃ (C : ℝ) (E : Set (Fin n ⊕ Fin k → ℂ)), 0 < C ∧ E.Finite ∧
      ∀ P ∈ w172572 p, P ∉ E → ∀ w : Fin n ⊕ Fin k, w733392.v818239 (P w) ≤ C * (w733392.v818239 (P v) + 1)

def w678560 : Prop :=
  ∀ (G : Polynomial (Polynomial ℂ)) (δ : ℕ),
    (∀ i j : ℕ, IsAlgebraic ℚ ((G.coeff i).coeff j)) → (∀ i : ℕ, (G.coeff i).natDegree ≤ δ) →
      ∃ C : ℝ, ∀ φ y : ℂ, IsAlgebraic ℚ φ → Polynomial.evalEval φ y G = 0 →
        G.map (Polynomial.evalRingHom φ) ≠ 0 → w733392.v818239 y ≤ (δ : ℝ) * w733392.v818239 φ + C

def w005752 : Prop := v019152 → v998734 → v342601 → w478572 ∧ w836303 ∧ w678560

def v804937 : Prop :=
  ∀ α : ℂ, α ≠ 0 → IsAlgebraic ℚ α → (∀ m : ℕ, 0 < m → α ^ m ≠ 1) →
    1 / (50 * ((minpoly ℚ α).natDegree : ℝ) ^ 3) ≤ w733392.v818239 α

def v972529 : Prop :=
  ∀ (ζ : ℂ) (m d : ℕ), 0 < m → ζ ^ m = 1 → (minpoly ℚ ζ).natDegree ≤ d →
    orderOf ζ ≤ 2 * d ^ 2

def w323795 : Prop :=
  ∀ (n k : ℕ) (P : Fin n ⊕ Fin k → ℂ) (a : Fin k → ℤ) (H : ℝ) (Q : ℕ),
    (∀ j : Fin k, P (Sum.inr j) ≠ 0) → (∀ j : Fin k, IsAlgebraic ℚ (P (Sum.inr j))) →
      (∀ j : Fin k, w733392.v818239 (P (Sum.inr j)) ≤ H) → a ≠ 0 → w721536 a P = 1 → 1 ≤ Q →
        ∃ b : Fin k → ℤ, b ≠ 0 ∧ (∀ j, |b j| ≤ (Q : ℤ) ^ k) ∧ (∀ j, a j = 0 → b j = 0) ∧
          (∀ j, (a j).natAbs = w675115 a → b j ≠ 0) ∧
            w733392.v818239 (w721536 b P) ≤ (k : ℝ) * H / (Q : ℝ)

def w649542 : Prop :=
  ∀ (n k : ℕ) (P : Fin n ⊕ Fin k → ℂ) (a : Fin k → ℤ) (H : ℝ) (Q d : ℕ)
    (F : IntermediateField ℚ ℂ), FiniteDimensional ℚ F → Module.finrank ℚ F ≤ d →
      (∀ j : Fin k, P (Sum.inr j) ∈ F) → (∀ j : Fin k, P (Sum.inr j) ≠ 0) →
        (∀ j : Fin k, w733392.v818239 (P (Sum.inr j)) ≤ H) → a ≠ 0 → w721536 a P = 1 → 1 ≤ Q →
          50 * (k : ℝ) * H * (d : ℝ) ^ 3 < (Q : ℝ) →
            ∃ c : Fin k → ℤ, c ≠ 0 ∧ w721536 c P = 1 ∧
              (∀ j, |c j| ≤ 2 * (d : ℤ) ^ 2 * (Q : ℤ) ^ k) ∧ (∀ j, a j = 0 → c j = 0) ∧
                (∀ j, (a j).natAbs = w675115 a → c j ≠ 0)

def w345781 : Prop :=
  ∀ (n k : ℕ) (P : Fin n ⊕ Fin k → ℂ) (a a' : Fin k → ℤ), (∀ j : Fin k, P (Sum.inr j) ≠ 0) →
    LinearIndependent ℤ ![a, a'] → w721536 a P = 1 → w721536 a' P = 1 →
      ∃ (j j' : Fin k) (c c' : Fin k → ℤ), j ≠ j' ∧ w887763 a a' j j' ≠ 0 ∧
        (∀ l l' : Fin k, |w887763 a a' l l'| ≤ |w887763 a a' j j'|) ∧
          c j = w887763 a a' j j' ∧ c j' = 0 ∧ c' j = 0 ∧ c' j' = w887763 a a' j j' ∧
            (∀ l, |c l| ≤ |w887763 a a' j j'|) ∧ (∀ l, |c' l| ≤ |w887763 a a' j j'|) ∧
              w721536 c P = 1 ∧ w721536 c' P = 1

def w767820 : Prop :=
  ∀ (n k : ℕ) (P : Fin n ⊕ Fin k → ℂ) (a a' : Fin k → ℤ) (H : ℝ) (Q d : ℕ)
    (F : IntermediateField ℚ ℂ), FiniteDimensional ℚ F → Module.finrank ℚ F ≤ d →
      (∀ j : Fin k, P (Sum.inr j) ∈ F) → (∀ j : Fin k, P (Sum.inr j) ≠ 0) →
        (∀ j : Fin k, w733392.v818239 (P (Sum.inr j)) ≤ H) → LinearIndependent ℤ ![a, a'] →
          w721536 a P = 1 → w721536 a' P = 1 → 1 ≤ Q → 50 * (k : ℝ) * H * (d : ℝ) ^ 3 < (Q : ℝ) →
            ∃ (j j' : Fin k) (c c' : Fin k → ℤ), j ≠ j' ∧ c j ≠ 0 ∧ c j' = 0 ∧ c' j = 0 ∧
              c' j' ≠ 0 ∧ (∀ l, |c l| ≤ 2 * (d : ℤ) ^ 2 * (Q : ℤ) ^ k) ∧
                (∀ l, |c' l| ≤ 2 * (d : ℤ) ^ 2 * (Q : ℤ) ^ k) ∧ w721536 c P = 1 ∧ w721536 c' P = 1

def w784491 : Prop := v804937 → v972529 → w323795 → w345781 → w649542 ∧ w767820

def w734269 : Prop :=
  ∀ (n k : ℕ) (p : Ideal (w840895 n k)), w228761 p → (∃ i : Fin n, Sum.inl i ∈ w119097 p) →
    (w043532 p).IsPrime ∧ ringKrullDim (MvPolynomial (Fin n) w099071.w340002 ⧸ w043532 p) = 1

def w988419 : Prop :=
  ∀ (n k : ℕ) (p : Ideal (w840895 n k)), w488770 p → w099071.w248628 (w043532 p)

def w449814 : Prop :=
  ∀ (n k : ℕ) (p : Ideal (w840895 n k)), ∀ P ∈ w245186 p, w029248 P ∈ w099071.w687955 (w043532 p)

def w839953 : Prop :=
  ∀ (n k : ℕ) (p : Ideal (w840895 n k)), w228761 p → (∃ i : Fin n, Sum.inl i ∈ w119097 p) →
    ∀ x : Fin n → ℂ, {P | P ∈ w245186 p ∧ w029248 P = x}.Finite

def w297955 : Prop :=
  ∀ (n k : ℕ) (p : Ideal (w840895 n k)), w488770 p → (∀ i : Fin n, Sum.inl i ∉ w119097 p) → w759166 p = ∅

def w901002 : Prop :=
  w099071.w924622 → w734269 → w988419 → w449814 → w839953 → w297955 → w211692.w902096

def w633081 : Prop := w825489 → w734269

def w830651 : Prop := w270066 → w323795

def w445589 : Prop := v804937 → v972529 → w270066 → w345781 → w323795 ∧ w649542 ∧ w767820

def w180931 : Prop := w099071.w924622 → w825489 → w988419 → w839953 → w297955 → w211692.w902096

theorem w100923 : w449814 := by
  intro n k p P hP
  have hP' : ∀ F ∈ p, MvPolynomial.aeval P F = 0 := hP
  show ∀ F ∈ w043532 p, MvPolynomial.aeval (w029248 P) F = 0
  intro F hF
  have h := hP' _ (Ideal.mem_comap.mp hF)
  rw [MvPolynomial.aeval_rename] at h
  exact h

example : IsAlgClosed w099071.w340002 := inferInstance

theorem w450051 {k : ℕ} (a a' : Fin k → ℤ) (j j' : Fin k) :
    w887763 a a' j' j = - w887763 a a' j j' := by
  unfold w887763; ring

theorem w643847 {k : ℕ} (a : Fin k → ℤ) (j : Fin k) : (a j).natAbs ≤ w675115 a :=
  Finset.le_sup (f := fun j => (a j).natAbs) (Finset.mem_univ j)

theorem w448410 {n k : ℕ} (p : Ideal (w840895 n k)) (hp : w228761 p) : (w043532 p).IsPrime := by
  have : p.IsPrime := hp.1
  unfold w043532
  exact Ideal.comap_isPrime _ _

theorem w478916 (θ : Fin 0 → ℝ) (Q : ℕ) :
    ∃ (u : ℕ) (b : Fin 0 → ℤ), 1 ≤ u ∧ u ≤ Q ^ 0 ∧
      ∀ j : Fin 0, |(u : ℝ) * θ j - (b j : ℝ)| < 1 / (Q : ℝ) :=
  ⟨1, fun j => j.elim0, le_rfl, by rw [pow_zero], fun j => j.elim0⟩

theorem w547281 (h : w901002) (hc : w633081) : w180931 :=
  fun w323015 w364377 w790653 hF hC => h w323015 (hc w364377) w790653 w100923 hF hC

theorem w430444 (h : w784491) (h3 : w830651) : w445589 :=
  fun h1 h2 hD h4 => ⟨h3 hD, (h h1 h2 (h3 hD) h4).1, (h h1 h2 (h3 hD) h4).2⟩

end

end w211692.w849443
