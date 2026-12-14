import Mathlib
import P.M28223
import P.M38332

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace w211692

noncomputable section

def w455328 {n : ℕ} (q : Ideal (MvPolynomial (Fin n) ℂ)) : ℕ :=
  (Algebra.trdeg ℂ (MvPolynomial (Fin n) ℂ ⧸ q)).toNat

def w497635 {n : ℕ} (Y : Set (Fin n → ℂ)) (r : ℕ) : Prop :=
  ∃ T : Finset (Fin n), T.card ≤ r ∧ ∀ i : Fin n,
    (∃ c : ℂ, w099071.w974330 c ∧ ∀ x ∈ Y, x i = c) ∨
      ∃ a ∈ T, ∃ N : ℕ, ∀ x ∈ Y, w099071.w528275 N (x a) (x i)

def w316019 {n : ℕ} (q : Ideal (MvPolynomial (Fin n) ℂ)) : ℤ :=
  ((sInf {r : ℕ | w497635 (w099071.w687955 q) r} : ℕ) : ℤ) - (w455328 q : ℤ)

def w478872 (z : ℂ) : ℂ := if h : 0 < z.im then w099071.w796585 ⟨z, h⟩ else 0

def w289926 {n : ℕ} (z : Fin n → ℂ) : Fin n → ℂ := fun i => w478872 (z i)

def w122918 {n : ℕ} (w413139 : Finset (MvPolynomial (Fin n) ℂ)) : Set (Fin n → ℂ) :=
  {y | ∀ F ∈ w413139, MvPolynomial.eval y F = 0}

def w046545 {n : ℕ} (w413139 : Finset (MvPolynomial (Fin n) ℂ)) (a : Fin n → Fin n) (w145145 : Finset (Fin n))
    (g : Fin n → Matrix (Fin 2) (Fin 2) ℝ) (z : Fin n → ℂ) : Prop :=
  w289926 z ∈ w122918 w413139 ∧ ∀ i : Fin n,
    |(z i).re| ≤ 1 / 2 ∧ 1 ≤ ‖z i‖ ∧ 0 < (z i).im ∧ 0 < (g i).det ∧
      ((g i 0 0 : ℝ) : ℂ) * z (a i) + ((g i 0 1 : ℝ) : ℂ) =
        z i * (((g i 1 0 : ℝ) : ℂ) * z (a i) + ((g i 1 1 : ℝ) : ℂ)) ∧
      (i ∈ w145145 → a i = i ∧ g i 1 0 ≠ 0)

def w676963 {n : ℕ} (w413139 : Finset (MvPolynomial (Fin n) ℂ)) (a : Fin n → Fin n) (w145145 : Finset (Fin n))
    (p : Fin n → ℂ) : Prop :=
  ∃ (g : ℂ → Fin n → Matrix (Fin 2) (Fin 2) ℂ) (z : ℂ → Fin n → ℂ),
    (∀ (i : Fin n) (r s : Fin 2), AnalyticOnNhd ℂ (fun w => g w i r s) (Metric.ball 0 2)) ∧
    (∀ i : Fin n, AnalyticOnNhd ℂ (fun w => z w i) (Metric.ball 0 2)) ∧
    z 0 = p ∧ (∃ w ∈ Metric.ball (0 : ℂ) 2, z w ≠ z 0) ∧
    (∀ w ∈ Metric.ball (0 : ℂ) 2, w289926 (z w) ∈ w122918 w413139 ∧ ∀ i : Fin n,
      0 < (z w i).im ∧ (g w i).det ≠ 0 ∧
        g w i 0 0 * z w (a i) + g w i 0 1 = z w i * (g w i 1 0 * z w (a i) + g w i 1 1) ∧
        (i ∈ w145145 → g w i 1 0 ≠ 0)) ∧
    ∀ (i i' : Fin n) (r s r' s' : Fin 2), ∃ H : MvPolynomial (Fin 2) ℂ, H ≠ 0 ∧
      ∀ w ∈ Metric.ball (0 : ℂ) 2, MvPolynomial.eval ![g w i r s, g w i' r' s'] H = 0

def w147117 : Prop :=
  ∀ (n : ℕ) (w413139 : Finset (MvPolynomial (Fin n) ℂ)) (a : Fin n → Fin n) (w145145 : Finset (Fin n)),
    (∀ i, a (a i) = a i) → (∀ i, a i ∈ w145145 → i ∈ w145145) → ∀ ε : ℝ, 0 < ε →
    ∃ c : ℝ, ∀ T : ℝ, 1 ≤ T → ∀ (N : Fin n → ℕ) (w421579 : Finset (Fin n → ℂ)),
      (∀ z ∈ w421579, ∃ g : Fin n → Matrix (Fin 2) (Fin 2) ℝ,
        (∀ (i : Fin n) (r s : Fin 2), (∃ m : ℤ, g i r s = m) ∧ |g i r s| ≤ T) ∧
          (∀ i, (g i).det = N i) ∧ w046545 w413139 a w145145 g z) →
      c * T ^ ε < (w421579.card : ℝ) → ∃ p ∈ w421579, w676963 w413139 a w145145 p

def w413159 : Prop :=
  ∀ (A : ℝ) (B : ℕ), 1 ≤ A → w733392.w386165 A B →
    ∀ (n : ℕ) (p : Ideal (MvPolynomial (Fin n) ℂ)), p.IsPrime → ∀ e : ℤ,
      ∃ Qs : Finset (Ideal (MvPolynomial (Fin n) ℂ)),
        (∀ q ∈ Qs, q.IsPrime ∧ p ≤ q ∧ w316019 q < e) ∧
          ∀ q : Ideal (MvPolynomial (Fin n) ℂ), q.IsPrime → p ≤ q → w316019 q < e →
            ∃ q' ∈ Qs, q' ≤ q

def w797695 : Prop :=
  ∀ (A : ℝ) (B : ℕ), 1 ≤ A → w733392.w386165 A B →
    ∀ (n : ℕ) (p : Ideal (MvPolynomial (Fin n) ℂ)), p.IsPrime →
      {q : Ideal (MvPolynomial (Fin n) ℂ) | q.IsPrime ∧ p ≤ q ∧
        ∀ q' : Ideal (MvPolynomial (Fin n) ℂ), q'.IsPrime → p ≤ q' → q' < q →
          w316019 q < w316019 q'}.Finite

def w925767 : Prop :=
  ∀ (A : ℝ) (B : ℕ), 1 ≤ A → w733392.w386165 A B →
    ∀ (n : ℕ) (p : Ideal (MvPolynomial (Fin n) ℂ)), p.IsPrime →
      ∃ Qs : Finset (Ideal (MvPolynomial (Fin n) ℂ)),
        (∀ q ∈ Qs, q.IsPrime ∧ p ≤ q ∧ w316019 q ≤ 0) ∧
          ∀ x ∈ w099071.w687955 p, (∀ i : Fin n, w099071.w974330 (x i)) → ∃ q ∈ Qs, x ∈ w099071.w687955 q

def v857391 (C : Type) {F : Type} [Field C] [Field F] [Algebra C F] (s : Set F) : ℕ∞ :=
  (AlgebraicIndependent.matroid C F).eRk s

def w178212 {ι F : Type} [Field F] (Q R : ι → F) (i : ι) : F :=
  1728 * Q i ^ 3 / (Q i ^ 3 - R i ^ 2)

def w578116 : Prop :=
  ∀ (C F : Type) [Field C] [Field F] [Algebra C F] [IsAlgClosed C] [CharZero C]
    (D : Derivation C F F), (∀ f : F, D f = 0 → ∃ c : C, algebraMap C F c = f) →
    ∀ (ι : Type) [Fintype ι] [Nonempty ι] (t P Q R : ι → F),
      (∀ i, D (t i) ≠ 0) → (∀ i, Q i ^ 3 ≠ R i ^ 2) →
      (∀ i, D (P i) = D (t i) * (P i ^ 2 - Q i) ∧ D (Q i) = D (t i) * (4 * (P i * Q i - R i)) ∧
        D (R i) = D (t i) * (6 * (P i * R i - Q i ^ 2))) →
      (Fintype.card ι : ℕ∞) + 1 ≤ v857391 C (Set.range t) + v857391 C (Set.range (w178212 Q R)) ∨
        ∃ i k : ι, i ≠ k ∧ v857391 C {t i, t k} ≤ 1 ∧ v857391 C {w178212 Q R i, w178212 Q R k} ≤ 1

end

end w211692
