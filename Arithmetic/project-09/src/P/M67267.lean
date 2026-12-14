import P.M06603

noncomputable section
namespace w439130.v861911.w428741
open NumberField Height MvPolynomial Module

def w177551 (r n : ℕ) : ℕ := ((r + 1) * n) ^ r

def w036954 (r n : ℕ) : ℕ := (r + 1) * n * w177551 r n

def w110606 (r n : ℕ) : ℕ := (w036954 r n + 1) ^ r

def w492694 (n : ℕ) : ℕ := n * (n + 1) ^ n

def w086699 (r n : ℕ) : ℕ :=
  w110606 r n ^ w110606 r n * ((n + 1) ^ r * w492694 n) ^ (r * w177551 r n * w110606 r n)

def w664125 (r n : ℕ) : ℕ := n * r * w177551 r n * w110606 r n

def w062603 {F : Type} [Field F] {r : ℕ} (f : Fin r → MvPolynomial (Fin r) F) (j : Fin r) (D M : ℕ) :
    Matrix (Fin r → Fin (M + 1)) ((Fin r → Fin (D + 1)) × Fin (D + 1)) F :=
  Matrix.of fun γ col => ((∏ i, f i ^ (col.1 i : ℕ)) * X j ^ (col.2 : ℕ)).coeff
    (Finsupp.equivFunOnFinite.symm fun i => (γ i : ℕ))

def w659361 {κ τ F : Type} [Field F] [DecidableEq τ] {r : ℕ} (c : κ → F) (s : τ) (e : Fin r ≃ {t // t ≠ s})
    (R : κ ⊕ τ → MvPolynomial (κ ⊕ τ) ℤ) (i : Fin r) : MvPolynomial (Fin r) F :=
  aeval (Sum.elim (fun k => C (c k)) fun t => if h : t = s then 1 else X (e.symm ⟨t, h⟩)) (R (.inr (e i).1))

def w720107 : Prop := ∀ (κ τ F : Type) [Fintype κ] [DecidableEq κ] [Fintype τ] [DecidableEq τ] [Field F]
  [NumberField F] (c : κ → F) (z : τ → F) (n : ℕ) (S : v750023 Sum.isLeft (Sum.elim c z) n) (s : τ),
  Fintype.card (κ ⊕ τ) ≤ n → z s = 1 → (c = 0 ∨ ∃ k, c k = 1) → (∀ t, Sum.inr t ∈ S.D ↔ t ≠ s) →
    logHeight z ≤ w724329 n * (logHeight c + finrank ℚ F)

def w147845 : Prop := w720107 → w428741

def w106730 : Prop := ∀ (κ τ F : Type) [Fintype κ] [DecidableEq κ] [Fintype τ] [DecidableEq τ] [Field F]
  (c : κ → F) (z : τ → F) (n : ℕ) (S : v750023 Sum.isLeft (Sum.elim c z) n) (s : τ) (r : ℕ) (e : Fin r ≃ {t // t ≠ s}),
  z s = 1 → (∀ t, Sum.inr t ∈ S.D ↔ t ≠ s) →
    (∀ i, eval (fun i => z (e i).1) (w659361 c s e S.R i) = 0) ∧
      (Matrix.of fun i j => eval (fun i => z (e i).1) (pderiv j (w659361 c s e S.R i))).det ≠ 0

def w395277 : Prop := ∀ (κ τ F : Type) [Fintype κ] [DecidableEq κ] [Fintype τ] [DecidableEq τ] [Field F]
  (c : κ → F) (z : τ → F) (n : ℕ) (S : v750023 Sum.isLeft (Sum.elim c z) n) (s : τ) (r : ℕ) (e : Fin r ≃ {t // t ≠ s}),
  (∀ t, Sum.inr t ∈ S.D ↔ t ≠ s) → ∀ i, (w659361 c s e S.R i).totalDegree ≤ n

def w839375 : Prop := ∀ (κ τ F : Type) [Fintype κ] [DecidableEq κ] [Fintype τ] [DecidableEq τ] [Field F]
  (c : κ → F) (z : τ → F) (n : ℕ) (S : v750023 Sum.isLeft (Sum.elim c z) n) (s : τ) (r : ℕ) (e : Fin r ≃ {t // t ≠ s})
  (v : AbsoluteValue F ℝ), Fintype.card (κ ⊕ τ) ≤ n → (∀ t, Sum.inr t ∈ S.D ↔ t ≠ s) → ∀ i γ,
    v ((w659361 c s e S.R i).coeff γ) ≤ w492694 n * max 1 (⨆ k, v (c k)) ^ n ∧
      (IsNonarchimedean v → v ((w659361 c s e S.R i).coeff γ) ≤ max 1 (⨆ k, v (c k)) ^ n)

def w675165 : Prop := ∀ r n : ℕ, 1 ≤ n →
  Fintype.card (Fin r → Fin (w036954 r n + 1)) < Fintype.card ((Fin r → Fin (w177551 r n + 1)) × Fin (w177551 r n + 1))

def w527292 : Prop := ∀ (F : Type) [Field F] (r n : ℕ) (f : Fin r → MvPolynomial (Fin r) F) (a : Fin r → F)
  (j : Fin r), 1 ≤ n → (∀ i, (f i).totalDegree ≤ n) → (∀ i, eval a (f i) = 0) →
  (Matrix.of fun i k => eval a (pderiv k (f i))).det ≠ 0 →
    ∃ p : Polynomial F, p ≠ 0 ∧ p.eval (a j) = 0 ∧ ∀ k, p.coeff k = 0 ∨
      ∃ (m : ℕ) (w581994 : Fin m → Fin r → Fin (w036954 r n + 1))
        (w270753 : Fin m → (Fin r → Fin (w177551 r n + 1)) × Fin (w177551 r n + 1)), m ≤ w110606 r n ∧
        (p.coeff k = ((w062603 f j (w177551 r n) (w036954 r n)).submatrix w581994 w270753).det ∨
          p.coeff k = -((w062603 f j (w177551 r n) (w036954 r n)).submatrix w581994 w270753).det)

def w127157 : Prop := w675165 → w382187 → w214474 → w527292

def w200804 : Prop := ∀ (F : Type) [Field F] (v : AbsoluteValue F ℝ) (r n : ℕ) (f : Fin r → MvPolynomial (Fin r) F)
  (j : Fin r) (A : ℝ), 1 ≤ A → (∀ i, (f i).totalDegree ≤ n) → (∀ i γ, v ((f i).coeff γ) ≤ A) → ∀ γ col,
    v (w062603 f j (w177551 r n) (w036954 r n) γ col) ≤ ((n + 1) ^ r * A) ^ (r * w177551 r n)

def w143052 : Prop := ∀ (F : Type) [Field F] (v : AbsoluteValue F ℝ) (r n : ℕ)
  (f : Fin r → MvPolynomial (Fin r) F) (j : Fin r) (A : ℝ), IsNonarchimedean v → 1 ≤ A → (∀ i γ, v ((f i).coeff γ) ≤ A) →
    ∀ γ col, v (w062603 f j (w177551 r n) (w036954 r n) γ col) ≤ A ^ (r * w177551 r n)

def w295462 : Prop := ∀ (F : Type) [Field F] (v : AbsoluteValue F ℝ) (m : ℕ) (M : Matrix (Fin m) (Fin m) F)
  (x : ℝ), IsNonarchimedean v → 1 ≤ x → (∀ i j, v (M i j) ≤ x) → v M.det ≤ x ^ m

def w701087 : Prop := ∀ (F : Type) [Field F] (v : AbsoluteValue F ℝ) (r n : ℕ) (f : Fin r → MvPolynomial (Fin r) F)
  (j : Fin r) (B : ℝ), 1 ≤ n → 1 ≤ B → (∀ i, (f i).totalDegree ≤ n) → (∀ i γ, v ((f i).coeff γ) ≤ w492694 n * B ^ n) →
  ∀ (m : ℕ) (w581994 : Fin m → Fin r → Fin (w036954 r n + 1))
    (w270753 : Fin m → (Fin r → Fin (w177551 r n + 1)) × Fin (w177551 r n + 1)), m ≤ w110606 r n →
    v ((w062603 f j (w177551 r n) (w036954 r n)).submatrix w581994 w270753).det ≤ w086699 r n * B ^ w664125 r n ∧
      (IsNonarchimedean v → (∀ i γ, v ((f i).coeff γ) ≤ B ^ n) →
        v ((w062603 f j (w177551 r n) (w036954 r n)).submatrix w581994 w270753).det ≤ B ^ w664125 r n)

def w317078 : Prop := w200804 → w143052 → w295462 → w701087

def w210951 : Prop := ∀ (F : Type) [Field F] [NumberField F] (p : Polynomial F) (a : F), p ≠ 0 → p.eval a = 0 →
  logHeight ![a, 1] ≤ logHeight (fun k : Fin (p.natDegree + 1) => p.coeff k) + finrank ℚ F * Real.log 2

def w362614 : Prop := ∀ (F : Type) [Field F] [NumberField F] (ι κ : Type) [Fintype ι] [Fintype κ] (u : ι → F)
  (b : κ → F) (A : ℝ) (E : ℕ), 1 ≤ A →
  (∀ v ∈ AdmissibleAbsValues.archAbsVal (K := F), ∀ k, v (u k) ≤ A * max 1 (⨆ i, v (b i)) ^ E) →
  (∀ v ∈ AdmissibleAbsValues.nonarchAbsVal (K := F), ∀ k, v (u k) ≤ max 1 (⨆ i, v (b i)) ^ E) →
    logHeight u ≤ finrank ℚ F * Real.log A + E * logHeight (Sum.elim (fun _ : Unit => (1 : F)) b)

def w448444 : Prop := ∀ (F : Type) [Field F] [NumberField F] (κ : Type) [Fintype κ] (b : κ → F),
  (b = 0 ∨ ∃ k, b k = 1) → logHeight (Sum.elim (fun _ : Unit => (1 : F)) b) = logHeight b

def w055092 : Prop := ∀ (F : Type) [Field F] [NumberField F] (τ : Type) [Fintype τ] (z : τ → F) (s : τ), z s = 1 →
  logHeight z ≤ ∑ t, logHeight ![z t, 1]

def w148550 : Prop := ∀ r n : ℕ, 1 ≤ n → r + 1 ≤ n →
  Real.log (w086699 r n) ≤ (w110606 r n * (r * (w036954 r n + 1)) + r * w177551 r n * w110606 r n * (2 * n * (n + 1)) : ℕ)

def w880499 : Prop := ∀ n r : ℕ, 1 ≤ n → r + 1 ≤ n →
  r * w664125 r n ≤ w724329 n ∧
    r * (w110606 r n * (r * (w036954 r n + 1)) + r * w177551 r n * w110606 r n * (2 * n * (n + 1)) + 1) ≤ w724329 n

def w681698 : Prop := w106730 → w395277 → w839375 → w527292 → w701087 → w210951 →
  w362614 → w448444 → w055092 → w148550 → w880499 → w720107

end w439130.v861911.w428741
