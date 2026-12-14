import Mathlib
import P.M28223
import P.M38332
import P.M83831

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace w810099

open NumberField MvPolynomial

noncomputable section

def w803459 {K σ : Type} [Field K] (F : MvPolynomial (Option σ) ℤ) (x y : Option σ → K) (i : Option σ) : K :=
  y i * aeval x (pderiv i F) / (y none * aeval x (pderiv none F))

def w796037 : Prop :=
  ∀ (k : Type) [Field k] [NumberField k] (l : k), l ≠ 0 → l ≠ 1 →
    ∀ (σ : Type) [Fintype σ] (F : MvPolynomial (Option σ) ℤ) (ε : ℝ), 0 < ε →
    ∃ (G : MvPolynomial σ ℤ) (A : ℝ) (B : ℕ), G ≠ 0 ∧
      ∀ (K : Type) [Field K] [NumberField K] [Algebra k K] (x y : Option σ → K),
        (∀ i, y i ^ 2 = x i * (x i - 1) * (x i - algebraMap k K l)) → aeval x F = 0 →
        y none * aeval x (pderiv none F) ≠ 0 → aeval (fun s => x (some s)) G ≠ 0 → ∀ i,
          w733392.v818239 (w803459 F x y i) ≤ ε * ∑ j, w733392.v818239 (x j) +
            A * (w733392.w280798 K + (Module.finrank ℚ K : ℝ) ^ B)

structure w574323 where
  l : ℂ
  L : PeriodPair
  alg : IsAlgebraic ℚ l
  w385314 : l ≠ 0
  w603843 : l ≠ 1
  g2 : L.g₂ = 4 / 3 * (l ^ 2 - l + 1)
  w731638 : L.g₃ = 4 / 27 * ((l + 1) * (l - 2) * (2 * l - 1))

variable (E : w574323)

def v617636 (z : ℂ) : ℂ := E.L.weierstrassP z + (1 + E.l) / 3

def v325544 (z : ℂ) : ℂ := E.L.derivWeierstrassP z / 2

def w044465 {n : ℕ} (z : Fin n → ℂ) : Fin (n + n) → ℂ := Fin.append (fun i => v617636 E (z i)) fun i => v325544 E (z i)

def w702576 {n : ℕ} (Y : Set (Fin (n + n) → ℂ)) (α : Fin n → ℂ) : Prop :=
  (∀ i, ∀ w ∈ E.L.lattice, α i * w ∈ E.L.lattice) ∧
    ∀ z : Fin n → ℂ, (∀ i, z i ∉ E.L.lattice) → w044465 E z ∈ Y → ∑ i, α i * z i ∈ E.L.lattice

def w437001 {n : ℕ} (Y : Set (Fin (n + n) → ℂ)) : ℕ :=
  Module.finrank ℂ (Submodule.span ℂ {α : Fin n → ℂ | w702576 E Y α})

def Sub (n : ℕ) (q : Ideal (MvPolynomial (Fin (n + n)) ℂ)) : Prop :=
  q.IsPrime ∧ ∀ i : Fin n, X (Fin.natAdd n i) ^ 2 -
    X (Fin.castAdd n i) * (X (Fin.castAdd n i) - 1) * (X (Fin.castAdd n i) - C E.l) ∈ q

def w316019 (n : ℕ) (q : Ideal (MvPolynomial (Fin (n + n)) ℂ)) : ℤ :=
  (n : ℤ) - (w437001 E (w099071.w687955 q) : ℤ) - (w211692.w455328 q : ℤ)

def w413159 : Prop :=
  w796037 → ∀ (E : w574323) (n : ℕ) (p : Ideal (MvPolynomial (Fin (n + n)) ℂ)), Sub E n p → ∀ e : ℤ,
    ∃ Qs : Finset (Ideal (MvPolynomial (Fin (n + n)) ℂ)),
      (∀ q ∈ Qs, Sub E n q ∧ p ≤ q ∧ w316019 E n q < e) ∧
        ∀ q, Sub E n q → p ≤ q → w316019 E n q < e → ∃ q' ∈ Qs, q' ≤ q

def w797695 : Prop :=
  w796037 → ∀ (E : w574323) (n : ℕ) (p : Ideal (MvPolynomial (Fin (n + n)) ℂ)), Sub E n p →
    {q | Sub E n q ∧ p ≤ q ∧ ∀ q', Sub E n q' → p ≤ q' → q' < q → w316019 E n q < w316019 E n q'}.Finite

def w752223 : Prop := ∀ l : ℂ, IsAlgebraic ℚ l → l ≠ 0 → l ≠ 1 → ∃ E : w574323, E.l = l

end

end w810099
