import Mathlib

noncomputable section

open MvPolynomial Matrix

namespace w439130.w705092.w151119.w438592.v647082.w424712

abbrev w560193 (n : ℕ) : Finset (Fin 3 →₀ ℕ) := Finset.univ.finsuppAntidiag n

def w858932 (δ : ℕ) : Finset (Fin 3 →₀ ℕ) := if 3 ≤ δ then w560193 (δ - 3) else ∅

abbrev w530066 (δ : ℕ) : Type := (Fin 3 × w858932 δ) ⊕ w560193 (δ - 2)

abbrev w819874 (δ : ℕ) : Type := w560193 (2 * δ - 4)

def w144928 (α μ : Fin 3 →₀ ℕ) : Fin 3 := if α 0 < μ 0 then 0 else if α 1 < μ 1 then 1 else 2

variable {R : Type*} [CommRing R]

def w637940 (n : ℕ) (α : Fin 3 →₀ ℕ) (F : MvPolynomial (Fin 3) R) (j : Fin 3) :
    MvPolynomial (Fin 3) R :=
  ∑ μ ∈ w560193 n,
    if w144928 α μ = j then monomial (μ - Finsupp.single j (α j + 1)) (F.coeff μ) else 0

def w326265 (n : ℕ) (α : Fin 3 →₀ ℕ) (F : Fin 3 → MvPolynomial (Fin 3) R) :
    Matrix (Fin 3) (Fin 3) (MvPolynomial (Fin 3) R) :=
  Matrix.of fun i j => w637940 n α (F i) j

def w678364 (δ : ℕ) (G : MvPolynomial (Fin 3) R) : w530066 δ → MvPolynomial (Fin 3) R
  | .inl (i, β) => monomial β.1 1 * pderiv i G
  | .inr α => (w326265 (δ - 1) α.1 fun i => pderiv i G).det

def w947286 (δ : ℕ) (G : MvPolynomial (Fin 3) R) : Matrix (w530066 δ) (w819874 δ) R :=
  Matrix.of fun r γ => (w678364 δ G r).coeff γ.1

theorem w570022 (n : ℕ) : (w560193 n).card = (n + 2).choose 2 := by
  rw [Finset.card_finsuppAntidiag_nat_eq_choose, Finset.card_univ, Fintype.card_fin,
    show 3 + n - 1 = n + 2 by omega, Nat.choose_symm_add]

theorem w997858 (δ : ℕ) :
    (w858932 δ).card = if 3 ≤ δ then (δ - 1).choose 2 else 0 := by
  unfold w858932
  split_ifs with h
  · rw [w570022, show δ - 3 + 2 = δ - 1 by omega]
  · rfl

theorem w620575 (δ : ℕ) : Fintype.card (w530066 δ) = Fintype.card (w819874 δ) := by
  rw [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_coe, Fintype.card_coe,
    Fintype.card_coe, w997858, w570022, w570022]
  rcases Nat.lt_or_ge δ 3 with h | h
  · simp only [show ¬ 3 ≤ δ by omega, ↓reduceIte, show δ - 2 = 0 by omega,
      show 2 * δ - 4 = 0 by omega, mul_zero, zero_add]
  · obtain ⟨k, rfl⟩ : ∃ k, δ = k + 3 := ⟨δ - 3, by omega⟩
    simp only [h, ↓reduceIte]
    rw [show k + 3 - 1 = k + 2 by omega, show k + 3 - 2 + 2 = k + 3 by omega,
      show 2 * (k + 3) - 4 + 2 = 2 * k + 4 by omega]
    have key : ∀ a : ℕ, ((a.choose 2 : ℕ) : ℚ) = a * (a - 1) / 2 := fun a => Nat.cast_choose_two ℚ a
    have : ((3 * (k + 2).choose 2 + (k + 3).choose 2 : ℕ) : ℚ) = ((2 * k + 4).choose 2 : ℕ) := by
      push_cast; rw [key, key, key]; push_cast; ring
    exact_mod_cast this

def w931047 (δ : ℕ) : w819874 δ ≃ w530066 δ := (Fintype.equivOfCardEq (w620575 δ)).symm

def w383514 (δ : ℕ) (G : MvPolynomial (Fin 3) R) : Matrix (w819874 δ) (w819874 δ) R :=
  (w947286 δ G).submatrix (w931047 δ) id

def w688034 (δ : ℕ) : MvPolynomial (Fin 3) (MvPolynomial (Fin 3 →₀ ℕ) ℤ) :=
  ∑ μ ∈ w560193 δ, monomial μ (X μ)

def w376779 (δ : ℕ) : MvPolynomial (Fin 3 →₀ ℕ) ℤ :=
  (w383514 δ (w688034 δ)).det

end w439130.w705092.w151119.w438592.v647082.w424712
