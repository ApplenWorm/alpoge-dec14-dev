module
public import P.M25666

@[expose] public section

namespace w387988

open UpperHalfPlane

def w431735 (N : ℕ) (I : AddSubgroup ℂ) (f : ℍ → ℂ) : Prop :=
  ∃ (A : ℕ) (β : ℕ → ℂ), (∀ n, β n ∈ I) ∧ w935909 N A f β

def w470203 (S : Subring ℂ) (l : ℕ) : AddSubgroup ℂ where
  carrier := {x | ∃ c ∈ S, x = l * c}
  add_mem' := by
    rintro _ _ ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩
    exact ⟨a + b, S.add_mem ha hb, by ring⟩
  zero_mem' := ⟨0, S.zero_mem, by simp⟩
  neg_mem' := by
    rintro _ ⟨a, ha, rfl⟩
    exact ⟨-a, S.neg_mem ha, by ring⟩

def w047692 {σ : Type*} (N : ℕ) (I : AddSubgroup ℂ) (P : ℍ → MvPolynomial σ ℂ) : Prop :=
  ∀ m, w431735 N I fun τ => (P τ).coeff m

noncomputable def w714274 (N A l r : ℕ) (c : ℕ → ℂ) (τ : ℍ) : ℂ :=
  (Function.Periodic.qParam N τ ^ A)⁻¹ * ∑' s, c (l * s + r) * Function.Periodic.qParam N τ ^ s

def w440630 {R : Type*} [CommRing R] (l : ℕ) (t : R) : Matrix (Fin l) (Fin l) R :=
  Matrix.of fun s i => if (s : ℕ) = i + 1 then 1 else if (s : ℕ) = 0 ∧ (i : ℕ) + 1 = l then t else 0

def w451496 {R : Type*} [CommRing R] (l : ℕ) (t : R) (g : Fin l → R) :
    Matrix (Fin l) (Fin l) R :=
  ∑ r, g r • w440630 l t ^ (r : ℕ)

noncomputable def w685021 (k : Fin 3) (p : ℕ) (v : Fin 2 → ZMod p) (τ : ℍ) : ℂ :=
  w258430 k p * w709496 k p v τ

end w387988
