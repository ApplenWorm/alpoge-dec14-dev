import P.M65233
import P.M01788

namespace w595962

open Matrix

def w067386 {g : ℕ} (H : ℕ) (R : List (List ℤ)) (Λ : AddSubgroup (Fin g → ℂ)) : Prop :=
  ∃ Ω N : Matrix (Fin g) (Fin g) ℂ, w242173.K.w421579 Ω ∧ N.det ≠ 0 ∧ (∀ z, N *ᵥ z ∈ Λ → z ∈ v610481 Ω) ∧
    (∀ z ∈ v610481 Ω, H.factorial • N *ᵥ z ∈ Λ) ∧ w450381 H Ω ∧ w893818 R Ω

def w464018 : Prop := ∃ (H : ℕ → ℕ) (R : ℕ → List (List ℤ)), Computable H ∧ Computable R ∧
  ∀ n, w668437 n (w067386 (H n) (R n))

def w352187 : Prop := w313156.w547078 → w464018 ∧ w386301

end w595962
