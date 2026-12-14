import Mathlib
import P.M23467

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace w955610
open MvPolynomial E291425

noncomputable section

def w649712 (a b : ℕ) : Set ℕ := {n | ∃ j : ℕ, n = a + b * j}

def w550764 {ι : Type} (p : ℕ → ι → w687479) (s : Set ℕ) : Ideal (MvPolynomial ι w687479) :=
  ⨅ n ∈ s, ⨅ c : w687479, RingHom.ker (eval (c • p n))

def w161862 {ι : Type} (p : ℕ → ι → w687479) (a b : ℕ) : Prop :=
  0 < b ∧ ∀ a' b' : ℕ, 0 < b' → w550764 p (w649712 (a + b * a') (b * b')) = w550764 p (w649712 a b)

def w021348 {N d : ℕ} (f : w201436 N d) (v : Fin (N + 1) → w687479) : Fin (N + 1) → w687479 := fun i => eval v (f.F i)

structure w820808 {N : ℕ} (𝔭 : Ideal (MvPolynomial (Fin (N + 1)) w687479))
    (g : (Fin (N + 1) → w687479) → Fin (N + 1) → w687479) where
  S : w911996 w687479
  pr : (S.ι → w687479) → Fin (N + 1) → w687479
  lift : ∀ v : Fin (N + 1) → w687479, (∀ A ∈ 𝔭, eval v A = 0) → ∃ z, S.w662836 z ∧ ∃ c : w687479, c ≠ 0 ∧ pr z = c • v
  comm : ∀ z, S.w662836 z → ∃ c : w687479, c ≠ 0 ∧ pr (S.v987712 z) = c • g (pr z)
  pull : ∀ (m : ℕ) (A : MvPolynomial (Fin (N + 1)) w687479), A.IsHomogeneous m → A ∉ 𝔭 → ∃ (m' : ℕ) (P : S.R),
    P.IsHomogeneous m' ∧ P ∉ S.I ∧ ∀ z, S.w662836 z → eval (pr z) A = 0 → eval z P = 0
  push : ∀ (m : ℕ) (P : S.R), P.IsHomogeneous m → P ∉ S.I → ∃ (m' : ℕ) (A : MvPolynomial (Fin (N + 1)) w687479),
    A.IsHomogeneous m' ∧ A ∉ 𝔭 ∧ ∀ z, S.w662836 z → eval z P = 0 → eval (pr z) A = 0

end
end w955610
