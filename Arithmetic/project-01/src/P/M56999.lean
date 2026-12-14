import P.M98206
import P.M05632
import P.M58490
import P.M06476
import P.M82723
import P.M71913

namespace w353565.H

open NumberField w217432 v790910 Matrix Complex
open w242173.K (V w529675 w421579 w385834 v159054 v749107 w502884 sym w443008)

def v692636 (Φ : ℕ → ℕ) : Prop := Computable Φ ∧ Monotone Φ ∧ ∀ n, n < Φ n

def w133511 {E ι : Type} [AddCommGroup E] [Module ℂ E] (U : Set E) (g : E → ι → ℂ) (C : ℕ) : Prop :=
  ∀ (k r : ℕ) (P : Fin r → MvPolynomial ι ℂ), (∀ a, (P a).IsHomogeneous k) →
    LinearIndependent ℂ (fun a (u : U) => MvPolynomial.eval (g u) (P a)) →
      r ≤ (C * (k + 1)) ^ Module.finrank ℂ E

def ext {E ι : Type} (F : E → ℂ) (g : E → ι → ℂ) (u : E) (o : Option ι) : ℂ := o.elim (F u) (g u)

section
variable {ν : Type} [Fintype ν] [DecidableEq ν]

structure w452652 (N : ℕ) (T : V ν →ₗ[ℝ] V ν) (Ω Ω' u : Matrix ν ν ℂ) : Prop where
  ne : N ≠ 0
  sym : ∀ a b, sym (T a) (T b) = sym a b
  w443008 : ∀ a, w443008 Ω' (T a) = u *ᵥ w443008 Ω a
  int : ∀ l, ∃ l', (N : ℝ) • T (w502884 l) = w502884 l'

def One (m : ℕ) (T : V ν →ₗ[ℝ] V ν) : Prop := ∀ l, ∃ l', T (w502884 l) = w502884 l + (m : ℝ) • w502884 l'

def v166931 (m : ℕ) (a : V ν) : Prop := m ≠ 0 ∧ ∃ l, (m : ℝ) • a = w502884 l

end

variable {L : w870640} [NumberField L]
variable {r : ℕ} (ω ω' : Fin r → L)
end w353565.H
