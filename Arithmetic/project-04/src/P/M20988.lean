module
public import P.M63050
public import P.M01432

@[expose] public section
namespace w387988

open UpperHalfPlane

variable {σ : Type*} {N : ℕ} {S : Subring ℂ} {I : AddSubgroup ℂ} {P Q : ℍ → MvPolynomial σ ℂ}

private theorem w733846 :
    w047692 (σ := σ) N S.toAddSubgroup fun _ => 1 := by
  simpa using w341045 (σ := σ) (w431735.const (N := N) (I := S.toAddSubgroup) S.one_mem)

theorem w047692.mul (hN : 0 < N) (hI : ∀ x ∈ S, ∀ y ∈ I, x * y ∈ I)
    (hP : w047692 N S.toAddSubgroup P) (hQ : w047692 N I Q) :
    w047692 N I fun τ => P τ * Q τ := by
  classical
  intro m
  change w431735 N I fun τ => (P τ * Q τ).coeff m
  simp only [MvPolynomial.coeff_mul]
  exact w431735.v078602 _ fun x _ =>
    w431735.mul hN (fun a ha b hb => hI a ha b hb) (hP x.1) (hQ x.2)

theorem w047692.mul' (hN : 0 < N) (hI : ∀ x ∈ S, ∀ y ∈ I, x * y ∈ I)
    (hP : w047692 N I P) (hQ : w047692 N S.toAddSubgroup Q) :
    w047692 N I fun τ => P τ * Q τ := by
  rw [show (fun τ => P τ * Q τ) = fun τ => Q τ * P τ from funext fun τ => mul_comm _ _]
  exact hQ.mul hN hI hP


theorem w047692.pow (hN : 0 < N) (hP : w047692 N S.toAddSubgroup P) (n : ℕ) :
    w047692 N S.toAddSubgroup fun τ => P τ ^ n := by
  induction n with
  | zero => simpa using w733846 (σ := σ) (N := N) (S := S)
  | succ n ih =>
    simp only [pow_succ]
    exact ih.mul hN (fun a ha b hb => S.mul_mem ha hb) hP

theorem w047692.eval₂ (hN : 0 < N) {ι : Type*} (Φ : MvPolynomial ι ℤ)
    {h : ι → ℍ → MvPolynomial σ ℂ} (hh : ∀ i, w047692 N S.toAddSubgroup (h i)) :
    w047692 N S.toAddSubgroup fun τ =>
      MvPolynomial.eval₂ (Int.castRingHom (MvPolynomial σ ℂ)) (fun i => h i τ) Φ := by
  induction Φ using MvPolynomial.induction_on with
  | C a =>
    have key : (fun τ => MvPolynomial.eval₂ (Int.castRingHom (MvPolynomial σ ℂ)) (fun i => h i τ)
        (MvPolynomial.C a)) = fun _ => MvPolynomial.C ((a : ℤ) : ℂ) :=
      funext fun _ => by rw [MvPolynomial.eval₂_C]; simp
    rw [key]
    exact w341045 (w431735.const (intCast_mem S a))
  | add p q hp hq =>
    simp only [MvPolynomial.eval₂_add]
    exact hp.add hq
  | mul_X p i hp =>
    simp only [MvPolynomial.eval₂_mul, MvPolynomial.eval₂_X]
    exact hp.mul hN (fun a ha b hb => S.mul_mem ha hb) (hh i)

end w387988
