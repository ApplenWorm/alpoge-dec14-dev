module
public import P.M74252

@[expose] public section

noncomputable section

namespace w439130.w611278

open MvPolynomial

private theorem w555546 {g M : ℕ} (hM : 0 < M)
    (hfin : w933141 g M) (w354342 : w840056 g M)
    (huniq : w574196 g) (w119982 : w804849 g M)
    (R : MvPolynomial (w935068 g M ⊕ w935068 g M) ℂ) :
    (∀ (τ : Matrix (Fin g) (Fin g) ℂ) (z : Fin g → ℂ), w137641 τ →
      eval (w644496 M τ z) R = 0) ↔ ∀ A v, w855833 R A v = 0 := by
  constructor
  · intro h A v
    have hc := huniq (M ^ 2) (fun w294945 => w855833 R w294945.1 w294945.2) (pow_pos hM 2) ?_ ?_
    · exact congrFun hc (A, v)
    · rintro ⟨A', v'⟩ w713276
      have hne' : ∑ m ∈ R.support, R.coeff m * w992656 m A' v' ≠ 0 := w713276
      obtain ⟨m, -, hm⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne'
      exact (w119982 hfin hM m A' v').2 (right_ne_zero_of_mul hm)
    · intro τ z hτ
      have hs := w354342 hM R τ z hτ
      rw [h τ z hτ] at hs
      exact hs
  · intro h τ z hτ
    obtain ⟨-, hs⟩ := w354342 hM R τ z hτ
    have h0 : HasSum (fun w294945 : Matrix (Fin g) (Fin g) ℚ × (Fin g → ℚ) =>
        w855833 R w294945.1 w294945.2 * w329949 w294945.1 w294945.2 τ z) 0 := by
      simp [h]
    exact hs.unique h0

theorem w394652 : w358371 := by
  intro g M hM hcomp hfin w354342 huniq w119982 w639332 htc φ k hk hφ σ hσ P w998271
  have key := fun R => w555546 hM hfin w354342 huniq w119982 R
  calc P ∈ w211493 g M
      ↔ ∀ d e A v, w855833 (w508611 d e P) A v = 0 := by
        rw [hcomp]
        exact forall₂_congr fun d e => key _
    _ ↔ ∀ d e A v, w855833 (w508611 d e
          (w256730 σ (w566588 M k) (P.map (φ : ℂ →+* ℂ)))) A v = 0 := by
        refine forall₄_congr fun d e A v => ?_
        rw [htc, w639332 φ k hk hφ σ hσ, map_eq_zero_iff φ φ.injective]
    _ ↔ w256730 σ (w566588 M k) (P.map (φ : ℂ →+* ℂ)) ∈ w211493 g M := by
        rw [hcomp]
        exact (forall₂_congr fun d e => key _).symm

end w439130.w611278

end
