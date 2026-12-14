import Mathlib

namespace w439130.w705092.w541206.v476208.w438592.w157996.w065955

open MvPolynomial

variable {L A : Type} [Field L] [CommRing A] [Algebra L A]

private theorem w517825 (P : MvPolynomial (Fin 2) L) (p : Fin 2 → L) :
    ∃ G H : MvPolynomial (Fin 2) L, P = C (eval p P) + (X 0 - C (p 0)) * G + (X 1 - C (p 1)) * H := by
  induction P using MvPolynomial.induction_on with
  | C a => exact ⟨0, 0, by simp⟩
  | add P Q hP hQ =>
    obtain ⟨G₁, H₁, h₁⟩ := hP
    obtain ⟨G₂, H₂, h₂⟩ := hQ
    refine ⟨G₁ + G₂, H₁ + H₂, ?_⟩
    simp only [map_add]
    linear_combination h₁ + h₂
  | mul_X P i hP =>
    obtain ⟨G, H, h⟩ := hP
    fin_cases i
    · refine ⟨G * X 0 + C (eval p P), H * X 0, ?_⟩
      simp only [Fin.zero_eta, map_mul, eval_X]
      linear_combination (X 0 : MvPolynomial (Fin 2) L) * h
    · refine ⟨G * X 1, H * X 1 + C (eval p P), ?_⟩
      simp only [Fin.mk_one, map_mul, eval_X]
      linear_combination (X 1 : MvPolynomial (Fin 2) L) * h

private theorem w239090 (y z : A) (χ : A →ₐ[L] L) (P : MvPolynomial (Fin 2) L) :
    χ (aeval ![y, z] P) = eval ![χ y, χ z] P := by
  rw [MvPolynomial.comp_aeval_apply]
  have h : (fun i => χ (![y, z] i)) = ![χ y, χ z] := by
    ext i
    fin_cases i <;> rfl
  rw [h]
  rfl

theorem w581667 (y z : A) (F : MvPolynomial (Fin 2) L)
    (w441061 : ∀ G : MvPolynomial (Fin 2) L, aeval ![y, z] G = 0 → F ∣ G) (hF : aeval ![y, z] F = 0)
    (χ : A →ₐ[L] L) :
    eval ![χ y, χ z] (pderiv 1 F) ≠ 0 ↔ ∃ s ∈ (aeval (R := L) ![y, z]).range, χ s ≠ 0 ∧
      ∃ u ∈ (aeval (R := L) ![y, z]).range, s * (z - algebraMap L A (χ z)) = (y - algebraMap L A (χ y)) * u := by
  have w608906 : eval ![χ y, χ z] F = 0 := by rw [← w239090, hF, map_zero]
  constructor
  · intro hd
    obtain ⟨G, H, hGH⟩ := w517825 F ![χ y, χ z]
    have w197245 : eval ![χ y, χ z] (pderiv 1 F) = eval ![χ y, χ z] H := by
      rw [hGH]
      simp [Derivation.leibniz, pderiv_X]
    have h0 := congrArg (aeval (R := L) ![y, z]) hGH
    simp only [hF, w608906, map_add, map_mul, map_sub, aeval_X, aeval_C, map_zero, zero_add,
      Matrix.cons_val_zero, Matrix.cons_val_one] at h0
    refine ⟨aeval ![y, z] H, ⟨H, rfl⟩, ?_, -aeval ![y, z] G, ⟨-G, map_neg _ _⟩, ?_⟩
    · rw [w239090, ← w197245]
      exact hd
    · linear_combination -h0
  · rintro ⟨s, w048101, hs, u, w020529, w905690⟩ hd
    obtain ⟨S, hS⟩ := w048101
    obtain ⟨U, hU⟩ := w020529
    replace hS : aeval ![y, z] S = s := hS
    replace hU : aeval ![y, z] U = u := hU
    subst hS hU
    have hG : aeval ![y, z] (S * (X 1 - C (χ z)) - (X 0 - C (χ y)) * U) = 0 := by
      simp only [map_sub, map_mul, aeval_X, aeval_C, Matrix.cons_val_zero, Matrix.cons_val_one]
      linear_combination w905690
    obtain ⟨Q, hQ⟩ := w441061 _ hG
    have h1 := congrArg (fun P => eval ![χ y, χ z] (pderiv 1 P)) hQ
    simp only [Derivation.leibniz, map_sub, map_mul, map_add, smul_eq_mul, pderiv_X, pderiv_C,
      eval_X, eval_C, w608906, hd] at h1
    rw [w239090] at hs
    apply hs
    simpa using h1

end w439130.w705092.w541206.v476208.w438592.w157996.w065955
