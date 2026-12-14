import P.M15602
import P.M73731
import P.M40437
import P.M66836

section

noncomputable section
namespace w403962.w820376.w552837
open w439130
namespace w874400
open Polynomial w439130.V.w618655 w218345

theorem w335721 (D d : ℕ) (i : ℕ) :
    w424109 D 0 (3 * d + 2) ((v622635 (MvPolynomial.X : Fin d → MvPolynomial (Fin d) ℚ)).coeff
        i) := by
  set Q : MvPolynomial (Option (Fin d)) ℤ :=
    MvPolynomial.X none ^ d + ∑ j : Fin d, MvPolynomial.X (some j) * MvPolynomial.X none ^ (j : ℕ)
  have hQ : w439130.V.w618655.v992012 (3 * d + 2) Q := by
    refine w408800.v483322.w450958.w586498 (g := 2 * d + 1)
        (by omega) (w408800.v483322.w450958.w996726 (g := 2 * d)
      (w408800.v483322.w450958.w586498 (g := d * 1) (by omega) ?_)
      (w408800.v483322.w450958.w586498 (g := d + (Finset.univ : Finset (Fin d)).card)
          (by simp; omega)
        (w408800.v483322.w450958.w418337 _ _ fun j _ => ?_)))
    · exact w408800.v483322.w450958.w266155 (w408800.v483322.w450958.w721313 (σ :=
        Option (Fin d)) none) d
    · exact w408800.v483322.w450958.w586498 (g := 1 + (j : ℕ) * 1)
        (by have := j.2; omega)
        (w408800.v483322.w450958.w248387 (w408800.v483322.w450958.w721313 _)
            (w408800.v483322.w450958.w266155
                (w408800.v483322.w450958.w721313 _) _))
  have w428092 : (MvPolynomial.optionEquivLeft ℤ (Fin d) Q).map
      (MvPolynomial.map (Int.castRingHom ℚ)) =
          v622635 (MvPolynomial.X : Fin d → MvPolynomial (Fin d) ℚ) := by
    simp [Q, v622635, MvPolynomial.optionEquivLeft_X_none, MvPolynomial.optionEquivLeft_X_some,
        Polynomial.map_sum]
  refine ⟨(MvPolynomial.optionEquivLeft ℤ (Fin d) Q).coeff i, ?_,
      (w408800.v483322.w450958.w670129 hQ).2 i⟩
  rw [pow_zero, map_one, one_mul, ← w428092, coeff_map]

theorem w378431 (D d : ℕ) (i : ℕ) :
    w424109 D 0 (3 * d + 2) (((-1) ^ d *
      (v622635 (MvPolynomial.X : Fin d → MvPolynomial (Fin d) ℚ)).comp (1 - X)).coeff i) := by
  set Q : MvPolynomial (Option (Fin d)) ℤ := MvPolynomial.C ((-1 : ℤ) ^ d) *
    ((1 - MvPolynomial.X none) ^ d + ∑ j : Fin d,
        MvPolynomial.X (some j) * (1 - MvPolynomial.X none) ^ (j : ℕ))
  have h1 : w439130.V.w618655.v992012 2 (1 - MvPolynomial.X none : MvPolynomial (Option (Fin d)) ℤ) := by
    rw [sub_eq_add_neg, ← MvPolynomial.C_1]
    exact w408800.v483322.w450958.w996726 (w408800.v483322.w450958.w191211
        (by norm_num)) (w408800.v483322.w450958.w480969
            (w408800.v483322.w450958.w721313 _))
  have hQ : w439130.V.w618655.v992012 (3 * d + 2) Q := by
    refine w408800.v483322.w450958.w586498 (g := 0 + (3 * d + 2)) (by omega)
        (w408800.v483322.w450958.w248387 (g := 0) (w408800.v483322.w450958.w191211
            (by simp)) ?_)
    refine w408800.v483322.w450958.w996726 (g := 3 * d + 1)
        (w408800.v483322.w450958.w586498 (g := d * 2) (by omega) ?_)
      (w408800.v483322.w450958.w586498 (g := 2 * d + 1 + (Finset.univ : Finset (Fin
          d)).card) (by simp; omega)
        (w408800.v483322.w450958.w418337 _ _ fun j _ => ?_))
    · exact w408800.v483322.w450958.w266155 h1 d
    · exact w408800.v483322.w450958.w586498 (g := 1 + (j : ℕ) * 2)
        (by have := j.2; omega)
        (w408800.v483322.w450958.w248387 (w408800.v483322.w450958.w721313 _)
            (w408800.v483322.w450958.w266155 h1 _))
  have w428092 : (MvPolynomial.optionEquivLeft ℤ (Fin d) Q).map
      (MvPolynomial.map (Int.castRingHom ℚ)) =
          (-1) ^ d * (v622635 (MvPolynomial.X : Fin d → MvPolynomial (Fin d) ℚ)).comp (1 - X) := by
    simp [Q, v622635, MvPolynomial.optionEquivLeft_X_none, MvPolynomial.optionEquivLeft_X_some,
      Polynomial.map_sum, Polynomial.sum_comp]
  refine ⟨(MvPolynomial.optionEquivLeft ℤ (Fin d) Q).coeff i, ?_,
      (w408800.v483322.w450958.w670129 hQ).2 i⟩
  rw [pow_zero, map_one, one_mul, ← w428092, coeff_map]

theorem w071623 {σ : Type} {b : ℕ} {F : MvPolynomial σ ℤ} (h : w439130.V.w618655.v992012 b F) :
    w759676.v721114 2 b F := h

theorem w451303 (d : ℕ) : 13 ^ d ≤ (d + 3).factorial ^ 2 := by
  induction d with
  | zero => decide
  | succ d ih =>
    rw [show d + 1 + 3 = (d + 3) + 1 by ring, Nat.factorial_succ, mul_pow, pow_succ, mul_comm]
    exact Nat.mul_le_mul (le_trans (by norm_num)
        (Nat.pow_le_pow_left (show 4 ≤ d + 3 + 1 by omega) 2)) ih

theorem w978496 (d x' : ℕ) :
    d.factorial * ((d + 1).factorial ^ 2 - x') + 13 ^ d * d.factorial ^ 2 *
      (3 * d + 2 + d.factorial) ≤ w006416 d := by
  set G := (d + 3).factorial
  have h1 : d.factorial ≤ G := Nat.factorial_le (by omega)
  have h2 : (d + 1).factorial ≤ G := Nat.factorial_le (by omega)
  have w911673 : 6 ≤ G := by
    have h := Nat.factorial_le (show 3 ≤ d + 3 by omega)
    have h3 : Nat.factorial 3 = 6 := rfl
    omega
  have h3 : 3 * d + 2 ≤ G := by
    have hf : d + 2 ≤ (d + 2).factorial := Nat.self_le_factorial _
    have hG : G = (d + 3) * (d + 2).factorial := Nat.factorial_succ (d + 2)
    nlinarith
  have hA : d.factorial * ((d + 1).factorial ^ 2 - x') ≤ G * G ^ 2 :=
    Nat.mul_le_mul h1 ((Nat.sub_le _ _).trans (Nat.pow_le_pow_left h2 2))
  have hB : 13 ^ d * d.factorial ^ 2 * (3 * d + 2 + d.factorial) ≤ G ^ 2 * G ^ 2 * (G + G) :=
    Nat.mul_le_mul (Nat.mul_le_mul (w451303 d) (Nat.pow_le_pow_left h1 2))
        (Nat.add_le_add h3 h1)
  have hG : G * G ^ 2 + G ^ 2 * G ^ 2 * (G + G) ≤ G ^ 6 := by
    have h5 : G ^ 3 ≤ G ^ 5 := Nat.pow_le_pow_right (by omega) (by omega)
    calc G * G ^ 2 + G ^ 2 * G ^ 2 * (G + G) = G ^ 3 + 2 * G ^ 5 := by ring
      _ ≤ 3 * G ^ 5 := by omega
      _ ≤ G * G ^ 5 := Nat.mul_le_mul_right _ (by omega)
      _ = G ^ 6 := by ring
  exact (Nat.add_le_add hA hB).trans hG

end w874400

open w874400 w218345 in
theorem w358695 : w874400 := by
  refine ⟨fun R S _ _ _ _ φ d t => w360487.w902744 φ t, fun d => ?_⟩
  intro 𝒮
  refine ⟨w360487.w375341 _, fun f hf =>
    ⟨w406641.w129682 d f hf, ?_⟩⟩
  have hD0 : 0 < d.factorial := Nat.factorial_pos d
  have key : ∃ x', x' + 1 ≤ d.factorial ^ 2 * (0 + 1) ∧
      w424109 d.factorial x' (13 ^ d * d.factorial ^ 2 * (3 * d + 2 + d.factorial)) f := by
    simp only [𝒮, w488361, List.mem_append] at hf
    rcases hf with hf | hf
    · exact w941089 hD0 d 0 _ _ dvd_rfl (w406641.w408839 d).1 (by simp)
        (w335721 _ d) f hf
    · exact w941089 hD0 d 0 _ _ dvd_rfl (w406641.w778880 d).1 (by simp)
        (w378431 _ d) f hf
  obtain ⟨x', hx', hs⟩ := key
  have hE : x' ≤ (d + 1).factorial ^ 2 := by
    have := Nat.pow_le_pow_left (Nat.factorial_le (show d ≤ d + 1 by omega)) 2
    omega
  obtain ⟨F, hF, hb⟩ := hs.v310850 ((d + 1).factorial ^ 2 - x')
  rw [Nat.add_sub_cancel' hE] at hF
  refine ⟨F, w071623 (w408800.v483322.w450958.w586498 (w978496 d x')
      hb), ?_⟩
  rw [hF, MvPolynomial.smul_eq_C_mul]

end w403962.w820376.w552837
