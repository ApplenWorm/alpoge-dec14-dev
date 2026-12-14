import Mathlib
import P.M22481

set_option autoImplicit false
noncomputable section
namespace w399838.w293061.v129527
open Polynomial

theorem w623180 {R : ℕ} {P : ℤ[X]} (P0 : P ≠ 0) (w719490 : ∀ i, |P.coeff i| ≤ R) {z : ℂ}
    (hz : aeval z P = 0) : ‖z‖ ≤ R + 1 := by
  have w828684 : P.map (algebraMap ℤ ℂ) ≠ 0 := (Polynomial.map_ne_zero_iff (RingHom.injective_int _)).2 P0
  have hr : (P.map (algebraMap ℤ ℂ)).IsRoot z := by rw [IsRoot, eval_map, ← aeval_def]; exact hz
  have h := hr.norm_lt_cauchyBound w828684
  have hs : (Finset.range (P.map (algebraMap ℤ ℂ)).natDegree).sup (fun k => ‖(P.map (algebraMap ℤ ℂ)).coeff k‖₊) ≤ (R : NNReal) :=
    Finset.sup_le fun k _ => by
      rw [← NNReal.coe_le_coe, coe_nnnorm, coeff_map, algebraMap_int_eq, eq_intCast, NNReal.coe_natCast, Complex.norm_intCast]
      exact_mod_cast w719490 k
  have hl : 1 ≤ ‖(P.map (algebraMap ℤ ℂ)).leadingCoeff‖₊ := by
    rw [← NNReal.coe_le_coe, coe_nnnorm, leadingCoeff_map_of_injective (RingHom.injective_int _), algebraMap_int_eq,
      eq_intCast, NNReal.coe_one, Complex.norm_intCast]
    exact_mod_cast Int.one_le_abs (leadingCoeff_ne_zero.2 P0)
  have hc : cauchyBound (P.map (algebraMap ℤ ℂ)) ≤ R + 1 := by
    unfold cauchyBound
    exact add_le_add ((div_le_self (by positivity) hl).trans hs) le_rfl
  have := NNReal.coe_le_coe.2 (h.trans_le hc).le
  rw [coe_nnnorm] at this
  simpa using this

theorem w721222 (O : ValuationSubring ℂ) (p : ℤ[X]) (x : O) :
    (((p.map (Int.castRingHom O)).eval x : O) : ℂ) = aeval (x : ℂ) p := by
  rw [eval_map, aeval_def, algebraMap_int_eq]
  have := Polynomial.hom_eval₂ p (Int.castRingHom O) O.subtype x
  rw [RingHom.ext_int (O.subtype.comp (Int.castRingHom O)) (Int.castRingHom ℂ)] at this
  exact this

theorem w645527 : w839511 := by
  intro ζ R hR hi w789970
  obtain ⟨P, P0, w544874, w719490, w495851⟩ := w789970
  have hR1 : 1 ≤ R := le_trans (by norm_num) (show 65536 ≤ R from hR)
  have w656176 : (minpoly ℤ ζ).Monic := minpoly.monic hi
  have w193332 : minpoly ℤ ζ ∣ P := minpoly.isIntegrallyClosed_dvd hi w495851
  have w113447 : (minpoly ℤ ζ).natDegree ≤ R := (Polynomial.natDegree_le_of_dvd w193332 P0).trans w544874
  have w932506 : 0 < (minpoly ℤ ζ).natDegree := minpoly.natDegree_pos hi
  have w875498 : ∀ z : ℂ, aeval z (minpoly ℤ ζ) = 0 → ‖z‖ ≤ R + 1 := fun z hz =>
    w623180 P0 w719490 (by obtain ⟨q, hq⟩ := w193332; rw [hq, map_mul, hz, zero_mul])
  have gc : ∀ i, |(minpoly ℤ ζ).coeff i| ≤ (((R + 1) ^ R * 2 ^ R : ℕ) : ℤ) := by
    intro i
    have h := coeff_le_of_roots_le (f := algebraMap ℤ ℂ) (B := R + 1) i w656176 (IsAlgClosed.splits _) (fun z hz => w875498 z (by
      rw [mem_roots (map_monic_ne_zero w656176), IsRoot, eval_map, ← aeval_def] at hz; exact hz))
    rw [coeff_map, algebraMap_int_eq, eq_intCast, Complex.norm_intCast] at h
    have h2 : ((R : ℝ) + 1) ^ ((minpoly ℤ ζ).natDegree - i) * ((minpoly ℤ ζ).natDegree.choose i : ℝ) ≤
        (((R + 1) ^ R * 2 ^ R : ℕ) : ℝ) := by
      push_cast
      exact mul_le_mul (pow_le_pow_right₀ (by linarith) (by omega))
        (by exact_mod_cast (Nat.choose_le_two_pow _ _).trans (Nat.pow_le_pow_right two_pos w113447)) (by positivity) (by positivity)
    have h3 := h.trans h2
    exact_mod_cast h3
  have hB1 : 1 ≤ (R + 1) ^ R * 2 ^ R * R := Nat.mul_pos (by positivity) hR1
  have w705532 : ∀ i, |(minpoly ℤ ζ).coeff i| ≤ (((R + 1) ^ R * 2 ^ R * R : ℕ) : ℤ) := fun i => (gc i).trans (by
    exact_mod_cast Nat.le_mul_of_pos_right _ hR1)
  have w182839 : ∀ i, |(derivative (minpoly ℤ ζ)).coeff i| ≤ (((R + 1) ^ R * 2 ^ R * R : ℕ) : ℤ) := by
    intro i
    rw [coeff_derivative]
    by_cases h : i + 1 ≤ (minpoly ℤ ζ).natDegree
    · rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℤ) ≤ (i : ℤ) + 1)]
      have := gc (i + 1)
      push_cast at this ⊢
      exact mul_le_mul this (by exact_mod_cast h.trans w113447) (by positivity) (by positivity)
    · rw [coeff_eq_zero_of_natDegree_lt (by omega), zero_mul, abs_zero]; positivity
  have w381785 : |(minpoly ℤ ζ).resultant (derivative (minpoly ℤ ζ))| ≤
      (((2 * R).factorial * ((R + 1) ^ R * 2 ^ R * R) ^ (2 * R) : ℕ) : ℤ) := by
    have h := Matrix.det_le (abv := AbsoluteValue.abs)
      (A := sylvester (minpoly ℤ ζ) (derivative (minpoly ℤ ζ)) (minpoly ℤ ζ).natDegree (derivative (minpoly ℤ ζ)).natDegree)
      (x := (((R + 1) ^ R * 2 ^ R * R : ℕ) : ℤ)) (fun i j => by
        rw [AbsoluteValue.abs_apply]
        unfold sylvester
        rw [Matrix.of_apply]
        induction j using Fin.addCases with
        | left j => rw [Fin.addCases_left]; split_ifs; exacts [w182839 _, by rw [abs_zero]; positivity]
        | right j => rw [Fin.addCases_right]; split_ifs; exacts [w705532 _, by rw [abs_zero]; positivity])
    rw [Fintype.card_fin, AbsoluteValue.abs_apply] at h
    have hc : (minpoly ℤ ζ).natDegree + (derivative (minpoly ℤ ζ)).natDegree ≤ 2 * R := by
      have := natDegree_derivative_le (minpoly ℤ ζ); omega
    refine h.trans ?_
    rw [nsmul_eq_mul]; push_cast
    exact mul_le_mul (by exact_mod_cast Nat.factorial_le hc) (pow_le_pow_right₀ (by exact_mod_cast hB1) hc)
      (by positivity) (by positivity)
  have w109557 : (minpoly ℤ ζ).resultant (derivative (minpoly ℤ ζ)) ≠ 0 := by
    intro h0
    have hQ := congrArg (Int.castRingHom ℚ) h0
    rw [← resultant_map_map, map_zero] at hQ
    have e1 := natDegree_map_eq_of_injective (RingHom.injective_int (Int.castRingHom ℚ)) (minpoly ℤ ζ)
    have e2 := natDegree_map_eq_of_injective (RingHom.injective_int (Int.castRingHom ℚ)) (derivative (minpoly ℤ ζ))
    have hs : ((minpoly ℤ ζ).map (Int.castRingHom ℚ)).Separable := by
      rw [← algebraMap_int_eq, ← minpoly.isIntegrallyClosed_eq_field_fractions' ℚ hi]
      exact (minpoly.irreducible (hi.tower_top (A := ℚ))).separable
    rw [← e1, ← e2] at hQ
    rw [← derivative_map] at hQ
    exact resultant_ne_zero (R := ℚ) _ _ hs hQ

  have cpos : 0 < ((minpoly ℤ ζ).resultant (derivative (minpoly ℤ ζ))).natAbs := Int.natAbs_pos.2 w109557
  refine ⟨((minpoly ℤ ζ).resultant (derivative (minpoly ℤ ζ))).natAbs * (R + 1), ?_, Nat.mul_pos cpos (Nat.succ_pos R), ?_, ?_, ?_⟩
  ·
    have w547519 : ((minpoly ℤ ζ).resultant (derivative (minpoly ℤ ζ))).natAbs ≤
        (2 * R).factorial * ((R + 1) ^ R * 2 ^ R * R) ^ (2 * R) := by
      have : (((minpoly ℤ ζ).resultant (derivative (minpoly ℤ ζ))).natAbs : ℤ) ≤
          (((2 * R).factorial * ((R + 1) ^ R * 2 ^ R * R) ^ (2 * R) : ℕ) : ℤ) := by rw [Int.natCast_natAbs]; exact w381785
      exact_mod_cast this
    have w702372 : w299695.Le 0 R R := w299695.Le.v570375 le_rfl
    have l1 : w299695.Le 1 R (R + 1) := w702372.add (w299695.Le.v952775 (by norm_num))
    have w746980 : w299695.Le 3 R ((R + 1) ^ R) := l1.pow (w702372.mono (by norm_num))
    have w390243 : w299695.Le 3 R (2 ^ R) := (w299695.Le.v952775 (j := 1) (by norm_num)).pow (w702372.mono (by norm_num))
    have w924829 : w299695.Le 5 R ((R + 1) ^ R * 2 ^ R * R) := (w746980.mul w390243).mul (w702372.mono (by norm_num))
    have w850354 : w299695.Le 1 R (2 * R) := (w299695.Le.v952775 (j := 0) (by norm_num)).mul w702372
    have w180261 : w299695.Le 7 R (((R + 1) ^ R * 2 ^ R * R) ^ (2 * R)) := w924829.pow (w850354.mono (by norm_num))
    have w412565 : w299695.Le 8 R ((2 * R).factorial * ((R + 1) ^ R * 2 ^ R * R) ^ (2 * R)) := (w850354.v576702.mono (by norm_num)).mul w180261
    have w497427 := w412565.mul (l1.mono (by norm_num))
    calc _ ≤ (2 * R).factorial * ((R + 1) ^ R * 2 ^ R * R) ^ (2 * R) * (R + 1) := Nat.mul_le_mul_right _ w547519
      _ ≤ w299695.w731930 9 R := w497427 (by exact hR)
      _ ≤ w299695.w731930 R R := w299695.w249048 (le_trans (by norm_num) (show 65536 ≤ R from hR)) R
      _ = w299695.E 1 R := rfl
      _ ≤ w299695.E 5 R := w299695.w848451 (by norm_num) R
  ·
    refine ⟨hi, fun σ => ?_⟩
    have hz : aeval (σ ζ) P = 0 := by
      have := Polynomial.aeval_algHom_apply (σ : ℂ →+* ℂ).toIntAlgHom ζ P
      rw [w495851, map_zero] at this; exact this
    calc ‖σ ζ‖ ≤ R + 1 := w623180 P0 w719490 hz
      _ ≤ ((((minpoly ℤ ζ).resultant (derivative (minpoly ℤ ζ))).natAbs * (R + 1) : ℕ) : ℝ) := by
        exact_mod_cast Nat.le_mul_of_pos_left (R + 1) cpos
      _ ≤ _ := (le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _)
  ·
    intro O σ w573381 hI
    by_contra w713276
    have w826106 : ζ ∈ O := w810138.w557246.w566179 O hi
    have hb : IsIntegral ℤ (σ ζ) := hi.map (σ : ℂ →+* ℂ).toIntAlgHom
    have hbO : σ ζ ∈ O := w810138.w557246.w566179 O hb
    have hlt := hI ζ (hi.tower_top (A := ℚ)).isAlgebraic w826106
    have w838487 : ((minpoly ℤ ζ).map (Int.castRingHom O)).eval ⟨ζ, w826106⟩ = 0 :=
      Subtype.ext (by rw [w721222]; exact minpoly.aeval ℤ ζ)
    have gb : ((minpoly ℤ ζ).map (Int.castRingHom O)).eval ⟨σ ζ, hbO⟩ = 0 := Subtype.ext (by
      rw [w721222]
      have := Polynomial.aeval_algHom_apply (σ : ℂ →+* ℂ).toIntAlgHom ζ (minpoly ℤ ζ)
      rw [minpoly.aeval, map_zero] at this; exact this)
    have hfac := mul_divByMonic_eq_iff_isRoot.2 w838487
    have w514821 : (((minpoly ℤ ζ).map (Int.castRingHom O)) /ₘ (X - C ⟨ζ, w826106⟩)).eval ⟨σ ζ, hbO⟩ = 0 := by
      have := congrArg (eval ⟨σ ζ, hbO⟩) hfac
      rw [eval_mul, eval_sub, eval_X, eval_C, gb] at this
      exact (mul_eq_zero.1 this).resolve_left (sub_ne_zero.2 fun e => w713276 (congrArg Subtype.val e))
    have w197245 : (derivative ((minpoly ℤ ζ).map (Int.castRingHom O))).eval ⟨ζ, w826106⟩ =
        (((minpoly ℤ ζ).map (Int.castRingHom O)) /ₘ (X - C ⟨ζ, w826106⟩)).eval ⟨ζ, w826106⟩ := by
      conv_lhs => rw [← hfac]
      rw [derivative_mul, derivative_sub, derivative_X, derivative_C, sub_zero, one_mul, eval_add, eval_mul, eval_sub,
        eval_X, eval_C, sub_self, zero_mul, add_zero]
    obtain ⟨w, hw⟩ : (⟨ζ, w826106⟩ - ⟨σ ζ, hbO⟩ : O) ∣ (derivative ((minpoly ℤ ζ).map (Int.castRingHom O))).eval ⟨ζ, w826106⟩ := by
      rw [w197245]
      have := sub_dvd_eval_sub (⟨ζ, w826106⟩ : O) ⟨σ ζ, hbO⟩ (((minpoly ℤ ζ).map (Int.castRingHom O)) /ₘ (X - C ⟨ζ, w826106⟩))
      rwa [w514821, sub_zero] at this
    obtain ⟨p, q, -, -, hpq⟩ := exists_mul_add_mul_eq_C_resultant (f := minpoly ℤ ζ) (g := derivative (minpoly ℤ ζ))
      (m := (minpoly ℤ ζ).natDegree) (n := (derivative (minpoly ℤ ζ)).natDegree) (hf := le_rfl) (hg := le_rfl) (H := Or.inl w932506.ne')
    have hO := congrArg (fun F => (F.map (Int.castRingHom O)).eval (⟨ζ, w826106⟩ : O)) hpq
    simp only [Polynomial.map_add, Polynomial.map_mul, eval_add, eval_mul, Polynomial.map_C, eval_C] at hO
    rw [w838487, zero_mul, zero_add, ← derivative_map, hw] at hO
    have hD : (((minpoly ℤ ζ).resultant (derivative (minpoly ℤ ζ)) : ℤ) : ℂ) =
        (ζ - σ ζ) * ((w * (q.map (Int.castRingHom O)).eval ⟨ζ, w826106⟩ : O) : ℂ) := by
      have h1 := congrArg Subtype.val hO
      have e2 : ((((minpoly ℤ ζ).resultant (derivative (minpoly ℤ ζ)) : ℤ) : O) : ℂ) =
          (((minpoly ℤ ζ).resultant (derivative (minpoly ℤ ζ)) : ℤ) : ℂ) := by simp
      rw [eq_intCast, e2] at h1
      rw [← h1]
      exact congrArg Subtype.val (mul_assoc _ _ _)
    have w653931 : O.valuation (((minpoly ℤ ζ).resultant (derivative (minpoly ℤ ζ)) : ℤ) : ℂ) < 1 := by
      rw [hD, map_mul]
      refine lt_of_le_of_lt (mul_le_of_le_one_right' (O.valuation_le_one _)) ?_
      rw [Valuation.map_sub_swap]; exact hlt
    have vA : O.valuation ((((minpoly ℤ ζ).resultant (derivative (minpoly ℤ ζ))).natAbs : ℕ) : ℂ) =
        O.valuation (((minpoly ℤ ζ).resultant (derivative (minpoly ℤ ζ)) : ℤ) : ℂ) := by
      have e : ((((minpoly ℤ ζ).resultant (derivative (minpoly ℤ ζ))).natAbs : ℕ) : ℂ) =
          ((|(minpoly ℤ ζ).resultant (derivative (minpoly ℤ ζ))| : ℤ) : ℂ) := by
        rw [← Int.natCast_natAbs, Int.cast_natCast]
      rw [e]
      rcases abs_choice ((minpoly ℤ ζ).resultant (derivative (minpoly ℤ ζ))) with h | h
      · rw [h]
      · rw [h, Int.cast_neg, Valuation.map_neg]
    have w427383 : O.valuation (((((minpoly ℤ ζ).resultant (derivative (minpoly ℤ ζ))).natAbs * (R + 1) : ℕ)) : ℂ) < 1 := by
      rw [Nat.cast_mul, map_mul]
      exact lt_of_le_of_lt (mul_le_of_le_one_right' ((O.valuation_le_one_iff _).2 (natCast_mem O _))) (vA ▸ w653931)
    exact absurd w573381 (ne_of_lt w427383)
  ·
    intro k _
    obtain ⟨k', hk', a, b, c⟩ := w581521.H.U.w235931 k (κ := Empty) (ι := Unit) (p := (minpoly ℤ ζ).map MvPolynomial.C)
      (w656176.map _) (u := (Empty.elim : Empty → ℂ)) (fun i => i.elim) (a := fun _ => ζ) (fun _ => by
        rw [Polynomial.eval₂_map, RingHom.ext_int ((w810138.w250134.w059768 (Empty.elim : Empty → ℂ)).comp MvPolynomial.C) (algebraMap ℤ ℂ),
          ← aeval_def]
        exact minpoly.aeval ℤ ζ)
    rw [Fintype.card_unit, pow_one, natDegree_map_eq_of_injective (MvPolynomial.C_injective _ _)] at c
    refine ⟨k', hk', a, b (), c.trans (Nat.mul_le_mul_left _ ?_)⟩
    exact w113447.trans ((Nat.le_succ R).trans (Nat.le_mul_of_pos_left (R + 1) cpos))

end w399838.w293061.v129527
