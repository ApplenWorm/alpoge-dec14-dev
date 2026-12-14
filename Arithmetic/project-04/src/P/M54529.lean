import Mathlib
import P.M68118

set_option autoImplicit false
set_option maxSynthPendingDepth 3

noncomputable section

namespace w733392.w556726.w080870

open w733392.w556726

variable {l : ℂ} (Λ : v885827 l)

theorem w918509 (i j : Fin 4) : (Fin.castAdd 4 i : Fin 8) ≠ Fin.natAdd 4 j := by
  intro h
  have := congrArg Fin.val h
  simp at this
  omega

theorem w395371 {i j : Fin 4} (h : i ≠ j) : (Fin.castAdd 4 i : Fin 8) ≠ Fin.castAdd 4 j := by
  intro h'
  apply h
  have := congrArg Fin.val h'
  simp at this
  exact Fin.ext this

theorem w991273 {i j : Fin 4} (h : i ≠ j) : (Fin.natAdd 4 i : Fin 8) ≠ Fin.natAdd 4 j := by
  intro h'
  apply h
  have := congrArg Fin.val h'
  simp at this
  exact Fin.ext this

theorem w439797 (i : Fin 4) (k : Fin 8) (h1 : k ≠ Fin.castAdd 4 i) (h2 : k ≠ Fin.natAdd 4 i) :
    Λ.w175369 i (MvPolynomial.X k) = 0 := by
  simp only [v885827.w175369, Derivation.add_apply, Derivation.smul_apply, MvPolynomial.pderiv_X,
    Pi.single_apply, if_neg h1, if_neg h2, smul_zero, add_zero]

theorem w257837 (j : Fin 4) (k : Fin 8) :
    Λ.w175369 j (MvPolynomial.X k) = 2 * w491099 j * (Pi.single (Fin.castAdd 4 j) (1 : w704041) : Fin 8 → w704041) k +
      Polynomial.aeval (w139685 j) (Polynomial.derivative (Λ.w249014 j)) *
        (Pi.single (Fin.natAdd 4 j) (1 : w704041) : Fin 8 → w704041) k := by
  simp only [v885827.w175369, Derivation.add_apply, Derivation.smul_apply, MvPolynomial.pderiv_X,
    smul_eq_mul]

theorem w308477 {i j : Fin 4} (h : i ≠ j) : Λ.w175369 i (w139685 j) = 0 :=
  w439797 Λ i _ (w395371 (Ne.symm h)) (w918509 j i)

theorem w402236 {i j : Fin 4} (h : i ≠ j) : Λ.w175369 i (w491099 j) = 0 :=
  w439797 Λ i _ (fun e => w918509 i j e.symm) (w991273 (Ne.symm h))

theorem w125450 {i j : Fin 4} (h : i ≠ j) (k : Fin 8) :
    Λ.w175369 i (Λ.w175369 j (MvPolynomial.X k)) = 0 := by
  have hx := w308477 Λ h
  have hy := w402236 Λ h
  have ha : ∀ p : Polynomial ℂ, Λ.w175369 i (Polynomial.aeval (w139685 j) p) = 0 := by
    intro p
    rw [Derivation.map_aeval, hx, smul_zero]
  have h2 : Λ.w175369 i (2 * w491099 j) = 0 := by
    rw [two_mul, map_add, hy, add_zero]
  rw [w257837]
  simp only [Pi.single_apply]
  split_ifs <;> simp only [mul_one, mul_zero, map_add, map_zero, h2, ha, add_zero]

theorem w178888 (i j : Fin 4) : ⁅Λ.w175369 i, Λ.w175369 j⁆ = 0 := by
  by_cases h : i = j
  · subst h
    exact lie_self _
  · apply MvPolynomial.derivation_ext
    intro k
    rw [Derivation.commutator_apply, w125450 Λ h k, w125450 Λ (Ne.symm h) k, sub_zero]
    rfl

theorem w089065 (v w : Fin 4 → ℂ) : ⁅Λ.w269440 v, Λ.w269440 w⁆ = 0 := by
  simp only [v885827.w269440, sum_lie, lie_sum, smul_lie, lie_smul, w178888, smul_zero,
    Finset.sum_const_zero]

theorem w679159 (v w : Fin 4 → ℂ) :
    Commute (Λ.w269440 v : Module.End ℂ w704041) (Λ.w269440 w : Module.End ℂ w704041) := by
  have h := congrArg (fun D : Derivation ℂ w704041 w704041 => (D : Module.End ℂ w704041)) (w089065 Λ v w)
  simp only [Derivation.commutator_coe_linear_map, Ring.lie_def] at h
  have h' : (Λ.w269440 v : Module.End ℂ w704041) * (Λ.w269440 w : Module.End ℂ w704041) -
      (Λ.w269440 w : Module.End ℂ w704041) * (Λ.w269440 v : Module.End ℂ w704041) = 0 := by
    rw [h]
    rfl
  exact sub_eq_zero.mp h'

theorem w309622 (v w : Fin 4 → ℂ) (c : ℂ) : Λ.w269440 (v + c • w) = Λ.w269440 v + c • Λ.w269440 w := by
  simp only [v885827.w269440, Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_smul, mul_smul,
    Finset.sum_add_distrib, Finset.smul_sum]

theorem w297405 (a : ℂ) (k : ℕ) (P : w704041) :
    (⇑(Λ.w269440 (Λ.w247127 + a • Λ.w187560)))^[k] P =
      ((a • (Λ.w269440 Λ.w187560 : Module.End ℂ w704041) + (Λ.w269440 Λ.w247127 : Module.End ℂ w704041)) ^ k) P := by
  have e : (Λ.w269440 (Λ.w247127 + a • Λ.w187560) : Module.End ℂ w704041) =
      a • (Λ.w269440 Λ.w187560 : Module.End ℂ w704041) + (Λ.w269440 Λ.w247127 : Module.End ℂ w704041) := by
    rw [w309622, add_comm]
    ext x
    simp
  rw [← e, Module.End.coe_pow, Derivation.coeFn_coe]

theorem w544494 (D : Derivation ℂ w704041 w704041) (k : ℕ) (P : w704041) :
    (⇑D)^[k] P = ((D : Module.End ℂ w704041) ^ k) P := by
  rw [Module.End.coe_pow, Derivation.coeFn_coe]

end w733392.w556726.w080870

namespace w733392.w556726

open w733392.w556726.w080870

theorem w630634 : w733392.w556726.A.w638644 := by
  intro l Λ T P hP κ hκ
  set A : Module.End ℂ w704041 := (Λ.w269440 Λ.w247127 : Module.End ℂ w704041) with hA
  set B : Module.End ℂ w704041 := (Λ.w269440 Λ.w187560 : Module.End ℂ w704041) with hB
  have hAB : Commute A B := w679159 Λ Λ.w247127 Λ.w187560
  set k := κ 0 + κ 1 with hk
  let c : ℕ → ℂ := fun m => MvPolynomial.aeval Λ.v918797 ((B ^ m * A ^ (k - m)) P)
  let Q : Polynomial ℂ := ∑ m ∈ Finset.range (k + 1),
    Polynomial.C ((k.choose m : ℂ) * c m) * Polynomial.X ^ m
  have w000881 : ∀ a : ℕ, a ≤ T → Q.eval (a : ℂ) = 0 := by
    intro a ha
    have h0 := hP a ha k hκ
    rw [w297405, (hAB.symm.smul_left (a : ℂ)).add_pow] at h0
    rw [← h0]
    simp only [Q, c, Polynomial.eval_finset_sum, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X, LinearMap.sum_apply, map_sum,
      smul_pow, Module.End.mul_apply, LinearMap.smul_apply, Module.End.natCast_apply,
      map_nsmul, map_smul, smul_eq_mul]
    refine Finset.sum_congr rfl fun m _ => ?_
    simp only [nsmul_eq_mul]
    ring
  have hQ : Q = 0 := by
    apply Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero' Q
      ((Finset.range (T + 1)).image (fun n : ℕ => (n : ℂ)))
    · intro x hx
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx
      exact w000881 a (Nat.lt_succ_iff.mp (Finset.mem_range.mp ha))
    · rw [Finset.card_image_of_injective _ Nat.cast_injective, Finset.card_range]
      have : Q.natDegree ≤ k := by
        apply Polynomial.natDegree_sum_le_of_forall_le
        intro m hm
        exact (Polynomial.natDegree_C_mul_X_pow_le _ _).trans
          (Nat.lt_succ_iff.mp (Finset.mem_range.mp hm))
      omega
  have w639332 := congrArg (fun q : Polynomial ℂ => q.coeff (κ 1)) hQ
  simp only [Q, Polynomial.finset_sum_coeff, Polynomial.coeff_C_mul_X_pow,
    Polynomial.coeff_zero] at w639332
  rw [Finset.sum_eq_single (κ 1)] at w639332
  · rw [if_pos rfl] at w639332
    have hch : (k.choose (κ 1) : ℂ) ≠ 0 := by
      exact_mod_cast (Nat.choose_pos (by omega)).ne'
    have hc := (mul_eq_zero.mp w639332).resolve_left hch
    simp only [c] at hc
    have w815056 : k - κ 1 = κ 0 := by omega
    rw [w815056, ((hAB.pow_pow (κ 0) (κ 1)).eq).symm] at hc
    rw [v885827.w635076, Function.comp_apply, w544494, w544494]
    simpa [Module.End.mul_apply] using hc
  · intro m _ hm
    rw [if_neg (Ne.symm hm)]
  · intro h
    exact absurd (Finset.mem_range.mpr (by omega)) h

end w733392.w556726
