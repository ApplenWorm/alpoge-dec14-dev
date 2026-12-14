import P.M99734
import P.M45428
set_option autoImplicit false

noncomputable section

open MvPolynomial NumberField Module w341306 w341306.w618655 w675311.E w675311.B w675311.C w675311.K.v893965

namespace w675311.L

theorem w588257 : w725441 → w031295 → w295982 → w601043 := by
  rintro o ⟨f, hf, ge⟩ ⟨g, hg, w733344⟩
  have k := fun {f g} a b => (o.w382273 f g).2 a b
  refine ⟨fun σ => f (σ + g σ + g σ) + (g σ + 1 + 1), (k (hf.comp (k (k .id hg).1 hg).1) (k (k hg (.const 1)).1 (.const 1)).1).1,
    fun σ N n d K _ _ S sz I hI => ?_⟩
  obtain ⟨D, l, γ, t, G, t0, t1, e, m, gt, go⟩ := w733344 σ N n d K S I (by omega) hI
  have nz : ∀ w ∈ S, Ideal.absNorm w.asIdeal ≠ 0 := fun w _ => mt Ideal.absNorm_eq_zero_iff.1 w.ne_bot
  obtain ⟨L, R, _, _, _, _, _, x, u, χ, a1, a2, a3, w560602, w531508, w142267, a7⟩ := ge (σ + g σ + g σ) N n D _ _ K G (by omega)
    (Nat.mul_pos t0 (Nat.pos_of_ne_zero (Finset.prod_ne_zero_iff.2 nz))) (e.symm ▸ m) gt go
  rw [e, (o.move N K I γ).2.2.2.2.2.1] at a2
  have c := Nat.pow_le_pow_right (Nat.mul_pos two_pos (finrank_pos (R := ℚ) (M := K))) (Nat.le_add_right (f (σ + g σ + g σ)) (g σ + 1 + 1))
  refine ⟨L, R, _, ‹_›, _, _, _, _, u, χ, a1.trans c, w836303.w511031 o a2, a3, w560602, w531508, w142267.trans c, fun α => (a7 α).trans ?_⟩
  have r1 : 1 ≤ finrank ℚ K := finrank_pos
  have D1 : (1 : ℝ) ≤ |(discr K : ℝ)| := by exact_mod_cast Int.one_le_abs (discr_ne_zero K)
  have b := o.w848280 (g σ) 0 (finrank ℚ K) 0 0 _ 0 r1 D1
  have s0 := Finset.sum_nonneg fun w (_ : w ∈ S) => Real.log_natCast_nonneg (Ideal.absNorm w.asIdeal)
  have q := ((Real.log_le_log (Nat.cast_pos.2 t0) t1).trans (le_mul_of_one_le_left (Real.log_nonneg (D1.trans b.1))
    (Nat.one_le_cast.2 r1))).trans b.2.2.2.2.2.2.2.2
  have r2 : (2 : ℝ) ≤ 2 * finrank ℚ K := le_mul_of_one_le_right zero_le_two (Nat.one_le_cast.2 r1)
  have p : (1 : ℝ) ≤ (2 * finrank ℚ K) ^ (g σ + 1) := one_le_pow₀ (one_le_two.trans r2)
  have d0 := Real.log_nonneg D1
  rw [pow_add, mul_assoc, Nat.cast_mul, Nat.cast_prod, Real.log_mul (Nat.cast_ne_zero.2 t0.ne') (Finset.prod_ne_zero_iff.2
    fun w m => Nat.cast_ne_zero.2 (nz w m)), Real.log_prod fun w m => Nat.cast_ne_zero.2 (nz w m), w341306.w063834.v966035, pow_succ _ (g σ + 1)]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  generalize ((2 * finrank ℚ K : ℝ)) ^ (g σ + 1) = A at p q ⊢
  generalize ∑ w ∈ S, Real.log (Ideal.absNorm w.asIdeal) = s at s0 ⊢
  nlinarith [mul_nonneg (mul_nonneg (zero_le_one.trans p) (sub_nonneg.2 r2)) (add_nonneg (add_nonneg zero_le_one s0) d0),
    mul_nonneg (sub_nonneg.2 p) (add_nonneg (add_nonneg zero_le_one s0) d0), mul_nonneg (zero_le_one.trans p) s0]

end w675311.L
