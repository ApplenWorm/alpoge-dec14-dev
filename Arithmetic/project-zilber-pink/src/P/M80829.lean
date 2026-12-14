import P.M34855

set_option autoImplicit false
noncomputable section
namespace w581521.w399875.w497977
open Matrix Complex w581521.w063846 w581521.H Filter Topology Metric
open MvPolynomial (eval)
open w810138.w527224 (w488775 w175802 w615345 w095070 w628036 w953472 v074912 w965520 w617739 v968609 w046834 w619806 w385141)
open w810138.w468798 (v017302)
open w581521.v783488 (w207321 w052118 v996760 w925139 w468274 w177209 w467740 w541248)
variable {D : w063846} {C : D.v410370} {k k' : w870640} {y : w295602 D.n ℝ} {η η' : ℝ}

theorem w622312 (h : C.v489348 k y η) (l : k ≤ k') (l' : η ≤ η') : C.v489348 k' y η' :=
  ⟨h.1.trans l', h.2.imp fun _ a => ⟨a.1, fun i => ⟨l (a.2 i).1, (a.2 i).2.1, fun σ =>
    ((a.2 i).2.2 σ).trans (Real.exp_le_exp.2 l')⟩⟩⟩

theorem w302272 (h : C.w231743 k y) : ∃ η, C.v489348 k y η := by
  classical
  haveI := h.2.1
  obtain ⟨t, t0, ht⟩ : ∃ t : ℂ, t ≠ 0 ∧ ∀ i, t * C.θ 3 y i ∈ k := by
    by_cases z : ∀ j, C.θ 3 y j = 0
    · exact ⟨1, one_ne_zero, fun i => by rw [z, mul_zero]; exact zero_mem k⟩
    · obtain ⟨j, hj⟩ := not_forall.1 z
      exact ⟨_, inv_ne_zero hj, fun i => div_eq_inv_mul (C.θ 3 y i) _ ▸ h.2.2.2 i j⟩
  obtain ⟨M, M0, hM⟩ := exists_integral_multiples ℤ ℚ (Finset.univ.image fun i => (⟨_, ht i⟩ : k))
  have n : ∀ i, IsIntegral ℤ (M * t * C.θ 3 y i) := fun i => by
    have := (hM _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))).map (k.val.restrictScalars ℤ)
    rw [map_zsmul, zsmul_eq_mul] at this
    rw [mul_assoc]
    exact this
  obtain ⟨B, hB⟩ := (Set.finite_iUnion fun i => Polynomial.rootSet_finite (minpoly ℤ (M * t * C.θ 3 y i)) ℂ).isBounded.exists_norm_le
  refine ⟨|B|, abs_nonneg B, M * t, mul_ne_zero (Int.cast_ne_zero.2 M0) t0, fun i => ⟨mul_assoc (M : ℂ) _ _ ▸ mul_mem
    (intCast_mem k M) (ht i), n i, fun σ => (hB _ (Set.mem_iUnion.2 ⟨i, (minpoly.monic (n i)).mem_rootSet.2 ?_⟩)).trans
      (by linarith [le_abs_self B, Real.add_one_le_exp |B|])⟩⟩
  exact (Polynomial.aeval_algHom_apply σ.toRingHom.toIntAlgHom _ _).trans (by rw [minpoly.aeval, map_zero])

theorem w067910 (h : C.w231743 k y) : ∃ k₀, H.v893965 C k₀ y := by
  haveI := h.2.1
  have l : ∀ k', C.w231743 k' y → sInf {k' | C.w231743 k' y} ≤ k' := fun _ h => sInf_le h
  exact ⟨_, ⟨h.1, .of_injective (IntermediateField.inclusion (l k h)).toLinearMap (IntermediateField.inclusion_injective (l k h)),
    IntermediateField.mem_sInf.2 fun _ a => a.2.2.1, fun i j => IntermediateField.mem_sInf.2 fun _ a => a.2.2.2 i j⟩, l⟩

theorem ht : w196864 := fun S sz w570589 D => by
  obtain ⟨c, sz⟩ := sz D
  obtain ⟨c', w570589⟩ := w570589 D
  refine ⟨(c + 2) * (c' + 3), fun y k N hk hN => or_iff_not_imp_right.2 fun no => ?_⟩
  obtain ⟨k₀, g⟩ := w067910 hk
  haveI := hk.2.1
  haveI := g.1.2.1
  haveI : NumberField k₀ := {}
  have d0 : (Module.finrank ℚ k₀ : ℝ) ≤ Module.finrank ℚ k := Nat.cast_le.2 (IntermediateField.finrank_le_of_le_right (g.2 k hk))
  have d1 : (1 : ℝ) ≤ Module.finrank ℚ k := Nat.one_le_cast.2 Module.finrank_pos
  have l1 : 1 ≤ Real.log (3 * N) := by
    obtain ⟨_, -, -, n, -⟩ := hN
    have : (1 : ℝ) ≤ N := Nat.one_le_cast.2 n
    exact (Real.le_log_iff_exp_le (by linarith)).2 (by linarith [Real.exp_one_lt_three])
  have w247127 := le_mul_of_one_le_right (zero_le_one.trans d1) l1
  have w187560 := le_mul_of_one_le_left (zero_le_one.trans l1) d1
  rw [pow_mul] at no ⊢
  obtain ⟨a1, a2⟩ : Module.finrank ℚ k₀ + Real.log (3 * N) + 2 ≤ (Module.finrank ℚ k * Real.log (3 * N) + 2) ^ (c + 2) ∧
      2 * ((Module.finrank ℚ k₀ : ℝ) + 2) ^ c ≤ (Module.finrank ℚ k * Real.log (3 * N) + 2) ^ (c + 2) := by
    have u := pow_le_pow_left₀ (by positivity) (add_le_add (d0.trans w247127) (le_refl 2)) c
    generalize Module.finrank ℚ k * Real.log (3 * N) = W at w247127 w187560 u ⊢
    have u1 : 1 ≤ (W + 2) ^ c := one_le_pow₀ (by linarith)
    have w780697 : 2 * W + 2 ≤ (W + 2) ^ 2 := by nlinarith
    rw [pow_add]
    exact ⟨by nlinarith, by nlinarith⟩
  generalize (Module.finrank ℚ k * Real.log (3 * N) + 2) ^ (c + 2) = A at no a1 a2 ⊢
  have A2 : 2 ≤ A := by linarith [(Module.finrank ℚ k₀).cast_nonneg (α := ℝ)]
  have A1 : 1 ≤ A ^ c' := one_le_pow₀ (by linarith)
  obtain ⟨η, h⟩ := w302272 g.1
  have st : ∀ n : ℕ, (S.C D).v489348 k₀ y (η * (1 / 2) ^ n + A * (A ^ c' + 1)) := fun n => by
    induction n with
    | zero => exact w622312 h le_rfl (by rw [pow_zero, mul_one]; exact le_add_of_nonneg_right (by positivity))
    | succ n ih =>
      refine w622312 (sz y k₀ _ g.1 ((w570589 y k₀ N _ A g hN ih a1).resolve_right fun ⟨U, X, w747348, w583709, w462446, w810668, w623347⟩ =>
        no ⟨U, X, w747348, w583709, w462446, w810668, w623347.trans (pow_le_pow_right₀ (by linarith) (by omega))⟩)) le_rfl ?_
      have := ih.1
      refine (mul_le_mul_of_nonneg_right ((le_div_iff₀' two_pos).2 a2) (by positivity)).trans_eq ?_
      field_simp
      ring
  obtain ⟨n, hn⟩ := (((tendsto_pow_atTop_nhds_zero_of_lt_one one_half_pos.le one_half_lt_one).const_mul η).eventually_lt_const
    (by rw [mul_zero]; exact one_pos)).exists
  refine w622312 (st n) (g.2 k hk) ?_
  have : 4 * A ≤ A ^ 3 := by nlinarith [mul_nonneg (sub_nonneg.2 A2) (sq_nonneg (A + 1))]
  rw [pow_add]
  nlinarith

end w581521.w399875.w497977
