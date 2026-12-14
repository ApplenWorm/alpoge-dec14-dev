import P.M43680
import P.M59845
import P.M90350
import P.M32496
import P.M43675
import P.M59653
import P.M46177

set_option autoImplicit false
noncomputable section
namespace w228282.w205746
open Matrix Complex NumberField w228282.w642562
open w230523 (v407895 w142498 w011396 v099498 w062698 w385834 w704041 Std w971331 w755921 IsRat w277309 w343542 w707904 v721114 v040221)
variable {ι : Type} [Fintype ι] [DecidableEq ι] {E : Matrix ι ι ℤ} {J : Matrix ι ι ℝ} {θ : (ι → ℝ) → ℂ}

theorem w682405 (t : ℝ) : ‖w230523.w221971 t‖ = 1 := by simp [w230523.w221971, norm_exp]
theorem w335586 (t : ℝ) : w230523.w221971 t ≠ 0 := exp_ne_zero _
theorem w849857 : w230523.w221971 0 = 1 := by simp [w230523.w221971]
theorem w883849 (y z : ι → ℝ) (f : (ι → ℝ) → ℂ) : w062698 E y (w062698 E z f) = w230523.w221971 (v407895 E z y / 2) • w062698 E (y + z) f :=
  (w230523.w039942 ι E 0).1 y z f
omit [Fintype ι] [DecidableEq ι] in
theorem w989142 (N : ℕ) (x y : ι → ℤ) : v099498 N (x + y) = v099498 N x + v099498 N y := funext fun i => by simp [v099498, add_div]
omit [Fintype ι] [DecidableEq ι] in
theorem w875652 {N : ℕ} (h : 0 < N) (M : ℕ) (x : ι → ℤ) : v099498 (N * M) (N • x) = v099498 M x := funext fun i => by
  simp [v099498, mul_div_mul_left _ _ (show (N : ℝ) ≠ 0 by positivity)]
omit [Fintype ι] [DecidableEq ι] in
theorem w981806 (x : ι → ℤ) : v099498 1 x = w011396 x := funext fun i => by simp [v099498, w011396]
omit [Fintype ι] [DecidableEq ι] in
theorem w398467 {N : ℕ} (h : 0 < N) (x : ι → ℤ) : v099498 N (N • x) = w011396 x := by rw [← w981806, ← w875652 h 1, mul_one]
omit [DecidableEq ι] in
theorem w449014 {N : ℕ} {σ : ℂ → ℂ} {u w c} (H : w109801 E θ N σ u w c) (a b : ι → ℤ) :
    σ (w230523.w221971 (v407895 E (v099498 N a) (v099498 N b) / 2)) = w230523.w221971 (v407895 E (v099498 N (u *ᵥ a)) (v099498 N (u *ᵥ b)) / 2) := by
  simpa only [w228282.w221971, w230523.w221971, ofReal_div, ofReal_ofNat] using H.2 a b
omit [DecidableEq ι] in
theorem w006831 (y : ι → ℝ) (s : ℂ) : w062698 E y (s • θ) = s • w062698 E y θ := funext fun p => mul_left_comm _ _ _
omit [DecidableEq ι] in
theorem w217820 (E : Matrix ι ι ℤ) (N : ℕ) (a b : ι → ℤ) :
    w230523.w221971 (v407895 E (v099498 N a) (v099498 N b) / 2) = exp (2 * Real.pi * I / (2 * N ^ 2 : ℕ)) ^ (a ⬝ᵥ E *ᵥ b) := by
  have : v407895 E (v099498 N a) (v099498 N b) = (a ⬝ᵥ E *ᵥ b : ℤ) / N ^ 2 := by
    simp only [v407895, v099498, dotProduct, mulVec, map_apply, Int.cast_sum, Int.cast_mul, Finset.mul_sum, Finset.sum_div]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  rw [← exp_int_mul, this, w230523.w221971]
  congr 1
  push_cast
  ring

omit [DecidableEq ι] in
theorem w645941 {N : ℕ} (h : 0 < N) {a a' b b' : ι → ℤ} (ha : v040221 N a = v040221 N a') (hb : v040221 N b = v040221 N b') :
    w230523.w221971 (v407895 E (v099498 N a) (v099498 N b) / 2) = w230523.w221971 (v407895 E (v099498 N a') (v099498 N b') / 2) := by
  have z := isPrimitiveRoot_exp (2 * N ^ 2) (by positivity)
  rw [w217820, w217820, ← div_eq_one_iff_eq (zpow_ne_zero _ (exp_ne_zero _)), ← zpow_sub₀ (exp_ne_zero _),
    z.zpow_eq_one_iff_dvd, ← ZMod.intCast_eq_intCast_iff_dvd_sub]
  have e : ∀ a : ι → ℤ, ∀ i, (a i : ZMod (2 * N ^ 2)) = v040221 N a i := fun _ _ => rfl
  simp only [dotProduct, mulVec, Int.cast_sum, Int.cast_mul, e, ha, hb]

theorem w216860 (T : w385834 E J θ) {N : ℕ} (h : 0 < N) (a l : ι → ℤ) :
    ∃ z : ℂ, z ^ (2 * N) = 1 ∧ w062698 E (v099498 N a) θ = z • w062698 E (v099498 N (a + N • l)) θ := by
  have p := w230523.D.w897423 E one_pos h l a
  have e := w883849 (E := E) (v099498 N a) (w011396 l) θ
  rw [w989142, w398467 h]
  rw [one_mul, w981806] at p
  obtain t | t := T.w443008 l <;> rw [t] at e
  · exact ⟨_, p, e⟩
  · exact ⟨_, ((even_two_mul N).neg_pow _).trans p, by rw [neg_smul, ← e, ← neg_one_smul ℂ θ, w006831]; simp⟩

theorem w601138 (T : w385834 E J θ) {N : ℕ} (h : 0 < N) (a : ι → ℤ) :
    ∃ (z : ℂ) (c : ι → Fin N), z ^ (2 * N) = 1 ∧ ∀ p, w062698 E (v099498 N a) θ p = z * v510590 E θ N p c := by
  have : ∀ i, ∃ (c : Fin N) (m : ℤ), a i + N * m = (c : ℕ) := fun i => by
    have := Int.emod_nonneg (a i) (show (N : ℤ) ≠ 0 by omega)
    have := Int.emod_lt_of_pos (a i) (show (0 : ℤ) < N by omega)
    exact ⟨⟨(a i % N).toNat, by omega⟩, -(a i / N), by rw [Int.toNat_of_nonneg (by omega), Int.emod_def]; ring⟩
  choose c m hc using this
  obtain ⟨z, w617143, e⟩ := w216860 T h a m
  exact ⟨z, c, w617143, fun p => by rw [e, v510590, ← funext hc]; rfl⟩

theorem w601184 (T : w385834 E J θ) {N : ℕ} (h : 0 < N) {a a' : ι → ℤ} (ha : v040221 N a = v040221 N a') :
    w062698 E (v099498 N a) θ = w062698 E (v099498 N a') θ := by
  choose m hm using fun i => (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).1 (congrFun ha i)
  have e0 : w062698 E (w011396 (N • m)) (w062698 E (w011396 (N • m)) θ) = θ := by
    obtain t | t := T.w443008 (N • m) <;> rw [t]
    exacts [t, by rw [← neg_one_smul ℂ θ, w006831, t]; simp]
  have e1 : w011396 (N • m) = v099498 N (N • N • m) := by rw [← w981806, ← w875652 h, mul_one]
  have r : ∀ b, w230523.w221971 (v407895 E (v099498 N (N • N • m + N • N • m)) (v099498 N b) / 2) = 1 := fun b => by
    rw [w645941 h (a' := 0) (funext fun i => (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).2 ⟨-m i, by simp; ring⟩) rfl,
      w217820, zero_dotProduct, zpow_zero]
  have s : v407895 E (w011396 (N • m)) (w011396 (N • m)) = 0 := by
    have : (E.map (Int.cast : ℤ → ℝ))ᵀ = -E.map Int.cast := by rw [← transpose_map, T.w455305.w313531, Matrix.map_neg _ Int.cast_neg]
    rw [← add_self_eq_zero]
    nth_rw 1 [v407895, dotProduct_mulVec, ← mulVec_transpose, this, neg_mulVec, dotProduct_comm, dotProduct_neg]
    exact neg_add_cancel _
  rw [w883849, s, zero_div, w849857, one_smul, e1, ← w989142] at e0
  conv_lhs => rw [← e0, w883849, r, one_smul, ← w989142]
  congr 2
  ext i
  have := hm i
  simp only [Pi.add_apply, Pi.smul_apply]
  simp only [nsmul_eq_mul]
  push_cast at this
  linear_combination -this

theorem w645571 {Γ : Type} [LinearOrderedCommGroupWithZero Γ] (ν : ℂ →*₀ Γ) {z : ℂ} {n : ℕ} (h : n ≠ 0)
    (hz : z ^ n = 1) : ν z = 1 :=
  (pow_eq_one_iff_of_nonneg zero_le h).1 ((map_pow _ _ _).symm.trans ((congrArg _ hz).trans (map_one _)))

theorem w510856 {κ κ' : Type} [Fintype κ] [Fintype κ'] {x : κ → ℂ} {y : κ' → ℂ}
    (h : ∀ i, ∃ (z : ℂ) (n : ℕ) (j : κ'), n ≠ 0 ∧ z ^ n = 1 ∧ x i = z * y j) : Le 0 x y := fun Γ _ ν t _ => by
  rw [pow_zero, one_mul]
  refine Finset.sup_le fun i _ => ?_
  obtain ⟨z, n, j, n0, w617143, e⟩ := h i
  rw [e, map_mul, w645571 ν n0 w617143, one_mul]
  exact Finset.le_sup (f := fun i => ν (y i)) (Finset.mem_univ j)

theorem w047995 {κ : Type} [Fintype κ] {x : κ → ℂ} (h : w851393 x) : x ≠ 0 ∧ ∃ s : ℂ, s ≠ 0 ∧ w123946 (s • x) := by
  obtain ⟨t, K, _, y, s, s0, w253539, e, -⟩ := h
  refine ⟨fun h => w253539 (funext fun i => Subtype.ext ((mul_eq_zero.1 ((e i).symm.trans (congrFun h i))).resolve_left s0)),
    s⁻¹, inv_ne_zero s0, fun i => ?_⟩
  rw [Pi.smul_apply, e, smul_eq_mul, inv_mul_cancel_left₀ s0]
  exact IntermediateField.isAlgebraic_iff.1 (Algebra.IsAlgebraic.isAlgebraic (y i))

theorem w225417 (k K : w870640) [NumberField k] [NumberField K] [IsGalois ℚ K] (le : k ≤ K) {A : Type} [Group A] [Finite A]
    (S : Submonoid ((K ≃ₐ[ℚ] K) × A)) (h : ∀ σ : K ≃ₐ[ℚ] K, (∀ x : K, x.1 ∈ k → σ x = x) → ∃ a, (σ, a) ∈ S) :
    ∃ G : Subgroup ((K ≃ₐ[ℚ] K) × A), (∀ γ ∈ G, γ ∈ S) ∧
      Module.finrank ℚ K ≤ Module.finrank ℚ k * Nat.card ((MonoidHom.fst _ _).comp G.subtype).range := by
  refine ⟨⟨S, fun {x} hx => Submonoid.powers_le.2 hx
    ((isOfFinOrder_of_finite x).mem_powers_iff_mem_zpowers.2 (inv_mem (Subgroup.mem_zpowers x)))⟩, fun _ h => h, ?_⟩
  rw [← Module.finrank_mul_finrank ℚ (IntermediateField.restrict le) K,
    ← (IntermediateField.restrictAlgEquiv le).toLinearEquiv.finrank_eq, ← IsGalois.card_fixingSubgroup_eq_finrank]
  refine Nat.mul_le_mul_left _ (Subgroup.card_le_of_le fun σ hσ => ?_)
  obtain ⟨a, ha⟩ := h σ fun x hx => hσ ⟨x, (IntermediateField.mem_restrict le x).2 hx⟩
  exact ⟨⟨_, ha⟩, rfl⟩

end w228282.w205746
