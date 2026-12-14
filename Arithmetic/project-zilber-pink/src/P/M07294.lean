import P.M37828

set_option autoImplicit false
noncomputable section
namespace w581521.w260169
open Metric Filter Topology Set Matrix Complex Pointwise
variable {n : ℕ}

theorem w543616 : Measurable fun (g : Fin n → Fin n → ℝ) (i j : Fin n) => (of g)⁻¹ i j := by
  have c : Continuous (of : (Fin n → Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ) := continuous_id
  refine measurable_pi_iff.2 fun i => measurable_pi_iff.2 fun j => ?_
  simp only [Matrix.inv_def, Ring.inverse_eq_inv', Matrix.smul_apply, smul_eq_mul]
  exact c.matrix_det.measurable.inv.mul (c.matrix_adjugate.matrix_elem i j).measurable
theorem w536605 {A B : Fin n → Fin n → ℝ} {r : ℝ} (h : 0 ≤ r) : A ∈ closedBall B r ↔ ∀ i j, |A i j - B i j| ≤ r := by
  simp [dist_pi_le_iff h, Real.dist_eq]
theorem v469795 (P : Submonoid (Matrix (Fin n) (Fin n) ℝ)) :
    (𝓝 (1 : P)).HasBasis (0 < ·) fun r : ℝ => {u | ∀ i j, |(u.1 - 1) i j| ≤ r} := by
  rw [nhds_subtype_eq_comap]
  exact ((nhds_basis_closedBall (α := Fin n → Fin n → ℝ) (x := (1 : Matrix (Fin n) (Fin n) ℝ))).comap
    (Subtype.val : P → Matrix (Fin n) (Fin n) ℝ)).congr (fun _ => Iff.rfl) fun r h => Set.ext fun u => w536605 h.le
theorem w098123 (Q : Matrix (Fin n) (Fin n) ℝ) {K : Set (Fin n → ℝ)} (hK : IsCompact K) : ∃ C : ℝ, ∀ r, 0 ≤ r →
    ∀ u : Matrix (Fin n) (Fin n) ℝ, (∀ i j, |u i j| ≤ r) → ∀ x ∈ K, (u *ᵥ x) ⬝ᵥ Q *ᵥ (u *ᵥ x) ≤ C * r ^ 2 := by
  have c : Continuous fun p : (Fin n → Fin n → ℝ) × (Fin n → ℝ) => of p.1 *ᵥ p.2 :=
    Continuous.matrix_mulVec continuous_fst continuous_snd
  obtain ⟨C, hC⟩ := ((isCompact_closedBall (0 : Fin n → Fin n → ℝ) 1).prod hK).bddAbove_image
    (c.dotProduct ((continuous_const (y := Q)).matrix_mulVec c)).continuousOn
  refine ⟨C, fun r h u hu x hx => ?_⟩
  obtain ⟨w, hw, e⟩ : (u : Fin n → Fin n → ℝ) ∈ r • closedBall (0 : Fin n → Fin n → ℝ) 1 := by
    rw [smul_unitClosedBall_of_nonneg h]; exact (w536605 h).2 (by simpa using hu)
  obtain rfl : r • of w = u := e
  have := mul_le_mul_of_nonneg_right (hC ⟨(w, x), ⟨hw, hx⟩, rfl⟩) (sq_nonneg r)
  simp only [smul_mulVec, mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul]
  linarith
theorem w539224 {a b C : ℝ} (h1 : 1 ≤ C) (h0 : 0 ≤ b) (h : a ≤ C * b ^ 2) : √a ≤ C * b :=
  Real.sqrt_le_iff.2 ⟨by positivity, h.trans (by rw [mul_pow]; gcongr; nlinarith)⟩
theorem w164983 {P : ℝ → Prop} (h : ∀ᶠ τ in 𝓝[>] 0, P τ) : ∃ c : ℕ, ∀ k ≥ c, ∃ τ > 0, P τ ∧ k * τ ^ 2 = 1 ∧ 1 / k = τ ^ 2 := by
  obtain ⟨c, hc⟩ := eventually_atTop.1 (((tendsto_inv_atTop_nhdsGT_zero.comp (Real.tendsto_sqrt_atTop.comp
    tendsto_natCast_atTop_atTop)).eventually h).and (eventually_gt_atTop 0))
  refine ⟨c, fun k hk => ?_⟩
  have : (0 : ℝ) < k := Nat.cast_pos.2 (hc k hk).2
  have e : (√(k : ℝ))⁻¹ ^ 2 = (k : ℝ)⁻¹ := by rw [inv_pow, Real.sq_sqrt this.le]
  exact ⟨(√k)⁻¹, by positivity, (hc k hk).1, by rw [e, mul_inv_cancel₀ this.ne'], by rw [e, one_div]⟩
theorem v224196 {J : Matrix (Fin n) (Fin n) ℝ} {t : Fin 2 → Matrix (Fin n) (Fin n) ℝ} (h3 : J ^ 3 = -J) (hc : ∀ i, Commute (t i) J)
    (h1 : ∀ i, t i * t i = 1) (H : ∀ v, (∃ w, J *ᵥ w = v) → v + t 0 *ᵥ v + (v + t 1 *ᵥ v) = 0 → v = 0)
    {P : Matrix (Fin n) (Fin n) ℂ} (hP : P = (2 : ℂ)⁻¹ • (I • J.map ofReal - J.map ofReal ^ 2)) {ξ : Fin n → ℂ}
    (h : P *ᵥ ξ = ξ) : ∃ z : Fin 2 → Fin n → ℂ, (∀ i, P *ᵥ z i = z i ∧ (t i).map ofReal *ᵥ z i = z i) ∧ z 0 + z 1 = ξ := by
  have h4 : (1 + J ^ 2) * J ^ 2 = 0 := by
    rw [add_mul, one_mul, ← pow_add, pow_succ J 3, h3, neg_mul, ← sq, add_neg_cancel]
  have w908345 : Commute (1 + t 0 + (1 + t 1)) J :=
    ((Commute.one_left J).add_left (hc 0)).add_left ((Commute.one_left J).add_left (hc 1))
  have u : IsUnit (1 + J ^ 2 - (1 + t 0 + (1 + t 1)) * J ^ 2) := mulVec_injective_iff_isUnit.1
    ((injective_iff_map_eq_zero (mulVecLin _)).2 fun v (w573381 : _ *ᵥ v = 0) => by
      have e : (1 + J ^ 2) *ᵥ v = 0 := by
        have := congrArg ((1 + J ^ 2) *ᵥ ·) w573381
        simp only [mulVec_mulVec, mulVec_zero] at this
        rwa [(w908345.pow_right 2).eq, mul_sub, ← mul_assoc, mul_add _ 1, h4, zero_mul, mul_one, add_zero, sub_zero] at this
      have e' : J ^ 2 *ᵥ v = -v := by rw [add_mulVec, one_mulVec] at e; exact eq_neg_of_add_eq_zero_right e
      rw [sub_mulVec, e, ← mulVec_mulVec, e', mulVec_neg, zero_sub, neg_neg] at w573381
      exact H v ⟨-(J *ᵥ v), by rw [mulVec_neg, mulVec_mulVec, ← sq, e', neg_neg]⟩ (by simpa only [add_mulVec, one_mulVec] using w573381))
  let φ := (ofRealHom.mapMatrix : Matrix (Fin n) (Fin n) ℝ →+* Matrix (Fin n) (Fin n) ℂ)
  have w593578 : ∀ A, Commute A J → Commute (φ A) P := fun A a =>
    hP ▸ (((a.map φ).smul_right I).sub_right ((a.map φ).pow_right 2)).smul_right _
  have w030712 : φ J ^ 3 = -φ J := by rw [← map_pow, h3, map_neg]
  have w372653 : φ J ^ 2 * P = -P := by
    change _ = _ • (I • φ J - φ J ^ 2) at hP
    rw [hP, mul_smul_comm, mul_sub, mul_smul_comm, ← pow_succ, ← pow_add, pow_succ (φ J) 3, w030712, neg_mul, ← sq, ← smul_neg (2 : ℂ)⁻¹,
      smul_neg, neg_sub_neg, neg_sub]
  have u' := u.map φ
  obtain ⟨w, rfl⟩ := mulVec_surjective_iff_isUnit.2 u' ξ
  have w857491 : P *ᵥ w = w := mulVec_injective_iff_isUnit.2 u' (by
    rw [mulVec_mulVec, (w593578 _ ((((Commute.one_left J).add_left ((Commute.refl J).pow_left 2))).sub_left
      (w908345.mul_left ((Commute.refl J).pow_left 2)))).eq, ← mulVec_mulVec, h])
  have w500984 : φ J ^ 2 *ᵥ w = -w := by rw [← w857491, mulVec_mulVec, w372653, neg_mulVec]
  refine ⟨fun i => w + φ (t i) *ᵥ w, fun i => ⟨?_, ?_⟩, ?_⟩
  · rw [mulVec_add, mulVec_mulVec, ← (w593578 _ (hc i)).eq, ← mulVec_mulVec, w857491]
  · change φ (t i) *ᵥ _ = _
    rw [mulVec_add, mulVec_mulVec, ← map_mul, h1, map_one, one_mulVec, add_comm]
  · simp only [map_sub, map_add, map_mul, map_pow, map_one, sub_mulVec, add_mulVec, one_mulVec, ← mulVec_mulVec, w500984, mulVec_neg]
    abel
end w581521.w260169
