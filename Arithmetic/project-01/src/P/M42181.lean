import P.M97936

namespace w826873

variable {M V κ : Type} [AddCommGroup M] [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype κ] [DecidableEq κ]

omit [DecidableEq κ] in
theorem w439657 (a : κ → ℝ) {Q : ℕ} (Q₀ : Q ≠ 0) :
    ∃ q : ℕ, q ≠ 0 ∧ q ≤ Q ^ Fintype.card κ ∧ ∃ z : κ → ℤ, ∀ k, |q * a k - z k| < 1 / Q := by
  classical
  have w828684 : (0 : ℝ) < Q := Nat.cast_pos.2 (Nat.pos_of_ne_zero Q₀)
  have key : ∀ p q : ℕ, p < q → q < Q ^ Fintype.card κ + 1 →
      (∀ k, ⌊Q * Int.fract (p * a k)⌋ = ⌊Q * Int.fract (q * a k)⌋) →
      ∃ q : ℕ, q ≠ 0 ∧ q ≤ Q ^ Fintype.card κ ∧ ∃ z : κ → ℤ, ∀ k, |q * a k - z k| < 1 / Q :=
    fun p q hpq hq e => ⟨q - p, by omega, by omega, fun k => ⌊q * a k⌋ - ⌊p * a k⌋, fun k => by
      have := Int.abs_sub_lt_one_of_floor_eq_floor (e k).symm
      rw [← mul_sub, abs_mul, abs_of_pos w828684, ← lt_div_iff₀' w828684] at this
      convert this using 2
      rw [Nat.cast_sub hpq.le, Int.fract, Int.fract]
      push_cast
      ring⟩
  obtain ⟨p, hp, q, hq, w713276, e⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to
    (s := Finset.range (Q ^ Fintype.card κ + 1)) (t := Fintype.piFinset fun _ : κ => Finset.Ico (0 : ℤ) Q)
    (f := fun (q : ℕ) k => ⌊Q * Int.fract (q * a k)⌋) (by simp) fun q _ => by
      simp only [Finset.mem_coe, Fintype.mem_piFinset, Finset.mem_Ico]
      exact fun k => ⟨Int.floor_nonneg.2 (mul_nonneg w828684.le (Int.fract_nonneg _)),
        Int.floor_lt.2 (by simpa using mul_lt_of_lt_one_right w828684 (Int.fract_lt_one _))⟩
  rcases lt_or_gt_of_ne w713276 with h | h
  · exact key p q h (Finset.mem_range.1 hq) (congrFun e)
  · exact key q p h (Finset.mem_range.1 hp) (congrFun e.symm)

omit [DecidableEq κ] in
theorem w654520.w409602 {ι : M →+ V} {x : κ → M} {ρ K : ℕ} (h : w654520 ι x ρ)
    (hK : (2 * Fintype.card κ * ρ + 1) ^ Fintype.card κ ≤ K) (a : κ → ℝ) :
    ∃ q : ℕ, q ≠ 0 ∧ q ≤ K ∧ ∃ z : κ → ℤ, (∀ k, |q * a k - z k| < 1) ∧
      ‖(q : ℝ) • ∑ k, a k • ι (x k) - ι (∑ k, z k • x k)‖ ≤ 1 / 2 := by
  obtain ⟨q, q0, hq, z, hz⟩ := w439657 a (Nat.succ_ne_zero (2 * Fintype.card κ * ρ))
  push_cast at hz
  have p0 : (0 : ℝ) ≤ Fintype.card κ * ρ := by positivity
  refine ⟨q, q0, hq.trans hK, z, fun k => (hz k).trans_le ?_, ?_⟩
  · rw [div_le_one (by positivity)]
    linarith
  · have e : (q : ℝ) • ∑ k, a k • ι (x k) - ι (∑ k, z k • x k) = ∑ k, (q * a k - z k) • ι (x k) := by
      simp only [map_sum, map_zsmul, Finset.smul_sum, sub_smul, mul_smul, Int.cast_smul_eq_zsmul,
        Finset.sum_sub_distrib]
    rw [e]
    refine (norm_sum_le _ _).trans ((Finset.sum_le_card_nsmul _ _
      (1 / (2 * Fintype.card κ * ρ + 1) * ρ : ℝ) fun k _ => ?_).trans ?_)
    · rw [norm_smul]
      exact mul_le_mul (hz k).le (h.short k) (norm_nonneg _) (by positivity)
    · rw [nsmul_eq_mul, Finset.card_univ, one_div_mul_eq_div, ← mul_div_assoc,
        div_le_iff₀ (by positivity)]
      linarith

omit [DecidableEq κ] in
theorem w654520.w548407 {ι : M →+ V} {x : κ → M} {ρ : ℕ} (h : w654520 ι x ρ) {z z' : κ → ℤ}
    (e : ∑ k, z k • x k = ∑ k, z' k • x k) : z = z' := by
  have := congrArg ι e
  simp only [map_sum, map_zsmul, ← Int.cast_smul_eq_zsmul ℝ] at this
  funext k
  exact_mod_cast Fintype.linearIndependent_iffₛ.1 h.independent _ _ this k

omit [DecidableEq κ] in
theorem w654520.v434802 {ι : M →+ V} {x : κ → M} {ρ K : ℕ} (h : w654520 ι x ρ) (hι : v604456 ι)
    (hK : (2 * Fintype.card κ * ρ + 1) ^ Fintype.card κ ≤ K) (a : κ → ℝ) (k : κ) :
    |a k| ≤ 2 * K * ‖∑ j, a j • ι (x j)‖ := by
  rcases eq_or_ne (a k) 0 with h0 | h0
  · rw [h0, abs_zero]
    positivity
  obtain ⟨q, q0, hq, z, hz, hn⟩ := h.w409602 hK fun j => (a k)⁻¹ * a j
  have z0 : ∑ j, z j • x j ≠ 0 := fun e => by
    have h1 := hz k
    rw [h.w548407 (z := z) (z' := 0) (by simpa using e), inv_mul_cancel₀ h0] at h1
    simp [q0] at h1
  have h1 := hι _ z0
  have h2 := norm_sub_norm_le (ι (∑ j, z j • x j)) ((q : ℝ) • ∑ j, ((a k)⁻¹ * a j) • ι (x j))
  rw [norm_sub_rev] at h2
  simp only [mul_smul, ← Finset.smul_sum] at h2 hn
  rw [norm_smul, norm_smul, norm_inv, Real.norm_natCast, Real.norm_eq_abs] at h2
  have h3 : 1 / 2 ≤ q * (|a k|⁻¹ * ‖∑ j, a j • ι (x j)‖) := by linarith
  rw [mul_left_comm, le_inv_mul_iff₀ (abs_pos.2 h0)] at h3
  have h4 : (q : ℝ) ≤ K := by exact_mod_cast hq
  nlinarith [norm_nonneg (∑ j, a j • ι (x j))]

theorem w654520.w887413 {ι : M →+ V} {x : κ → M} {ρ K : ℕ} (h : w654520 ι x ρ) (hι : v604456 ι)
    (hK : (2 * Fintype.card κ * ρ + 1) ^ Fintype.card κ ≤ K) : ∃ c : M →+ κ → ℤ,
      (∀ m, K.factorial • m = ∑ k, c m k • x k) ∧ (∀ k, c (x k) = Pi.single k (K.factorial : ℤ)) ∧
        ∀ m k, |(c m k : ℝ)| ≤ (2 * K * K.factorial : ℕ) * ‖ι m‖ := by
  have ex : ∀ m, ∃ c : κ → ℤ, K.factorial • m = ∑ k, c k • x k := fun m => by
    obtain ⟨a, ha⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).1 (h.w223354 m)
    obtain ⟨q, q0, hq, z, -, hn⟩ := h.w409602 hK a
    rw [ha, Nat.cast_smul_eq_nsmul, ← map_nsmul, ← map_sub] at hn
    have e : q • m = ∑ k, z k • x k := sub_eq_zero.1 (by_contra fun w713276 => by linarith [hι _ w713276])
    obtain ⟨r, hr⟩ := Nat.dvd_factorial (Nat.pos_of_ne_zero q0) hq
    refine ⟨fun k => r * z k, ?_⟩
    rw [hr, mul_comm, mul_smul, e, Finset.smul_sum]
    simp [mul_smul]
  choose c hc using ex
  refine ⟨AddMonoidHom.mk' c fun m m' => h.w548407 ?_, hc, fun k => h.w548407 ?_, fun m k => ?_⟩
  · simp [← hc, add_smul, Finset.sum_add_distrib]
  · simp [← hc, Pi.single_apply]
  · have h1 := h.v434802 hι hK (fun k => (c m k : ℝ)) k
    have h2 := congrArg ι (hc m)
    simp only [map_sum, map_zsmul, map_nsmul, ← Int.cast_smul_eq_zsmul ℝ, ← Nat.cast_smul_eq_nsmul ℝ] at h2
    rw [← h2, norm_smul, Real.norm_natCast, ← mul_assoc] at h1
    exact_mod_cast h1

theorem w976084 {G : Matrix κ κ ℤ} (hG : G.det ≠ 0) {X t : ℕ} (hX : ∀ i j, |G i j| ≤ X)
    (ht : Fintype.card κ ≤ t) : ∃ G' : Matrix κ κ ℤ, G' * G = (t.factorial * (X + 1) ^ t).factorial • 1 := by
  have h1 : |G.det| ≤ (Fintype.card κ).factorial • (X : ℤ) ^ Fintype.card κ :=
    Matrix.det_le (abv := AbsoluteValue.abs) hX
  have h2 : G.det.natAbs ≤ t.factorial * (X + 1) ^ t := by
    refine le_trans ?_ (Nat.mul_le_mul (Nat.factorial_le ht)
      ((Nat.pow_le_pow_left X.le_succ _).trans (Nat.pow_le_pow_right X.succ_pos ht)))
    zify
    simpa using h1
  obtain ⟨r, hr⟩ := Int.natAbs_dvd.1
    (Int.natCast_dvd_natCast.2 (Nat.dvd_factorial (Int.natAbs_pos.2 hG) h2))
  refine ⟨r • G.adjugate, ?_⟩
  rw [Matrix.smul_mul, Matrix.adjugate_mul, smul_smul, mul_comm, ← hr, natCast_zsmul]

end w826873
