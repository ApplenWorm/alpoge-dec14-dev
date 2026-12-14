module

public import P.M10332

@[expose] public section

namespace w387988

open WeierstrassCurve

variable {K : Type} [Field K] {v : AbsoluteValue K ℝ}

private lemma w013920 (w573381 : IsNonarchimedean v) (n : ℕ) : v n ≤ 1 :=
  w573381.apply_natCast_le_one (by simp) (map_one v)

private lemma w620498 (w573381 : IsNonarchimedean v) (n : ℕ) (x : K) : v (n * x) ≤ v x := by
  rw [map_mul]
  exact mul_le_of_le_one_left (v.nonneg x) (w013920 w573381 n)

private lemma w827839 [IsAlgClosed K] {W W' : WeierstrassCurve K}
    (hΔ : W.Δ ≠ 0) (w870431 : W'.Δ ≠ 0) (hj : w420111 W = w420111 W') :
    ∃ C : VariableChange K, C • W = W' := by
  have : W.IsElliptic := ⟨hΔ.isUnit⟩
  have : W'.IsElliptic := ⟨w870431.isUnit⟩
  refine exists_variableChange_of_j_eq W W' ?_
  rwa [j_eq, j_eq, inv_mul_eq_div, inv_mul_eq_div]

open Classical in
private lemma w835504 (hV : w674825) (W : WeierstrassCurve K)
    (C : VariableChange K) {p : ℕ} (hp : p.Prime) (T : W.toAffine.Point) (hT : addOrderOf T = p) :
    ∃ T' : (C • W).toAffine.Point,
      addOrderOf T' = p ∧ w546650 W p T = w546650 (C • W) p T' := by
  obtain ⟨e, he⟩ := hV K W C
  have hT' : addOrderOf (e.symm T) = p := by rw [AddEquiv.addOrderOf_eq, hT]
  exact ⟨e.symm T, hT', by rw [← he p _ hp hT', e.apply_symm_apply]⟩

private lemma w892283 [CharZero K] (w573381 : IsNonarchimedean v) {a b : K}
    (hab : a ^ 3 - b ^ 2 = 1728) (ha : v (a ^ 3) ≤ 1) :
    ∃ W : WeierstrassCurve K, W.Δ = 6 ^ 12 ∧ w420111 W = a ^ 3 ∧ v W.b₂ ≤ 1 ∧ v W.b₄ ≤ 1 ∧
      v W.b₆ ≤ 1 ∧ v W.b₈ ≤ 1 := by
  have w350689 : v a ≤ 1 := by
    rwa [map_pow, pow_le_one_iff_of_nonneg (v.nonneg a) three_ne_zero] at ha
  have hb1 : v b ≤ 1 := by
    have h1728 : v (-1728 : K) ≤ 1 := by
      rw [map_neg_eq_map]
      exact_mod_cast w013920 w573381 1728
    have hb : v (b ^ 2) ≤ 1 := by
      rw [show b ^ 2 = a ^ 3 + -1728 by linear_combination -hab]
      exact (w573381 _ _).trans (max_le ha h1728)
    rwa [map_pow, pow_le_one_iff_of_nonneg (v.nonneg b) two_ne_zero] at hb
  let W : WeierstrassCurve K := ⟨0, 0, 0, -27 * a, -54 * b⟩
  have hΔ : W.Δ = 6 ^ 12 := by
    simp only [W, Δ, b₂, b₄, b₆, b₈]
    linear_combination 1259712 * hab
  refine ⟨W, hΔ, ?_, by simp [W, b₂], ?_, ?_, ?_⟩
  · rw [w420111, hΔ]
    simp only [W, c₄, b₂, b₄]
    ring
  · rw [show W.b₄ = -(54 * a) by simp only [W, b₄]; ring, map_neg_eq_map]
    exact (by exact_mod_cast w620498 w573381 54 a : v (54 * a) ≤ v a).trans w350689
  · rw [show W.b₆ = -(216 * b) by simp only [W, b₆]; ring, map_neg_eq_map]
    exact (by exact_mod_cast w620498 w573381 216 b : v (216 * b) ≤ v b).trans hb1
  · rw [show W.b₈ = -(729 * a ^ 2) by simp only [W, b₈]; ring, map_neg_eq_map]
    have h : v ((729 : ℕ) * a ^ 2) ≤ v (a ^ 2) := w620498 w573381 729 _
    rw [Nat.cast_ofNat, map_pow] at h
    refine h.trans ?_
    exact pow_le_one₀ (v.nonneg a) w350689

private lemma w627708 (w573381 : IsNonarchimedean v) {j : K} (hj : 1 < v j) :
    ∃ W : WeierstrassCurve K, W.Δ ≠ 0 ∧ w420111 W = j ∧ w689465 v W ∧ v W.b₈ = (v j)⁻¹ := by
  have hj0 : j ≠ 0 := by
    rintro rfl
    rw [map_zero] at hj
    linarith
  have w361038 : v (j - 1728) = v j := by
    have h : v (-1728 : K) < v j := by
      rw [map_neg_eq_map]
      exact (by exact_mod_cast w013920 w573381 1728 : v (1728 : K) ≤ 1).trans_lt hj
    rw [sub_eq_add_neg]
    exact w573381.add_eq_left_of_lt v.map_neg h
  have w579870 : j - 1728 ≠ 0 := by
    intro h
    rw [h, map_zero] at w361038
    linarith
  obtain ⟨τ, rfl⟩ : ∃ τ : K, τ⁻¹ + 1728 = j := ⟨(j - 1728)⁻¹, by rw [inv_inv, sub_add_cancel]⟩
  have w551961 : τ ≠ 0 := by
    rintro rfl
    simp at w579870
  have w079977 : v τ = (v (τ⁻¹ + 1728))⁻¹ := by rw [← w361038, add_sub_cancel_right, map_inv₀, inv_inv]
  have w589462 : v τ < 1 := by
    rw [w079977]
    exact inv_lt_one_of_one_lt₀ hj
  have w056324 : v (1 + 1296 * τ) = 1 := by
    have h : v (1296 * τ) < v 1 := by
      rw [map_one]
      exact (by exact_mod_cast w620498 w573381 1296 τ : v (1296 * τ) ≤ v τ).trans_lt w589462
    exact (w573381.add_eq_left_of_lt v.map_neg h).trans (map_one v)
  let W : WeierstrassCurve K := ⟨1, 0, 0, -36 * τ, -τ⟩
  have w960011 : W.b₈ = -τ * (1 + 1296 * τ) := by
    simp only [W, b₈]
    ring
  have w231257 : v W.b₈ = v τ := by rw [w960011, map_mul, map_neg_eq_map, w056324, mul_one]
  have w610478 : (τ⁻¹ + 1728) * τ = 1 + 1728 * τ := by rw [add_mul, inv_mul_cancel₀ w551961]
  have hΔ : W.Δ = (τ⁻¹ + 1728) ^ 2 * τ ^ 3 := by
    simp only [W, Δ, b₂, b₄, b₆, b₈]
    linear_combination (-τ * ((τ⁻¹ + 1728) * τ + 1 + 1728 * τ)) * w610478
  have hc₄ : W.c₄ = (τ⁻¹ + 1728) * τ := by
    simp only [W, c₄, b₂, b₄]
    linear_combination -w610478
  refine ⟨W, ?_, ?_, ⟨by simp [W, b₂], ?_, ?_, ?_, ?_⟩, w231257.trans w079977⟩
  · rw [hΔ]
    exact mul_ne_zero (pow_ne_zero _ hj0) (pow_ne_zero _ w551961)
  · rw [w420111, hΔ, hc₄]
    field_simp
  · rw [w231257, show W.b₄ = -(72 * τ) by simp only [W, b₄]; ring, map_neg_eq_map]
    exact_mod_cast w620498 w573381 72 τ
  · rw [w231257, show W.b₆ = -(4 * τ) by simp only [W, b₆]; ring, map_neg_eq_map]
    exact_mod_cast w620498 w573381 4 τ
  · rwa [w231257]
  · rw [w960011]
    refine mul_ne_zero (neg_ne_zero.mpr w551961) fun h ↦ ?_
    rw [h, map_zero] at w056324
    exact zero_ne_one w056324

theorem w277220 : w138197 := by
  intro hV hN hI K _ _ _ v W w573381 hΔ p T hp hp3 hT
  refine ⟨fun hj ↦ ?_, fun hj ↦ ?_⟩
  · obtain ⟨u, hu⟩ := IsAlgClosed.exists_pow_nat_eq W.Δ (by norm_num : 0 < 12)
    have h4 : (u ^ 4) ^ 3 = W.Δ := by rw [← hu]; ring
    have w911673 : (u ^ 6) ^ 2 = W.Δ := by rw [← hu]; ring
    have ha : (W.c₄ / u ^ 4) ^ 3 = w420111 W := by rw [w420111, div_pow, h4]
    have hab : (W.c₄ / u ^ 4) ^ 3 - (W.c₆ / u ^ 6) ^ 2 = 1728 := by
      rw [div_pow, div_pow, h4, w911673, div_sub_div_same, ← W.c_relation, mul_div_cancel_right₀ _ hΔ]
    obtain ⟨W', w870431, hj', hb₂, w207071, w788767, w960011⟩ := w892283 w573381 hab (by rwa [ha])
    have w814731 : W'.Δ ≠ 0 := by
      rw [w870431]
      exact pow_ne_zero _ (by norm_num)
    obtain ⟨C, rfl⟩ := w827839 hΔ w814731 (hj'.trans ha).symm
    obtain ⟨T', hT', hR⟩ := w835504 hV W C hp T hT
    calc v 6 ^ (12 * (p - 1)) = v (C • W).Δ ^ (p - 1) := by rw [w870431, map_pow, ← pow_mul]
      _ ≤ v (w546650 W p T) := hR ▸ hI K v (C • W) w573381 w814731 hb₂ w207071 w788767 w960011 p T' hp hp3 hT'
  · obtain ⟨W', w870431, hj', hN', w960011⟩ := w627708 w573381 hj
    obtain ⟨C, rfl⟩ := w827839 hΔ w870431 hj'.symm
    obtain ⟨T', hT', hR⟩ := w835504 hV W C hp T hT
    have hj0 : 0 < v (w420111 W) ^ (p - 1) := pow_pos (by linarith) _
    rw [hR]
    rcases hN K v (C • W) w573381 hN' p T' hp hp3 hT' with h | h <;> rw [w960011, inv_pow] at h
    · exact Or.inl (by simpa only [one_mul] using (le_mul_inv_iff₀ hj0).mp h)
    · exact Or.inr (by rw [h, inv_mul_cancel₀ hj0.ne'])

end w387988
