import Mathlib
set_option autoImplicit false

namespace w675311.B.w339835
variable {K F : Type} [Field K] [Field F]

theorem v485645 (B : Subring K) (φ : B →+* F) {v : AbsoluteValue F ℝ} (h : IsNonarchimedean v) :
    ∃ O : ValuationSubring K, ∀ a : B, (a.1 ∈ O ↔ v (φ a) ≤ 1) ∧ (O.valuation a < 1 ↔ v (φ a) < 1) := by
  let R : Subring K :=
    { carrier := {k | ∃ a b : B, k * b = a ∧ 0 < v (φ b) ∧ v (φ a) ≤ v (φ b)}
      mul_mem' := fun ⟨a, b, p, q, r⟩ ⟨a', b', p', q', r'⟩ => ⟨a * a', b * b', by push_cast; rw [← p, ← p']; ring, by simpa using mul_pos q q',
        by simpa using mul_le_mul r r' (v.nonneg _) q.le⟩
      one_mem' := ⟨1, 1, by simp⟩
      add_mem' := fun ⟨a, b, p, q, r⟩ ⟨a', b', p', q', r'⟩ => ⟨a * b' + b * a', b * b', by push_cast; rw [← p, ← p']; ring, by simpa using mul_pos q q',
        by rw [map_add]; exact (h _ _).trans (max_le (by simp only [map_mul]; gcongr) (by simp only [map_mul]; gcongr))⟩
      zero_mem' := ⟨0, 1, by simp⟩
      neg_mem' := fun ⟨a, b, p, q, r⟩ => ⟨-a, b, by simp [p], q, by simpa using r⟩ }
  let P : Ideal R :=
    { carrier := {k | ∃ a b : B, k.1 * b = a ∧ v (φ a) < v (φ b)}
      add_mem' := fun ⟨a, b, p, r⟩ ⟨a', b', p', r'⟩ => ⟨a * b' + b * a', b * b', by push_cast; rw [← p, ← p']; ring, by
        have q := (v.nonneg _).trans_lt r
        have q' := (v.nonneg _).trans_lt r'
        rw [map_add]
        exact (h _ _).trans_lt (max_lt (by simp only [map_mul]; gcongr) (by simp only [map_mul]; gcongr))⟩
      zero_mem' := ⟨0, 1, by simp⟩
      smul_mem' := fun ⟨c, a, b, p, q, r⟩ k ⟨a', b', p', r'⟩ => ⟨a * a', b * b', (mul_mul_mul_comm c k b b').trans (congrArg₂ _ p p'),
        by simpa using mul_lt_mul' r r' (v.nonneg _) q⟩ }
  obtain ⟨O, o, p⟩ := P.image_subset_nonunits_valuationSubring ((Ideal.ne_top_iff_one _).2 fun ⟨a, b, e, r⟩ =>
    r.ne (by rw [show a = b from Subtype.ext (e.symm.trans (one_mul _))]))
  have k : ∀ (c : K) (a b : B), c * b = a → v (φ a) < v (φ b) → O.valuation c < 1 := fun c a b e r =>
    O.mem_nonunits_iff.1 (p ⟨⟨c, a, b, e, (v.nonneg _).trans_lt r, r.le⟩, ⟨a, b, e, r⟩, rfl⟩)
  have n : ∀ a : B, 1 ≤ v (φ a) → a.1 ≠ 0 := fun a r z => by rw [show a = 0 from Subtype.ext z] at r; norm_num at r
  refine ⟨O, fun a => ⟨⟨fun m => le_of_not_gt fun r => ?_, fun r => o ⟨a, 1, mul_one _, by simp, by simpa using r⟩⟩,
    fun m => lt_of_not_ge fun r => ?_, fun r => k _ a 1 (mul_one _) (by simpa using r)⟩⟩
  · have := k _ 1 a (inv_mul_cancel₀ (n a r.le)) (by simpa using r)
    rw [map_inv₀, inv_lt_one₀ (O.valuation.pos_iff.2 (n a r.le))] at this
    exact this.not_ge ((O.valuation_le_one_iff _).2 m)
  · have := (O.valuation_le_one_iff _).2 (o ⟨1, a, inv_mul_cancel₀ (n a r), one_pos.trans_le r, by simpa using r⟩)
    rw [map_inv₀, inv_le_one₀ (O.valuation.pos_iff.2 (n a r))] at this
    exact m.not_ge this

theorem w700363 [CharZero K] {O : ValuationSubring K} (h : ∀ n : ℕ, 0 < n → ¬ O.valuation n < 1) (a : ℚ) : algebraMap ℚ K a ∈ O := by
  rw [eq_ratCast, Rat.cast_def, ← O.valuation_le_one_iff, map_div₀]
  exact div_le_one_of_le₀ (((O.valuation_le_one_iff _).2 (intCast_mem O _)).trans (not_lt.1 (h _ a.pos))) zero_le

theorem v651521 {O : ValuationSubring K} {a : K} (n : a ≠ 0) : O.valuation a⁻¹ < 1 ↔ a ∉ O := by
  rw [map_inv₀, inv_lt_one₀ (O.valuation.pos_iff.2 n), ← O.valuation_le_one_iff, not_le]

theorem v791575 {O : ValuationSubring K} {a : K} (n : a ≠ 0) : O.valuation a = 1 ↔ a ∈ O ∧ a⁻¹ ∈ O := by
  rw [← O.valuation_le_one_iff, ← O.valuation_le_one_iff, map_inv₀, inv_le_one₀ (O.valuation.pos_iff.2 n), le_antisymm_iff]

theorem v447657 (v : AbsoluteValue F ℝ) {α : Type} [Fintype α] {f : α → F} {C : ℝ} {n : ℕ} (c : 0 ≤ C) (e : Fintype.card α ≤ n) (h : ∀ i, v (f i) ≤ C) : v (∑ i, f i) ≤ n * C :=
  (v.sum_le _ _).trans ((Finset.sum_le_card_nsmul _ _ C fun i _ => h i).trans (by rw [nsmul_eq_mul]; gcongr; exact e))
end w675311.B.w339835
