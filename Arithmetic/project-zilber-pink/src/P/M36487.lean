module
public import P.M07334
public import P.M48425
public import P.M54921
public import P.M10682

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace w883580.Field.v690086.w701817
open w357961 w357961.w080701 w903466 w883580.Field w883580.Field.v690086

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {w : w178017 L} {ω : v052466} {Y : ℕ} {ζ : ℝ}
  (T : w.w874671 ω Y ζ)


theorem w063151 (β : L ≃ₐ[ℚ] L) {H' : ℕ} (j : w.D → Fin H') (c : w.D) :
    (w.v072991 β).repr (w.w418732 β j) c = (((j c : ℕ) + 1 : ℕ) : ℤ) := by
  rw [w178017.w418732, Module.Basis.repr_sum_self]

theorem w039682 (β : L ≃ₐ[ℚ] L) {H' : ℕ} (j : w.D → Fin H') (hc : 0 ≤ w.w809109) :
    NumberField.house ((w.w418732 β j : 𝓞 L) : L) ≤ w.w809109 * (Fintype.card w.D * H') := by
  refine (w.w949725.house β (w.w418732 β j)).2.trans ?_
  gcongr
  calc ∑ c, (|((w.v072991 β).repr (w.w418732 β j) c : ℝ)|) ≤ ∑ _c : w.D, (H' : ℝ) := by
        refine Finset.sum_le_sum fun c _ => ?_
        rw [w063151]
        have hj : (j c : ℕ) + 1 ≤ H' := (j c).isLt
        push_cast
        rw [abs_of_nonneg (by positivity)]
        exact_mod_cast hj
    _ = Fintype.card w.D * H' := by simp

theorem w857608 (β : L ≃ₐ[ℚ] L) {H' : ℕ} (j : w.D → Fin H') (hc : 0 ≤ w.w809109)
    (hd : (Fintype.card w.D : ℝ) ≤ w.w809109) :
    NumberField.house ((T.m₀ : L) * (w.w418732 β j : L)) ≤ w.w809109 ^ 3 * H' := by
  rw [NumberField.house_nat_mul]
  have hu := w039682 (w := w) β j hc
  have hH : (0 : ℝ) ≤ H' := Nat.cast_nonneg _
  calc (T.m₀ : ℝ) * NumberField.house ((w.w418732 β j : 𝓞 L) : L)
        ≤ w.w809109 * (w.w809109 * (Fintype.card w.D * H')) := mul_le_mul T.w037656 hu (NumberField.house_nonneg _) hc
    _ ≤ w.w809109 * (w.w809109 * (w.w809109 * H')) := by gcongr
    _ = w.w809109 ^ 3 * H' := by ring

theorem w637071 : NumberField.house ((T.H : 𝓞 L) : L) ≤ w.w809109 * w.w962793 Y := by
  unfold NumberField.house
  exact (NumberField.canonicalEmbedding.norm_le_iff _ _).2 fun φ => (T.emb φ).2

theorem w165560 (β : L ≃ₐ[ℚ] L) {H' : ℕ} (b : Bool × (w.D → Fin H')) :
    ((T.v272779 (w.w716396 β b) : 𝓞 L) : L) =
      (if b.1 then (T.H : L) else 0) + (T.m₀ : L) * (w.w418732 β b.2 : L) := by
  obtain ⟨w747348, w583709⟩ := b
  cases w747348 <;> simp [w178017.w874671.v272779, w178017.w716396]

theorem w401920 (β : L ≃ₐ[ℚ] L) {S : ℝ} (hc1 : 100 ≤ w.w809109) (hd : (Fintype.card w.D : ℝ) ≤ w.w809109)
    (hζ : ζ ≤ S⁻¹ ^ 300) (hS : 100 ≤ S) (h3 : 3 * w.w809109 ^ 2 * w.w481891 Y S ≤ w.w962793 Y)
    (h2 : 2 * w.w809109 * w.w962793 Y ≤ (Y : ℝ) ^ 2) (b : Bool × (w.D → Fin (w.w481891 Y S))) :
    NumberField.house ((T.v272779 (w.w716396 β b) : 𝓞 L) : L) ≤ (Y : ℝ) ^ 2 := by
  have hc : 0 ≤ w.w809109 := by linarith
  have hr : 0 ≤ w.w962793 Y := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have w652731 : 0 ≤ w.w809109 * w.w962793 Y := mul_nonneg hc hr
  have hm := w857608 T β b.2 hc hd
  have w977972 : w.w809109 * (3 * w.w809109 ^ 2 * w.w481891 Y S) ≤ w.w809109 * w.w962793 Y := mul_le_mul_of_nonneg_left h3 hc
  have hm' : w.w809109 ^ 3 * (w.w481891 Y S : ℝ) ≤ w.w809109 * w.w962793 Y / 3 := by nlinarith
  rw [w165560]
  obtain ⟨w747348, w583709⟩ := b
  cases w747348
  · simp only [Bool.false_eq_true, if_false, zero_add]
    linarith
  · simp only [if_true]
    have hH := w637071 T
    have w081924 := NumberField.house_add_le ((T.H : 𝓞 L) : L) ((T.m₀ : L) * (w.w418732 β w583709 : L))
    linarith

theorem w537845 (β : L ≃ₐ[ℚ] L) {S : ℝ} (hc1 : 100 ≤ w.w809109) (hd : (Fintype.card w.D : ℝ) ≤ w.w809109)
    (hS : 100 ≤ S) (hc : w.w809109 ^ 10 ≤ S) (h3 : 3 * w.w809109 ^ 2 * w.w481891 Y S ≤ w.w962793 Y)
    (b : Bool × (w.D → Fin (w.w481891 Y S))) :
    T.v272779 (w.w716396 β b) ≠ 0 := by
  have hc0 : 0 ≤ w.w809109 := by linarith
  obtain ⟨w747348, w583709⟩ := b
  obtain ⟨c0⟩ := (w.v072991 β).index_nonempty
  have hn : 1 ≤ w.w481891 Y S := by
    have := (w583709 c0).isLt
    omega
  have hu0 : w.w418732 β w583709 ≠ 0 := by
    intro h
    have h' := w063151 β w583709 c0
    rw [h, map_zero, Finsupp.zero_apply] at h'
    omega
  have hm0 : (T.m₀ : 𝓞 L) ≠ 0 := Nat.cast_ne_zero.2 T.w373998.ne'
  cases w747348
  · simpa [w178017.w874671.v272779, w178017.w716396] using mul_ne_zero hm0 hu0
  · intro h0
    have hz := congrArg (fun x : 𝓞 L => (x : L)) h0
    rw [w165560] at hz
    have w333658 : (T.H : L) + (T.m₀ : L) * (w.w418732 β w583709 : L) = 0 := by simpa using hz
    obtain ⟨φ⟩ := (inferInstance : Nonempty (L →+* ℂ))
    have w403411 : (T.H : L) = -((T.m₀ : L) * (w.w418732 β w583709 : L)) := by linear_combination w333658
    have h1 := (T.emb φ).1
    have h2 : ‖φ (T.H : L)‖ ≤ w.w809109 ^ 3 * w.w481891 Y S := by
      rw [w403411, map_neg, norm_neg]
      exact (NumberField.norm_embedding_le_house _ φ).trans (w857608 T β w583709 hc0 hd)
    have hr : 0 ≤ w.w962793 Y := Real.rpow_nonneg (Nat.cast_nonneg _) _
    have hnl : (w.w481891 Y S : ℝ) ≤ w.w962793 Y * S⁻¹ ^ 200 :=
      Nat.floor_le (mul_nonneg hr (pow_nonneg (inv_nonneg.2 (by linarith)) _))
    have hn' : (1 : ℝ) ≤ w.w481891 Y S := by exact_mod_cast hn
    have w967578 : 0 < w.w962793 Y := by nlinarith
    have w871604 : 0 < S := by linarith
    have w846707 : 0 ≤ S⁻¹ := inv_nonneg.2 w871604.le
    have ht : S⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
    have hp : S⁻¹ ^ 200 ≤ S⁻¹ ^ 2 := pow_le_pow_of_le_one w846707 ht (by norm_num)
    have w148024 : w.w809109 ^ 4 ≤ S := (pow_le_pow_right₀ (by linarith) (by norm_num : 4 ≤ 10)).trans hc
    have hSt : S * S⁻¹ ^ 2 = S⁻¹ := by field_simp
    have hinv : S⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by linarith)
    have hq : w.w809109 ^ 4 * S⁻¹ ^ 200 < 1 := by
      calc w.w809109 ^ 4 * S⁻¹ ^ 200 ≤ S * S⁻¹ ^ 2 := by gcongr
        _ = S⁻¹ := hSt
        _ < 1 := hinv
    have e1 : w.w809109 * ‖φ (T.H : L)‖ ≤ w.w809109 * (w.w809109 ^ 3 * w.w481891 Y S) := mul_le_mul_of_nonneg_left h2 hc0
    have e2 : w.w809109 ^ 4 * (w.w481891 Y S : ℝ) ≤ w.w809109 ^ 4 * (w.w962793 Y * S⁻¹ ^ 200) :=
      mul_le_mul_of_nonneg_left hnl (by positivity)
    have w694113 : w.w809109 ^ 4 * S⁻¹ ^ 200 * w.w962793 Y < 1 * w.w962793 Y := mul_lt_mul_of_pos_right hq w967578
    have w033666 : w.w809109 * (w.w809109 ^ 3 * w.w481891 Y S) = w.w809109 ^ 4 * (w.w481891 Y S : ℝ) := by ring
    have w574061 : w.w809109 ^ 4 * (w.w962793 Y * S⁻¹ ^ 200) = w.w809109 ^ 4 * S⁻¹ ^ 200 * w.w962793 Y := by ring
    linarith

end w883580.Field.v690086.w701817
