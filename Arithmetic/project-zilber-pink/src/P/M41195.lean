module
public import P.M45933
public import P.M80765
public import P.M48304
public import P.M35004

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

noncomputable section
open MeasureTheory
open scoped NNReal BigOperators NumberField
namespace w883580.Field.v690086.w479548
open w357961 w357961.w080701 w903466 w883580.Field NumberField

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {w : w178017 L} {ω : v052466} {Y : ℕ} {ζ : ℝ}

theorem w780958 [NeZero Y] : 0 < w.w962793 Y := by
  unfold w178017.w962793
  exact Real.rpow_pos_of_pos (by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne Y)) _

theorem w362323 (T : w.w874671 ω Y ζ) [NeZero Y] (hc : 0 < w.w809109) :
    house ((T.H : L)⁻¹) ≤ w.w809109 / w.w962793 Y ∧ (T.H : L) ≠ 0 := by
  have hr : 0 < w.w962793 Y := w780958
  have hH : ∀ φ : L →+* ℂ, w.w962793 Y / w.w809109 ≤ ‖φ (T.H : L)‖ := fun φ => by
    rw [div_le_iff₀ hc]
    linarith [(T.emb φ).1]
  refine ⟨?_, ?_⟩
  · rw [w883580.w751820 (div_nonneg hc.le hr.le)]
    intro φ
    have hpos : 0 < ‖φ (T.H : L)‖ := lt_of_lt_of_le (div_pos hr hc) (hH φ)
    rw [map_inv₀, norm_inv, inv_le_comm₀ hpos (div_pos hc hr), inv_div]
    exact hH φ
  · intro h0
    have h1 := hH (Classical.arbitrary (InfinitePlace L)).embedding
    rw [h0, map_zero, norm_zero] at h1
    linarith [div_pos hr hc]

theorem w009304 (T : w.w874671 ω Y ζ) (β : L ≃ₐ[ℚ] L) {N' : ℕ} [NeZero Y] [NeZero N'] (o : w131897) :
    house (((T.U' β N' o - T.U β N' o : 𝓞 L)) : L) ≤ w.w809109 ^ 2 * ((Y : ℝ) * N') := by
  have hb := w.w949725.w451471 β
  have hj : ∀ j, (|(w.v072991 β).repr (T.U' β N' o - T.U β N' o) j| : ℝ) ≤ (Y : ℝ) * N' := by
    intro j
    have e1 : (w.v072991 β).repr (T.U' β N' o) j = ((T.w246095 β N' o j).val : ℤ) := w577046 _ _ _
    have e2 : (w.v072991 β).repr (T.U β N' o) j = ((T.w365126 β N' o j).val : ℤ) := w577046 _ _ _
    have h1 : ((T.w246095 β N' o j).val : ℝ) < (Y : ℝ) * N' := by
      exact_mod_cast ZMod.val_lt (T.w246095 β N' o j)
    have h2 : ((T.w365126 β N' o j).val : ℝ) < (Y : ℝ) * N' := by
      exact_mod_cast ZMod.val_lt (T.w365126 β N' o j)
    have h3 : (0 : ℝ) ≤ ((T.w246095 β N' o j).val : ℝ) := Nat.cast_nonneg _
    have h4 : (0 : ℝ) ≤ ((T.w365126 β N' o j).val : ℝ) := Nat.cast_nonneg _
    rw [map_sub, Finsupp.sub_apply, e1, e2]
    push_cast
    rw [abs_le]
    constructor <;> linarith
  refine (hb.w671160 _).trans ?_
  calc w.w809109 * ∑ j, (|(w.v072991 β).repr (T.U' β N' o - T.U β N' o) j| : ℝ)
      ≤ w.w809109 * ∑ _j : w.D, ((Y : ℝ) * N') :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ => hj j) (by linarith [hb.one_le])
    _ = w.w809109 * ((Fintype.card w.D : ℝ) * ((Y : ℝ) * N')) := by simp
    _ ≤ w.w809109 * (w.w809109 * ((Y : ℝ) * N')) := by
        gcongr
        · linarith [hb.one_le]
        · exact hb.card_le
    _ = w.w809109 ^ 2 * ((Y : ℝ) * N') := by ring

theorem w932341 (T : w.w874671 ω Y ζ) (β : L ≃ₐ[ℚ] L) {N' : ℕ} [NeZero Y] [NeZero N'] (o : w131897) :
    house ((T.w249891 β N' o : 𝓞 L) : L) ≤ w.w809109 ^ 4 * ((Y : ℝ) * N') / w.w962793 Y := by
  classical
  have hb := w.w949725.w451471 β
  have hc : 0 < w.w809109 := lt_of_lt_of_le one_pos hb.one_le
  have hr : 0 < w.w962793 Y := w780958
  have hq : 0 ≤ (Y : ℝ) * N' := by positivity
  have hrhs : 0 ≤ w.w809109 ^ 4 * ((Y : ℝ) * N') / w.w962793 Y := div_nonneg (mul_nonneg (by positivity) hq) hr.le
  obtain ⟨w723362, w152520⟩ := w362323 T hc
  unfold w178017.w874671.w249891
  split_ifs with w672845
  · have hspec := w672845.choose_spec
    have hcoe : (((T.m₀ : 𝓞 L) * (T.U' β N' o - T.U β N' o) : 𝓞 L) : L) =
        (T.H : L) * ((w672845.choose : 𝓞 L) : L) := by
      exact (congrArg (fun x : 𝓞 L => (x : L)) hspec).trans rfl
    have ht : ((w672845.choose : 𝓞 L) : L) =
        (T.H : L)⁻¹ * ((T.m₀ : L) * ((T.U' β N' o - T.U β N' o : 𝓞 L) : L)) := by
      rw [← inv_mul_cancel_left₀ w152520 ((w672845.choose : 𝓞 L) : L), ← hcoe]
      congr 1
    rw [ht]
    have w660186 : (T.m₀ : ℝ) * house (((T.U' β N' o - T.U β N' o : 𝓞 L)) : L) ≤
        w.w809109 * (w.w809109 ^ 2 * ((Y : ℝ) * N')) :=
      mul_le_mul T.w037656 (w009304 T β o) (house_nonneg _) hc.le
    calc house ((T.H : L)⁻¹ * ((T.m₀ : L) * ((T.U' β N' o - T.U β N' o : 𝓞 L) : L)))
        ≤ house ((T.H : L)⁻¹) * house ((T.m₀ : L) * ((T.U' β N' o - T.U β N' o : 𝓞 L) : L)) :=
          house_mul_le _ _
      _ = house ((T.H : L)⁻¹) * ((T.m₀ : ℝ) * house (((T.U' β N' o - T.U β N' o : 𝓞 L)) : L)) := by
          rw [house_nat_mul]
      _ ≤ (w.w809109 / w.w962793 Y) * (w.w809109 * (w.w809109 ^ 2 * ((Y : ℝ) * N'))) :=
          mul_le_mul w723362 w660186 (mul_nonneg (Nat.cast_nonneg _) (house_nonneg _)) (div_nonneg hc.le hr.le)
      _ = w.w809109 ^ 4 * ((Y : ℝ) * N') / w.w962793 Y := by field_simp
  · have h0 : ((0 : 𝓞 L) : L) = 0 := rfl
    rw [h0]
    simpa [house] using hrhs

theorem w324365 (T : w.w874671 ω Y ζ) (β : L ≃ₐ[ℚ] L) {N' : ℕ} [NeZero Y] [NeZero N'] {S : ℝ}
    {P : Nat.Primes} (hP : P ∈ ω.S) (hY : 2 ≤ Y) (hN : 2 ≤ N') (hS : 100 ≤ S) (hζ : ζ ≤ S⁻¹ ^ 300) {u : 𝓞 L}
    (hu : NumberField.house (u : L) ≤ 3 * w.w809109 ^ 2 * w.w481891 Y S) (o : w131897) (j : w.D) :
    (|(w.v072991 β).repr (u * T.w249891 β N' o) j| : ℝ) ≤ 4 * w.w809109 ^ 7 * S⁻¹ ^ 200 * ((Y : ℝ) * N') ∧
      (|(w.v072991 β).repr ((u + T.u P) * T.w249891 β N' o) j| : ℝ) ≤ 4 * w.w809109 ^ 7 * S⁻¹ ^ 200 * ((Y : ℝ) * N') := by
  have hb := w.w949725.w451471 β
  have hc1 : 1 ≤ w.w809109 := hb.one_le
  have hc : 0 < w.w809109 := lt_of_lt_of_le one_pos hc1
  have hr : 0 < w.w962793 Y := w780958
  have hq : 0 ≤ (Y : ℝ) * N' := by positivity
  have hS0 : 0 < S := by linarith
  have hs0 : 0 ≤ S⁻¹ ^ 200 := by positivity
  have hs' : S⁻¹ ^ 300 ≤ S⁻¹ ^ 200 :=
    pow_le_pow_of_le_one (by positivity) (inv_le_one_of_one_le₀ (by linarith)) (by norm_num)
  have w837062 : (w.w481891 Y S : ℝ) ≤ w.w962793 Y * S⁻¹ ^ 200 := by
    unfold w178017.w481891
    exact Nat.floor_le (mul_nonneg hr.le hs0)
  have w082042 := w932341 T β (N' := N') o
  have key : ∀ (x : 𝓞 L) (K : ℝ), 0 ≤ K → house (x : L) ≤ K * w.w962793 Y →
      (|(w.v072991 β).repr (x * T.w249891 β N' o) j| : ℝ) ≤ w.w809109 ^ 5 * K * ((Y : ℝ) * N') := by
    intro x K hK hx
    refine (hb.w885205 _ j).trans ?_
    have hm : ((x * T.w249891 β N' o : 𝓞 L) : L) = (x : L) * ((T.w249891 β N' o : 𝓞 L) : L) := rfl
    have h1 : house ((x * T.w249891 β N' o : 𝓞 L) : L) ≤ (K * w.w962793 Y) * (w.w809109 ^ 4 * ((Y : ℝ) * N') / w.w962793 Y) := by
      rw [hm]
      exact (house_mul_le _ _).trans (mul_le_mul hx w082042 (house_nonneg _) (mul_nonneg hK hr.le))
    have h2 : (K * w.w962793 Y) * (w.w809109 ^ 4 * ((Y : ℝ) * N') / w.w962793 Y) = w.w809109 ^ 4 * K * ((Y : ℝ) * N') := by
      field_simp
    calc w.w809109 * house ((x * T.w249891 β N' o : 𝓞 L) : L) ≤ w.w809109 * (w.w809109 ^ 4 * K * ((Y : ℝ) * N')) :=
          mul_le_mul_of_nonneg_left (h1.trans h2.le) hc.le
      _ = w.w809109 ^ 5 * K * ((Y : ℝ) * N') := by ring
  have hu' : house (u : L) ≤ (3 * w.w809109 ^ 2 * S⁻¹ ^ 200) * w.w962793 Y := by
    calc house (u : L) ≤ 3 * w.w809109 ^ 2 * w.w481891 Y S := hu
      _ ≤ 3 * w.w809109 ^ 2 * (w.w962793 Y * S⁻¹ ^ 200) := by gcongr
      _ = (3 * w.w809109 ^ 2 * S⁻¹ ^ 200) * w.w962793 Y := by ring
  have w593654 : w.w809109 ^ 5 ≤ w.w809109 ^ 7 := pow_le_pow_right₀ hc1 (by norm_num)
  have w377287 : 0 ≤ w.w809109 ^ 5 := by positivity
  constructor
  · refine (key u _ (by positivity) hu').trans ?_
    have : w.w809109 ^ 5 * (3 * w.w809109 ^ 2 * S⁻¹ ^ 200) = 3 * w.w809109 ^ 7 * S⁻¹ ^ 200 := by ring
    rw [this]
    have h7 : 0 ≤ w.w809109 ^ 7 * S⁻¹ ^ 200 := by positivity
    nlinarith
  · have hsum : house ((u + T.u P : 𝓞 L) : L) ≤ (3 * w.w809109 ^ 2 * S⁻¹ ^ 200 + S⁻¹ ^ 300) * w.w962793 Y := by
      have ha : ((u + T.u P : 𝓞 L) : L) = (u : L) + (T.u P : L) := rfl
      rw [ha]
      have w974735 : house (T.u P : L) ≤ S⁻¹ ^ 300 * w.w962793 Y :=
        (T.w342745 P hP).trans (mul_le_mul_of_nonneg_right hζ hr.le)
      calc house ((u : L) + (T.u P : L)) ≤ house (u : L) + house (T.u P : L) := house_add_le _ _
        _ ≤ (3 * w.w809109 ^ 2 * S⁻¹ ^ 200) * w.w962793 Y + S⁻¹ ^ 300 * w.w962793 Y := add_le_add hu' w974735
        _ = _ := by ring
    refine (key _ _ (by positivity) hsum).trans ?_
    have w498488 : w.w809109 ^ 5 * S⁻¹ ^ 300 ≤ w.w809109 ^ 7 * S⁻¹ ^ 200 := mul_le_mul w593654 hs' (by positivity) (by positivity)
    have : w.w809109 ^ 5 * (3 * w.w809109 ^ 2 * S⁻¹ ^ 200 + S⁻¹ ^ 300) =
        3 * w.w809109 ^ 7 * S⁻¹ ^ 200 + w.w809109 ^ 5 * S⁻¹ ^ 300 := by ring
    rw [this]
    exact mul_le_mul_of_nonneg_right (by linarith) hq

end w883580.Field.v690086.w479548
