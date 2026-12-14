import P.M43144
set_option autoImplicit false
noncomputable section
namespace w228282.w642562
open Matrix Complex Filter Topology Metric w810138 w810138.w527224
open w810138.w468798 (w768082 w541248 sym w074208 w624951 w177209 w990159 w154094 w919917 v996760 w052118 w468274 w925139 v017302)
open MvPolynomial (eval)
open w228282.w642562.w641763 (w101995 w506671)
variable {g r : ℕ}

theorem w296050 (l1 : v804937) (w079641 : v972529) (w886459 : w005260) (g : ℕ) {c : ℝ} (hc : 0 < c) : ∃ K : ℝ, 1 ≤ K ∧ ∀ τ ∈ w499241 g,
    ∀ (γ : w467740 g) (B : ℝ), 1 ≤ B → w488775 B (w040329 τ) → v354052 c (v089970 γ.1 τ) → w488775 (K * B) (w154094 ℝ γ) := by
  obtain ⟨c', h', w886459⟩ := w886459 g c hc
  have w456038 : 0 < c⁻¹ / c' := by positivity
  have w475049 : 0 < c'⁻¹ / c' := by positivity
  refine ⟨1 + c⁻¹ / c' + c'⁻¹ / c', by linarith, fun τ hτ γ B hB hb hr => ?_⟩
  obtain ⟨⟨-, -, w850106, -⟩, -⟩ := w886459 _ hr
  have w253539 : ∀ i, 0 < (v089970 γ.1 τ i i).im := fun i => hc.trans_le (hr.2.1 i)
  have yb : ∀ i, (v089970 γ.1 τ i i).im ≤ c'⁻¹ * B := fun i => by
    have e : w154094 ℝ γ *ᵥ w154094 ℝ γ⁻¹ *ᵥ Pi.single (.inl i) 1 = Pi.single (.inl i) 1 := by
      rw [mulVec_mulVec, ← w731977, mul_inv_cancel, w081880, one_mulVec]
    obtain ⟨a, ha⟩ : ∃ a, γ⁻¹.1 a (.inl i) ≠ 0 := by
      by_contra h0
      push Not at h0
      rw [show w154094 ℝ γ⁻¹ *ᵥ Pi.single (.inl i) 1 = 0 from funext fun a => by simp only [mulVec_single_one, col_apply, w154094, map_apply, h0, Int.cast_zero, Pi.zero_apply], mulVec_zero] at e
      simpa using congrFun e (.inl i)
    have a1 := (w693528 l1 τ hτ B hb (w154094 ℝ γ⁻¹ *ᵥ Pi.single (.inl i) 1) a).2
    rw [← w353516 w079641 γ τ hτ, e, w313975, mulVec_single_one] at a1
    have a2 : (1 : ℝ) ≤ (γ⁻¹.1 a (.inl i) : ℝ) ^ 2 := by exact_mod_cast (one_le_sq_iff_one_le_abs _).2 (Int.one_le_abs ha)
    have a3 : c' * w814766 (v089970 γ.1 τ) (.inl i) (.inl i) ≤ (v089970 γ.1 τ i i).im⁻¹ :=
      (mul_le_mul_of_nonneg_left (le_abs_self _) h'.le).trans (w850106 (.inl i) (.inl i))
    have w560602 : c' ≤ B * (v089970 γ.1 τ i i).im⁻¹ := by
      nlinarith [mul_le_mul_of_nonneg_left (a2.trans a1) h'.le, mul_le_mul_of_nonneg_left a3 (zero_le_one.trans hB)]
    rw [← div_eq_mul_inv, le_div_iff₀ (w253539 i)] at w560602
    rwa [le_inv_mul_iff₀ h']
  have w087246 : w488775 ((1 + c⁻¹ / c' + c'⁻¹ / c') * B) (w814766 (v089970 γ.1 τ)) := by
    rintro (i | i) j
    · have := (le_div_iff₀' h').2 ((w850106 (.inl i) j).trans (inv_anti₀ hc (hr.2.1 i)))
      exact this.trans (by nlinarith)
    · have := (le_div_iff₀' h').2 ((w850106 (.inr i) j).trans (yb i))
      exact this.trans (by rw [mul_div_right_comm]; nlinarith)
  have w105579 := w490184 _ _ w087246
  rw [w814766, mul_neg, ← mul_assoc, J_squared, neg_one_mul, neg_neg] at w105579
  have := w383630 l1 τ _ hr.1 _ 1 (w154094 ℝ γ) zero_le_one (fun p q => (hb p q).trans (by nlinarith)) w105579
    (fun x => by rw [w353516 w079641 γ τ hτ, one_pow, one_mul]) 1 le_rfl
  rwa [one_mul, mul_one] at this

theorem w698423 (w079641 : v972529) (w066881 : w867821) (w894543 : w907858) {γ : w467740 (g + r)} (hγ : w419489 γ) {T : w300491 (g + r)} (hT : T ∈ w982834 g r) :
    ∃ (γ₀ : w467740 g) (b : w228282.w772616 g r ℚ) (c : w599178 r ℚ), v886128 γ.1 = v453658 (v886128 γ₀.1) b c ∧ v918804 (v089970 γ.1 T) = v089970 γ₀.1 (v918804 T) ∧
      w343542 b = w340883 (v089970 γ.1 T) - w154094 ℝ γ₀ * w340883 T ∧
      w343542 c = (w833695 (v089970 γ.1 T)).map re - (w833695 T).map re - (2 : ℝ)⁻¹ • w601501 (w343542 b) (w154094 ℝ γ₀ * w340883 T) := by
  obtain ⟨p, γ₀, -, -, e1, -⟩ := (w066881 g r).2.2.1 γ hγ
  obtain ⟨α, h0, b, c, hc, e⟩ := (((w066881 g r).1 ℚ).1 _).1 p
  obtain rfl : v886128 γ₀.1 = α := (congrArg v886128 e1).trans ((congrArg w769232 e).trans (((w066881 g r).1 ℚ).2.2 α h0 b c).1)
  obtain ⟨t1, t2, -⟩ := (w894543 g r).1 T hT
  have e2 : toR (v886128 γ₀.1) = w154094 ℝ γ₀ := by ext i j; simp [toR, v886128, w154094]
  have k := ((w894543 g r).2.1 (v918804 T) hT.2 (w340883 T) _ t2).2.2.2.2 _ h0 b c hc
  rw [t1, ← e, ← (w079641 _).1, e2] at k
  obtain ⟨-, w780697, w991243, u4, -⟩ := (w894543 g r).2.1 _ (((w079641 g).2.2.2 _ h0).2 (v918804 T) hT.2).1 (w154094 ℝ γ₀ * w340883 T + w343542 b)
    (w833695 T + v708981 (w343542 c + (2 : ℝ)⁻¹ • w601501 (w343542 b) (w154094 ℝ γ₀ * w340883 T))) (t2.add (IsSymm.map (IsSymm.add (hc.map _) (IsSymm.smul (by
      simp only [IsSymm, w601501, transpose_sub, transpose_mul, transpose_transpose, J_transpose, Matrix.neg_mul,
        Matrix.mul_neg, Matrix.mul_assoc]
      abel) _)) _))
  rw [← k] at w780697 w991243 u4
  refine ⟨γ₀, b, c, e, by rw [w780697, (w079641 g).1], by rw [w991243, add_sub_cancel_left], ?_⟩
  rw [u4]
  generalize (2 : ℝ)⁻¹ • w601501 (w343542 b) (w154094 ℝ γ₀ * w340883 T) = x
  ext i j
  simp [v708981]

theorem w326430 (l1 : v804937) (w079641 : v972529) (w886459 : w005260) (w066881 : w867821) (w894543 : w907858) : w506671 := by
  intro g r c hc
  obtain ⟨K, hK, H⟩ := w296050 l1 w079641 w886459 g hc
  let ι := {x : w300491 (g + r) × w467740 (g + r) × ℝ // x.1 ∈ w982834 g r ∧ 2 ≤ x.2.2 ∧ w101995 x.2.2 x.1 ∧ w419489 x.2.1 ∧
    w869835 c (v089970 x.2.1.1 x.1)}
  let B : ι → ℝ := fun i => i.1.2.2
  have hB : ∀ i, 2 ≤ B i := fun i => i.2.2.1
  choose γ₀ b s e1 e2 w694113 w033666 using fun i : ι => w698423 w079641 w066881 w894543 i.2.2.2.2.1 i.2.1
  have p1 : w508730 B fun i => w154094 ℝ (γ₀ i) := w508730.w068695 ((v505362.const hB K).mul (v505362.v011996 hB)) fun i =>
    H _ i.2.1.2 _ _ (one_le_two.trans (hB i)) i.2.2.2.1.1 (by have := i.2.2.2.2.2.2.1; rwa [e2 i] at this)
  have p2 := p1.mul hB (w508730.w068695 (v505362.v011996 hB) fun i : ι => i.2.2.2.1.2.1)
  have w042049 : w508730 B fun i => w343542 (b i) := ((w508730.w068695 (F := fun i : ι => w340883 (v089970 i.1.2.1.1 i.1.1)) (v505362.const hB 1)
    fun i => i.2.2.2.2.2.2.2.1).v121055 hB p2).congr w694113
  have w182631 : w508730 B fun i => (w833695 (v089970 i.1.2.1.1 i.1.1)).map re := w508730.w068695 (v505362.const hB 1) fun i => i.2.2.2.2.2.2.2.2
  have w682313 : w508730 B fun i => w343542 (s i) := ((w182631.v121055 hB (w508730.w068695 (v505362.v011996 hB) fun i : ι => i.2.2.2.1.2.2).v382633).v121055 hB
    ((((p2.v159054.mul hB (w508730.const hB _)).mul hB w042049).v121055 hB ((w042049.v159054.mul hB (w508730.const hB _)).mul hB p2)).smul hB _)).congr w033666
  have w087246 : w508730 B fun i => v886128 (γ₀ i).1 := fun p q => (p1 p q).v558824 fun i =>
    ((Int.norm_cast_rat _).trans (Int.norm_cast_real _).symm).le
  have w358612 : w508730 B b := fun p q => (w042049 p q).v558824 fun i => (Rat.norm_cast_real _).ge
  have w343697 : w508730 B s := fun p q => (w682313 p q).v558824 fun i => (Rat.norm_cast_real _).ge
  have w330112 := w358612.v159054.mul hB (w508730.const hB (J (Fin g) ℚ))
  have w622047 : w508730 B fun i => v453658 (v886128 (γ₀ i).1) (b i) (s i) := w508730.sub' (w508730.v208223 w087246 (w508730.w270753 (w508730.const hB 0) w358612)
    (by rintro (p | p) q; exacts [(w330112.mul hB w087246).v480196 p q, v505362.const hB 0])
    (w508730.v208223 (w508730.const hB 1) (w343697.v121055 hB ((w330112.mul hB w358612).smul hB _)) (w508730.const hB 0) (w508730.const hB 1))) _ _
  have w092675 : w508730 B fun i => i.1.2.1.1 := fun p q => ((w622047.congr e1) p q).v558824 fun i => (Int.norm_cast_rat _).ge
  have w098008 : w508730 B fun i => i.1.2.1⁻¹.1 := ((w508730.const hB _).mul hB w092675.v159054).mul hB (w508730.const hB _)
  obtain ⟨e, he⟩ := (w508730.w270753 w092675 w098008).w236842 hB
  exact ⟨e, fun T h1 γ B h2 h3 h4 h5 => ⟨fun p q => he ⟨(T, γ, B), h1, h2, h3, h4, h5⟩ p (.inl q),
    fun p q => he ⟨(T, γ, B), h1, h2, h3, h4, h5⟩ p (.inr q)⟩⟩

end w228282.w642562
