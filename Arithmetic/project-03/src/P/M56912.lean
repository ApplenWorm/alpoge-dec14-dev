module
public import P.M04994

@[expose] public section

noncomputable section
namespace w387988.w898504.w520756
open Finset Real w291805
open scoped Classical

variable {Ω β : Type}

theorem w485708 (μ : w403676 Ω) (E F : Ω → Prop) :
    μ.w987722 (fun ω => E ω ∧ F ω) + μ.w987722 (fun ω => ¬ E ω ∧ F ω) = μ.w987722 F := by
  unfold w403676.w987722
  rw [← Finset.sum_filter_add_sum_filter_not (μ.supp.filter F) E, Finset.filter_filter, Finset.filter_filter]
  congr 1 <;> congr 1 <;> ext ω <;> simp [and_comm]

theorem w786188 (μ : w403676 Ω) (B : Ω → Prop) (Y : Ω → β) :
    μ.w536605 (fun ω => (B ω, Y ω)) = ∑ y ∈ μ.supp.image Y,
      (negMulLog (μ.w987722 fun ω => B ω ∧ Y ω = y) + negMulLog (μ.w987722 fun ω => ¬ B ω ∧ Y ω = y)) := by
  unfold w403676.w536605
  rw [Finset.sum_subset (s₂ := (Finset.univ : Finset Prop) ×ˢ μ.supp.image Y)]
  · rw [Finset.sum_product, Fintype.sum_Prop, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun y _ => ?_
    congr 2 <;> (unfold w403676.w987722; congr 1; ext ω; simp [Prod.ext_iff])
  · intro p hp
    simp only [Finset.mem_image] at hp
    obtain ⟨ω, hω, rfl⟩ := hp
    exact Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_image.mpr ⟨ω, hω, rfl⟩⟩
  · intro p _ hp
    have : (μ.w987722 fun ω => (B ω, Y ω) = p) = 0 := by
      unfold w403676.w987722
      refine Finset.sum_eq_zero fun ω hω => ?_
      simp only [Finset.mem_filter] at hω
      refine absurd ?_ hp
      rw [← hω.2]
      convert Finset.mem_image_of_mem (fun ω => (B ω, Y ω)) hω.1
    rw [this, negMulLog_zero]

theorem w898293 (a m : ℝ) (ha : 0 ≤ a) (ham : a ≤ m) :
    negMulLog a + negMulLog (m - a) - negMulLog m = m * binEntropy (a / m) := by
  rcases eq_or_lt_of_le (ha.trans ham) with hm | hm
  · have : a = 0 := le_antisymm (hm ▸ ham) ha
    subst this; rw [← hm]; simp
  · have h1 : m * (a / m) = a := by field_simp
    have key : ∀ p : ℝ, negMulLog (m * p) + negMulLog (m - m * p) - negMulLog m =
        m * (negMulLog p + negMulLog (1 - p)) := by
      intro p
      rw [show m - m * p = m * (1 - p) by ring, negMulLog_mul, negMulLog_mul]
      ring
    rw [binEntropy_eq_negMulLog_add_negMulLog_one_sub, ← key, h1]

theorem w875939 (μ : w403676 Ω) (hμ : μ.w249543) (B : Ω → Prop) (Y : Ω → β) :
    μ.w974530 B Y = ∑ y ∈ μ.supp.image Y, (μ.w987722 fun ω => Y ω = y) *
      binEntropy ((μ.w987722 fun ω => B ω ∧ Y ω = y) / μ.w987722 fun ω => Y ω = y) := by
  unfold w403676.w974530
  rw [w786188]
  unfold w403676.w536605
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun y _ => ?_
  have hsplit := w485708 μ B (fun ω => Y ω = y)
  have ha : 0 ≤ μ.w987722 fun ω => B ω ∧ Y ω = y := Finset.sum_nonneg fun ω _ => hμ.1 ω
  have hb : 0 ≤ μ.w987722 fun ω => ¬ B ω ∧ Y ω = y := Finset.sum_nonneg fun ω _ => hμ.1 ω
  rw [← w898293 _ _ ha (by linarith)]
  have : (μ.w987722 fun ω => ¬ B ω ∧ Y ω = y) = (μ.w987722 fun ω => Y ω = y) - μ.w987722 fun ω => B ω ∧ Y ω = y := by
    linarith
  rw [this]

theorem w745182 (μ : w403676 Ω) (E : Ω → Prop) (Y : Ω → β) :
    ∑ y ∈ μ.supp.image Y, μ.w987722 (fun ω => E ω ∧ Y ω = y) = μ.w987722 E := by
  unfold w403676.w987722
  rw [← Finset.sum_fiberwise_of_maps_to (s := μ.supp.filter E) (t := μ.supp.image Y) (g := Y)
    (fun ω hω => Finset.mem_image_of_mem Y (Finset.mem_filter.mp hω).1)]
  refine Finset.sum_congr rfl fun y _ => ?_
  simp [Finset.filter_filter]

theorem w679525 (p : ℝ) : w754288 p = p + negMulLog p := by
  simp only [w754288, negMulLog]; ring

theorem w000723 {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) : p ≤ w754288 p := by
  rw [w679525]; linarith [negMulLog_nonneg h0 h1]

theorem w113670 {p : ℝ} (h0 : 0 ≤ p) : w754288 p ≤ 1 := by
  rw [w679525]; linarith [negMulLog_le_one_sub_self h0]

theorem w000863 : ConcaveOn ℝ (Set.Ici 0) w754288 := by
  have : w754288 = fun p => id p + negMulLog p := funext w679525
  rw [this]
  exact (concaveOn_id (convex_Ici 0)).add concaveOn_negMulLog

theorem w539256 {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y ≤ 1) :
    w754288 x ≤ w754288 y := by
  rcases eq_or_lt_of_le hy with rfl | hy1
  · exact (w113670 hx).trans (by simp [w754288])
  · have hx1 : x < 1 := hxy.trans_lt hy1
    set t := (1 - y) / (1 - x) with ht
    have w846707 : 0 ≤ t := div_nonneg (by linarith) (by linarith)
    have w038255 : 0 ≤ 1 - t := by
      rw [ht, sub_nonneg, div_le_one (by linarith)]; linarith
    have w713276 : (1 : ℝ) - x ≠ 0 := (by linarith : (0 : ℝ) < 1 - x).ne'
    have w895817 : t * x + (1 - t) * 1 = y := by
      rw [ht]; field_simp; ring
    have := w000863.2 (Set.mem_Ici.mpr hx) (Set.mem_Ici.mpr zero_le_one) w846707 w038255
      (by ring)
    simp only [smul_eq_mul] at this
    rw [w895817] at this
    have h1 : w754288 1 = 1 := by simp [w754288]
    rw [h1] at this
    have := w113670 hx
    nlinarith

theorem w107765 {p : ℝ} (h1 : p ≤ 1) : binEntropy p ≤ w754288 p := by
  rw [binEntropy_eq_negMulLog_add_negMulLog_one_sub, w679525]
  linarith [negMulLog_le_one_sub_self (x := 1 - p) (by linarith)]

theorem w943061 {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) :
    binEntropy p ≤ w754288 (2 * p * (1 - p)) := by
  have w094685 : 2 * p * (1 - p) ≤ 1 := by nlinarith [sq_nonneg (2 * p - 1)]
  rcases le_total p (1 / 2) with hp | hp
  · exact (w107765 h1).trans
      (w539256 h0 (by nlinarith) w094685)
  · rw [← binEntropy_one_sub]
    exact (w107765 (by linarith)).trans
      (w539256 (by linarith) (by nlinarith) w094685)

theorem w275778 {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1 / 2) :
    w754288 p / 2 ≤ binEntropy p := by
  rcases eq_or_lt_of_le h0 with rfl | hp
  · simp [w754288]
  have w239942 : Real.log (1 - p) ≤ -p := by linarith [Real.log_le_sub_one_of_pos (x := 1 - p) (by linarith)]
  have w667311 : Real.log p ≤ 0 := Real.log_nonpos h0 (by linarith)
  have h3 : (1 - p) * Real.log (1 - p) ≤ (1 - p) * -p := mul_le_mul_of_nonneg_left w239942 (by linarith)
  have h4 : p * Real.log p ≤ 0 := mul_nonpos_of_nonneg_of_nonpos h0 w667311
  rw [binEntropy_eq_negMulLog_add_negMulLog_one_sub]
  simp only [w754288, negMulLog]
  nlinarith

theorem w929456 (μ : w403676 Ω) (hμ : μ.w249543) (B : Ω → Prop) (Y : Ω → β)
    (w631446 : ∀ y, 2 * μ.w987722 (fun ω => B ω ∧ Y ω = y) ≤ μ.w987722 fun ω => Y ω = y) :
    (∑ y ∈ μ.supp.image Y, (μ.w987722 fun ω => Y ω = y) *
      w754288 ((μ.w987722 fun ω => B ω ∧ Y ω = y) / μ.w987722 fun ω => Y ω = y)) / 2 ≤ μ.w974530 B Y := by
  rw [w875939 μ hμ, Finset.sum_div]
  refine Finset.sum_le_sum fun y _ => ?_
  have hm : 0 ≤ μ.w987722 fun ω => Y ω = y := Finset.sum_nonneg fun ω _ => hμ.1 ω
  have ha : 0 ≤ μ.w987722 fun ω => B ω ∧ Y ω = y := Finset.sum_nonneg fun ω _ => hμ.1 ω
  have hq : (μ.w987722 fun ω => B ω ∧ Y ω = y) / (μ.w987722 fun ω => Y ω = y) ≤ 1 / 2 := by
    rcases eq_or_lt_of_le hm with h | h
    · rw [← h, div_zero]; norm_num
    · rw [div_le_iff₀ h]; linarith [w631446 y]
  have := w275778 (div_nonneg ha hm) hq
  rw [mul_div_assoc]
  exact mul_le_mul_of_nonneg_left this hm

theorem w552986 (μ : w403676 Ω) (hμ : μ.w249543) (B : Ω → Prop) (Y : Ω → β)
    (w631446 : ∀ y, 2 * μ.w987722 (fun ω => B ω ∧ Y ω = y) ≤ μ.w987722 fun ω => Y ω = y) :
    μ.w987722 B ≤ 2 * μ.w974530 B Y := by
  have h := w929456 μ hμ B Y w631446
  rw [← w745182 μ B Y]
  have : ∑ y ∈ μ.supp.image Y, μ.w987722 (fun ω => B ω ∧ Y ω = y) ≤
      ∑ y ∈ μ.supp.image Y, (μ.w987722 fun ω => Y ω = y) *
        w754288 ((μ.w987722 fun ω => B ω ∧ Y ω = y) / μ.w987722 fun ω => Y ω = y) := by
    refine Finset.sum_le_sum fun y _ => ?_
    have hm : 0 ≤ μ.w987722 fun ω => Y ω = y := Finset.sum_nonneg fun ω _ => hμ.1 ω
    have ha : 0 ≤ μ.w987722 fun ω => B ω ∧ Y ω = y := Finset.sum_nonneg fun ω _ => hμ.1 ω
    have hb : 0 ≤ μ.w987722 fun ω => ¬ B ω ∧ Y ω = y := Finset.sum_nonneg fun ω _ => hμ.1 ω
    have hs := w485708 μ B (fun ω => Y ω = y)
    rcases eq_or_lt_of_le hm with h0 | h0
    · have : (μ.w987722 fun ω => B ω ∧ Y ω = y) = 0 := by linarith
      rw [this, ← h0]; simp
    · have hq : (μ.w987722 fun ω => B ω ∧ Y ω = y) / (μ.w987722 fun ω => Y ω = y) ≤ 1 := by
        rw [div_le_one h0]; linarith
      have := mul_le_mul_of_nonneg_left (w000723 (div_nonneg ha hm) hq) hm
      rwa [mul_div_cancel₀ _ h0.ne'] at this
  linarith

end w387988.w898504.w520756
