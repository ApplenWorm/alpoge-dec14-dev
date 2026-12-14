module
public import P.M46938

@[expose] public section

noncomputable section
namespace w387988.w898504
open Finset Real
open scoped Classical

namespace w403676
variable {Ω α β γ : Type}

private def w924815 (μ : w403676 Ω) (X : Ω → α) (ω : Ω) : ℝ := μ.w987722 fun ω' => X ω' = X ω

private lemma w327178 (μ : w403676 Ω) (X : Ω → α) (ω : Ω) :
    w924815 μ X ω = ∑ a ∈ μ.supp, if X a = X ω then μ.w a else 0 := by
  unfold w924815 w987722
  rw [Finset.sum_filter]

private lemma w915344 (μ : w403676 Ω) (X : Ω → α) :
    μ.w536605 X = ∑ ω ∈ μ.supp, -(μ.w ω * log (w924815 μ X ω)) := by
  unfold w924815
  rw [← Finset.sum_fiberwise_of_maps_to (t := μ.supp.image X) (g := X)
    (fun ω hω => Finset.mem_image_of_mem X hω)]
  unfold w536605
  refine Finset.sum_congr rfl fun x _ => ?_
  have : ∀ ω ∈ μ.supp.filter (fun ω => X ω = x),
      -(μ.w ω * log (μ.w987722 fun ω' => X ω' = X ω)) =
        -(μ.w ω * log (μ.w987722 fun ω' => X ω' = x)) := by
    intro ω hω
    rw [(Finset.mem_filter.1 hω).2]
  rw [Finset.sum_congr rfl this, negMulLog, w987722, ← Finset.sum_neg_distrib, Finset.sum_mul]
  refine Finset.sum_congr rfl fun ω _ => by ring

private lemma w427974 (μ : w403676 Ω) (hμ : μ.w249543) (X : Ω → α) {ω : Ω} (hω : ω ∈ μ.supp) :
    μ.w ω ≤ w924815 μ X ω :=
  Finset.single_le_sum (f := μ.w) (fun ω' _ => hμ.1 ω') (Finset.mem_filter.2 ⟨hω, rfl⟩)

private lemma w931818 (μ : w403676 Ω) (hμ : μ.w249543) (E : Ω → Prop) : 0 ≤ μ.w987722 E :=
  Finset.sum_nonneg fun ω _ => hμ.1 ω

private lemma w313188 (μ : w403676 Ω) (hμ : μ.w249543) {X : Ω → α} {Y : Ω → β}
    (h : μ.w321621 Y X) {ω : Ω} (hω : ω ∈ μ.supp) : w924815 μ Y ω ≤ w924815 μ X ω := by
  refine Finset.sum_le_sum_of_subset_of_nonneg (fun ω' w399353 => ?_) fun ω' _ _ => hμ.1 ω'
  obtain ⟨h1, h2⟩ := Finset.mem_filter.1 w399353
  exact Finset.mem_filter.2 ⟨h1, h ω' h1 ω hω h2⟩

private lemma w860075 (μ : w403676 Ω) {X : Ω → α} {Y : Ω → β}
    (h : ∀ ω ∈ μ.supp, ∀ ω' ∈ μ.supp, X ω' = X ω ↔ Y ω' = Y ω) : μ.w536605 X = μ.w536605 Y := by
  rw [w915344, w915344]
  refine Finset.sum_congr rfl fun ω hω => ?_
  simp only [w924815, w987722]
  rw [Finset.filter_congr fun ω' w399353 => h ω hω ω' w399353]

private lemma w995869 (μ : w403676 Ω) (hμ : μ.w249543) (X : Ω → α) :
    ∑ x ∈ μ.supp.image X, μ.w987722 (fun ω => X ω = x) = 1 := by
  unfold w987722
  rw [Finset.sum_fiberwise_of_maps_to (fun ω hω => Finset.mem_image_of_mem X hω), hμ.2]

private lemma w347706 (μ : w403676 Ω) (hμ : μ.w249543) (X : Ω → α) :
    μ.w536605 X ≤ log #(μ.supp.image X) := by
  set t := μ.supp.image X
  have w713276 : μ.supp.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    have := hμ.2
    rw [h, Finset.sum_empty] at this
    exact zero_ne_one this
  have hn : (0 : ℝ) < #t := by exact_mod_cast (w713276.image X).card_pos
  have hj := concaveOn_negMulLog.le_map_sum (t := t) (w := fun _ => 1 / (#t : ℝ))
    (p := fun x => μ.w987722 fun ω => X ω = x) (fun _ _ => by positivity)
    (by rw [Finset.sum_const, nsmul_eq_mul]; field_simp)
    (fun x _ => Set.mem_Ici.2 (w931818 μ hμ _))
  have hs : ∑ x ∈ t, μ.w987722 (fun ω => X ω = x) = 1 := w995869 μ hμ X
  simp only [smul_eq_mul, ← Finset.mul_sum] at hj
  rw [hs, mul_one] at hj
  have hl : negMulLog (1 / (#t : ℝ)) = log #t / #t := by
    rw [negMulLog, one_div, log_inv]; ring
  rw [hl] at hj
  unfold w536605
  have := mul_le_mul_of_nonneg_left hj hn.le
  rwa [← mul_assoc, mul_one_div_cancel hn.ne', one_mul, mul_div_cancel₀ _ hn.ne'] at this

private lemma w478367 (μ : w403676 Ω) (hμ : μ.w249543) (X : Ω → α) (Y : Ω → β) :
    0 ≤ μ.w974530 X Y := by
  rw [w974530, w915344, w915344, ← Finset.sum_sub_distrib]
  refine Finset.sum_nonneg fun ω hω => ?_
  rcases (hμ.1 ω).eq_or_lt with h | h
  · rw [← h]; simp
  have h1 := h.trans_le (w427974 μ hμ (fun ω => (X ω, Y ω)) hω)
  have h2 : w924815 μ (fun ω => (X ω, Y ω)) ω ≤ w924815 μ Y ω :=
    w313188 μ hμ (fun _ _ _ _ e => congrArg Prod.snd e) hω
  have := mul_le_mul_of_nonneg_left (log_le_log h1 h2) h.le
  linarith

private lemma w008597 (μ : w403676 Ω) (X : Ω → α) (x : α) :
    ∑ ω ∈ μ.supp with X ω = x, μ.w ω / w924815 μ X ω ≤ 1 := by
  have : ∀ ω ∈ μ.supp.filter (fun ω => X ω = x), μ.w ω / w924815 μ X ω =
      μ.w ω / μ.w987722 fun ω' => X ω' = x := by
    intro ω hω
    unfold w924815
    rw [(Finset.mem_filter.1 hω).2]
  rw [Finset.sum_congr rfl this, ← Finset.sum_div]
  exact div_self_le_one (μ.w987722 fun ω' => X ω' = x)

private lemma w662504 (μ : w403676 Ω) (hμ : μ.w249543) (X : Ω → α) (Y : Ω → β) (Z : Ω → γ)
    (w512847 : μ.w321621 Z Y) :
    ∑ ω ∈ μ.supp, μ.w ω * (w924815 μ (fun ω => (X ω, Y ω)) ω * w924815 μ Z ω /
      (w924815 μ Y ω * w924815 μ (fun ω => (X ω, Z ω)) ω)) ≤ 1 := by
  have w354342 : ∀ ω ∈ μ.supp, μ.w ω * (w924815 μ (fun ω => (X ω, Y ω)) ω * w924815 μ Z ω /
      (w924815 μ Y ω * w924815 μ (fun ω => (X ω, Z ω)) ω)) =
      ∑ a ∈ μ.supp, ∑ b ∈ μ.supp, if Y b = Y a then μ.w a / w924815 μ Y a * μ.w b *
        (if (X ω, Z ω) = (X a, Z b) then μ.w ω / w924815 μ (fun ω => (X ω, Z ω)) ω else 0) else 0 := by
    intro ω hω
    rw [w327178 μ (fun ω => (X ω, Y ω)) ω, w327178 μ Z ω, Finset.sum_mul_sum,
      Finset.sum_div, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a ha => ?_
    rw [Finset.sum_div, Finset.mul_sum]
    refine Finset.sum_congr rfl fun b hb => ?_
    by_cases hc : X a = X ω ∧ Y a = Y ω ∧ Z b = Z ω
    · obtain ⟨hx, hy, hz⟩ := hc
      have hyb : Y b = Y a := (w512847 b hb ω hω hz).trans hy.symm
      have hp : w924815 μ Y ω = w924815 μ Y a := by unfold w924815; rw [hy]
      rw [ite_eq_left (Prod.ext hx hy), ite_eq_left hz, ite_eq_left hyb, ite_eq_left (Prod.ext hx.symm hz.symm), hp]
      ring
    · have hL : ∀ c : ℝ, c = 0 → μ.w ω * (c / (w924815 μ Y ω * w924815 μ (fun ω => (X ω, Z ω)) ω)) = 0 :=
        fun c hc0 => by rw [hc0, zero_div, mul_zero]
      rw [hL _ (by
        by_cases h1 : (X a, Y a) = (X ω, Y ω)
        · have h2 : ¬ Z b = Z ω := fun h2 => hc ⟨congrArg Prod.fst h1, congrArg Prod.snd h1, h2⟩
          rw [ite_eq_right h2, mul_zero]
        · rw [ite_eq_right h1, zero_mul])]
      by_cases hyb : Y b = Y a
      · rw [ite_eq_left hyb, ite_eq_right (fun e => hc ⟨(congrArg Prod.fst e).symm,
          ((w512847 ω hω b hb (congrArg Prod.snd e)).trans hyb).symm, (congrArg Prod.snd e).symm⟩), mul_zero]
      · rw [ite_eq_right hyb]
  rw [Finset.sum_congr rfl w354342, Finset.sum_comm]
  calc ∑ a ∈ μ.supp, ∑ ω ∈ μ.supp, ∑ b ∈ μ.supp, (if Y b = Y a then μ.w a / w924815 μ Y a * μ.w b *
        (if (X ω, Z ω) = (X a, Z b) then μ.w ω / w924815 μ (fun ω => (X ω, Z ω)) ω else 0) else 0)
      = ∑ a ∈ μ.supp, ∑ b ∈ μ.supp, ∑ ω ∈ μ.supp, (if Y b = Y a then μ.w a / w924815 μ Y a * μ.w b *
        (if (X ω, Z ω) = (X a, Z b) then μ.w ω / w924815 μ (fun ω => (X ω, Z ω)) ω else 0) else 0) :=
        Finset.sum_congr rfl fun a _ => Finset.sum_comm
    _ ≤ ∑ a ∈ μ.supp, ∑ b ∈ μ.supp, (if Y b = Y a then μ.w a / w924815 μ Y a * μ.w b else 0) := by
        refine Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => ?_
        by_cases hyb : Y b = Y a
        · simp only [ite_eq_left hyb]
          rw [← Finset.mul_sum, ← Finset.sum_filter]
          have hc : 0 ≤ μ.w a / w924815 μ Y a * μ.w b :=
            mul_nonneg (div_nonneg (hμ.1 a) (w931818 μ hμ _)) (hμ.1 b)
          have h2 := mul_le_mul_of_nonneg_left
            (w008597 μ (fun ω => (X ω, Z ω)) (X a, Z b)) hc
          rw [mul_one] at h2
          convert h2
        · simp only [ite_eq_right hyb, Finset.sum_const_zero, le_refl]
    _ ≤ ∑ a ∈ μ.supp, μ.w a := by
        refine Finset.sum_le_sum fun a _ => ?_
        rw [← Finset.sum_filter, ← Finset.mul_sum]
        change μ.w a / w924815 μ Y a * w924815 μ Y a ≤ μ.w a
        by_cases hp0 : w924815 μ Y a = 0
        · rw [hp0, mul_zero]; exact hμ.1 a
        · rw [div_mul_cancel₀ _ hp0]
    _ = 1 := hμ.2

private lemma w664001 (μ : w403676 Ω) (hμ : μ.w249543) (X : Ω → α) (Y : Ω → β) (Z : Ω → γ)
    (w512847 : μ.w321621 Z Y) : μ.w974530 X Z ≤ μ.w974530 X Y := by
  have hT := w662504 μ hμ X Y Z w512847
  have key : ∀ ω ∈ μ.supp, μ.w ω * (1 - w924815 μ (fun ω => (X ω, Y ω)) ω * w924815 μ Z ω /
      (w924815 μ Y ω * w924815 μ (fun ω => (X ω, Z ω)) ω)) ≤
      μ.w ω * (log (w924815 μ Y ω) + log (w924815 μ (fun ω => (X ω, Z ω)) ω) -
        log (w924815 μ (fun ω => (X ω, Y ω)) ω) - log (w924815 μ Z ω)) := by
    intro ω hω
    rcases (hμ.1 ω).eq_or_lt with h | h
    · rw [← h, zero_mul, zero_mul]
    have p1 := h.trans_le (w427974 μ hμ (fun ω => (X ω, Y ω)) hω)
    have p2 := h.trans_le (w427974 μ hμ Z hω)
    have w042049 := h.trans_le (w427974 μ hμ Y hω)
    have w182631 := h.trans_le (w427974 μ hμ (fun ω => (X ω, Z ω)) hω)
    refine mul_le_mul_of_nonneg_left ?_ h.le
    have hu := one_sub_inv_le_log_of_pos (x := w924815 μ Y ω * w924815 μ (fun ω => (X ω, Z ω)) ω /
      (w924815 μ (fun ω => (X ω, Y ω)) ω * w924815 μ Z ω)) (by positivity)
    rw [log_div (by positivity) (by positivity), log_mul w042049.ne' w182631.ne', log_mul p1.ne' p2.ne', inv_div] at hu
    linarith
  rw [w974530, w974530, w915344, w915344, w915344, w915344]
  have hs := Finset.sum_le_sum key
  simp only [mul_sub, mul_add, mul_one, Finset.sum_sub_distrib, Finset.sum_add_distrib] at hs
  simp only [Finset.sum_neg_distrib]
  rw [hμ.2] at hs
  linarith

end w403676

open w403676 in
theorem w112242 : w003576 := by
  intro Ω α β γ μ X Y Z hμ
  have hXY : μ.w974530 X Y ≤ μ.w536605 X := by
    have h := w664001 μ hμ X (fun _ => ()) Y (fun _ _ _ _ _ => rfl)
    have e1 : μ.w536605 (fun ω => (X ω, ())) = μ.w536605 X :=
      w860075 μ fun ω _ ω' _ => by simp
    have e2 : μ.w536605 (fun _ : Ω => ()) = 0 := by
      rw [w915344]
      refine Finset.sum_eq_zero fun ω _ => ?_
      have : w924815 μ (fun _ : Ω => ()) ω = 1 := by
        unfold w924815 w987722
        simp [hμ.2]
      rw [this, log_one, mul_zero, neg_zero]
    simp only [w974530] at h ⊢
    rwa [e1, e2, sub_zero] at h
  refine ⟨w478367 μ hμ X Y, hXY, w347706 μ hμ X, w664001 μ hμ X Y Z, ?_, ?_⟩
  · intro h
    rw [w974530, sub_eq_zero]
    refine w860075 μ fun ω hω ω' w399353 => ⟨fun e => congrArg Prod.snd e, fun e => ?_⟩
    exact Prod.ext (h ω' w399353 ω hω e) e
  · have e1 : μ.w536605 (fun ω => ((X ω, Z ω), Y ω)) = μ.w536605 (fun ω => (X ω, (Y ω, Z ω))) :=
      w860075 μ fun ω _ ω' _ => by simp only [Prod.mk.injEq]; tauto
    have e2 : μ.w536605 (fun ω => (Z ω, Y ω)) = μ.w536605 (fun ω => (Y ω, Z ω)) :=
      w860075 μ fun ω _ ω' _ => by simp only [Prod.mk.injEq]; tauto
    simp only [w974530, e1, e2]
    ring

end w387988.w898504
