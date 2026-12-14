module
public import P.M46938
public import P.M81364

@[expose] public section

noncomputable section
namespace w387988.w898504
open Finset Real w403676.w965567 w403676.w826894
open scoped Classical

private theorem w038500 {Ω₁ Ω₂ : Type} {μ₁ : w403676 Ω₁} {μ₂ : w403676 Ω₂} (h₁ : μ₁.w249543) (h₂ : μ₂.w249543) :
    (μ₁.v227210 μ₂).w249543 := by
  refine ⟨fun ω => mul_nonneg (h₁.1 _) (h₂.1 _), ?_⟩
  simp only [w403676.v227210]
  rw [Finset.sum_product, ← h₁.2]
  refine Finset.sum_congr rfl fun a _ => ?_
  dsimp only
  rw [← Finset.mul_sum, h₂.2, mul_one]

private theorem w749618 {Ω₁ Ω₂ : Type} (μ₁ : w403676 Ω₁) (μ₂ : w403676 Ω₂) (f : Ω₁ → ℝ) (g : Ω₂ → ℝ) :
    ∑ ω ∈ (μ₁.v227210 μ₂).supp, (μ₁.v227210 μ₂).w ω * (f ω.1 * g ω.2) =
      (∑ a ∈ μ₁.supp, μ₁.w a * f a) * (∑ b ∈ μ₂.supp, μ₂.w b * g b) := by
  simp only [w403676.v227210]
  rw [Finset.sum_product, Finset.sum_mul_sum]
  exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring

private theorem w006603 {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1 / 2) : -Real.log (1 - t) ≤ 2 * t := by
  have hpos : 0 < 1 - t := by linarith
  have hl := Real.log_le_sub_one_of_pos (inv_pos.2 hpos)
  rw [Real.log_inv] at hl
  have hi : (1 - t)⁻¹ ≤ 1 + 2 * t := by
    rw [inv_eq_one_div, div_le_iff₀ hpos]
    nlinarith
  linarith

private theorem w601431 {t : ℝ} (h : t < 1) : t ≤ -Real.log (1 - t) := by
  have := Real.log_le_sub_one_of_pos (show 0 < 1 - t by linarith)
  linarith

private theorem w214101 {t : ℝ} (ht : 0 < t) : Real.exp (-t) ≤ 1 / t := by
  rw [Real.exp_neg, inv_eq_one_div]
  exact one_div_le_one_div_of_le ht (by linarith [Real.add_one_le_exp t])

private def w542286 {G : Type} [AddCommGroup G] (δ u v : ℝ) (m₁ m₂ : G) (c₁ c₂ : G → ℝ) (s g : G) : ℝ :=
  if ¬ u ≤ δ then c₂ (s - g)
  else if ¬ v ≤ δ then c₁ g
  else if s = m₁ + m₂ then (if g = m₁ then 1 - (u + v) else (u + v) * c₁ g)
  else if g = s - m₂ then 1 / 3 else if g = m₁ then 1 / 3 else c₁ g / 3

section Kernel
variable {G : Type} [AddCommGroup G] {δ u v : ℝ} {m₁ m₂ : G} {c₁ c₂ : G → ℝ}

private theorem w282293 (hδ : δ ≤ 1 / 4) (hu : 0 ≤ u) (w573381 : 0 ≤ v) (hc₁ : ∀ g, 0 ≤ c₁ g)
    (hc₂ : ∀ g, 0 ≤ c₂ g) (s g : G) : 0 ≤ w542286 δ u v m₁ m₂ c₁ c₂ s g := by
  unfold w542286
  split_ifs <;> first | exact hc₁ _ | exact hc₂ _ | exact div_nonneg (hc₁ _) (by norm_num) | linarith | exact mul_nonneg (by linarith) (hc₁ _)

private theorem w403055 (hδ : δ ≤ 1 / 4) (hu : 0 ≤ u) (w573381 : 0 ≤ v) (hc₁ : ∀ g, 0 ≤ c₁ g)
    (hs₁ : ∀ T : Finset G, ∑ g ∈ T, c₁ g ≤ 1) (hs₂ : ∀ T : Finset G, ∑ g ∈ T, c₂ g ≤ 1)
    (s : G) (T : Finset G) : ∑ g ∈ T, w542286 δ u v m₁ m₂ c₁ c₂ s g ≤ 1 := by
  unfold w542286
  by_cases hu' : u ≤ δ
  swap
  · simp only [hu', not_false_eq_true, ite_true]
    rw [← Finset.sum_image (f := c₂) (s := T) (g := fun g => s - g) (fun a _ b _ h => sub_right_injective h)]
    exact hs₂ _
  simp only [hu', not_true_eq_false, ite_false]
  by_cases hv' : v ≤ δ
  swap
  · simp only [hv', not_false_eq_true, ite_true]
    exact hs₁ T
  simp only [hv', not_true_eq_false, ite_false]
  have h1 := hs₁ T
  have hsum : ∑ g ∈ T, c₁ g * (u + v) ≤ u + v := by
    rw [← Finset.sum_mul]; nlinarith
  split_ifs with hs
  · calc ∑ g ∈ T, (if g = m₁ then 1 - (u + v) else (u + v) * c₁ g)
        ≤ ∑ g ∈ T, ((if g = m₁ then 1 - (u + v) else 0) + c₁ g * (u + v)) := by
          refine Finset.sum_le_sum fun g _ => ?_
          split_ifs
          · nlinarith [hc₁ g]
          · linarith [mul_comm (u + v) (c₁ g)]
      _ ≤ 1 := by
          rw [Finset.sum_add_distrib, Finset.sum_ite_eq']
          split_ifs <;> linarith
  · calc ∑ g ∈ T, (if g = s - m₂ then 1 / 3 else if g = m₁ then 1 / 3 else c₁ g / 3)
        ≤ ∑ g ∈ T, ((if g = s - m₂ then 1 / 3 else 0) + (if g = m₁ then 1 / 3 else 0) + c₁ g / 3) := by
          refine Finset.sum_le_sum fun g _ => ?_
          have := hc₁ g
          split_ifs <;> linarith
      _ ≤ 1 := by
          rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq',
            ← Finset.sum_div]
          split_ifs <;> linarith

private theorem w974208 (hδ : δ ≤ 1 / 4) (w573381 : 0 ≤ v) {g y : G} (hg : 0 < c₁ g) (hy : 0 < c₂ y)
    (hgu : g ≠ m₁ → c₁ g ≤ u) : 0 < w542286 δ u v m₁ m₂ c₁ c₂ (g + y) g := by
  unfold w542286
  split_ifs with h1 h2 h3 h4 h5 w911673
  all_goals first
    | (rw [add_sub_cancel_left]; exact hy)
    | exact hg
    | linarith
    | exact mul_pos (by linarith [hgu ‹¬g = m₁›]) hg

end Kernel

section Kernel
variable {G : Type} [AddCommGroup G] {δ u v : ℝ} {m₁ m₂ : G} {c₁ c₂ : G → ℝ}

private theorem w820709 (hδ : δ ≤ 1 / 4) (hu : 0 ≤ u) (w573381 : 0 ≤ v) {g y : G}
    (hg : 0 < c₁ g) (hg1 : c₁ g ≤ 1) (hy : 0 < c₂ y) (hy1 : c₂ y ≤ 1) (hgu : g ≠ m₁ → c₁ g ≤ u) :
    -Real.log (w542286 δ u v m₁ m₂ c₁ c₂ (g + y) g) ≤
      (if u ≤ δ then 0 else 1) * -Real.log (c₂ y) + -Real.log (c₁ g) * (if v ≤ δ then 0 else 1) +
      ((if u ≤ δ then 2 * u else 0) + Real.log 3 * (if u ≤ δ ∧ g ≠ m₁ then 1 else 0)) * 1 +
      1 * ((if v ≤ δ then 2 * v else 0) + Real.log 3 * (if v ≤ δ ∧ y ≠ m₂ then 1 else 0)) +
      2 * -Real.log (c₁ g) * (if v ≤ δ ∧ y ≠ m₂ then 1 else 0) := by
  have l1 : 0 ≤ -Real.log (c₁ g) := by have := Real.log_nonpos hg.le hg1; linarith
  have w079641 : 0 ≤ -Real.log (c₂ y) := by have := Real.log_nonpos hy.le hy1; linarith
  have w166225 : 0 ≤ Real.log 3 := Real.log_nonneg (by norm_num)
  have w888256 : -Real.log (1 / 3) = Real.log 3 := by rw [one_div, Real.log_inv, neg_neg]
  unfold w542286
  by_cases hu' : u ≤ δ
  swap
  · simp only [hu', not_false_eq_true, ite_true, ite_false, add_sub_cancel_left, false_and]
    split_ifs <;> nlinarith
  by_cases hv' : v ≤ δ
  swap
  · simp only [hu', hv', not_true_eq_false, not_false_eq_true, ite_true, ite_false, false_and]
    split_ifs <;> nlinarith
  simp only [hu', hv', not_true_eq_false, ite_true, ite_false, true_and]
  by_cases hs : g + y = m₁ + m₂
  · simp only [hs, ite_true]
    by_cases hgm : g = m₁
    · have w895458 : y = m₂ := by rw [hgm] at hs; exact add_left_cancel hs
      simp only [hgm, w895458, ite_true, ne_eq, not_true_eq_false, ite_false]
      have := w006603              (add_nonneg hu w573381) (by linarith)
      nlinarith
    · have w895458 : y ≠ m₂ := fun h => hgm (add_right_cancel (h ▸ hs))
      simp only [hgm, w895458, ite_false, ne_eq, not_false_eq_true, ite_true]
      have hcu := hgu hgm
      have hτ : 0 < u + v := by linarith
      rw [Real.log_mul hτ.ne' hg.ne']
      have := Real.log_le_log hg (show c₁ g ≤ u + v by linarith)
      nlinarith
  · simp only [hs, ite_false]
    by_cases h5 : g = g + y - m₂
    · have w895458 : y = m₂ := by
        have h' : y - m₂ = 0 := by
          calc y - m₂ = (g + y - m₂) - g := by abel
            _ = 0 := by rw [← h5, sub_self]
        exact sub_eq_zero.mp h'
      have hgm : g ≠ m₁ := fun h => hs (by rw [h, w895458])
      simp only [← h5, ite_true, hgm, ne_eq, not_false_eq_true]
      rw [w888256]
      split_ifs
      nlinarith
    · have w895458 : y ≠ m₂ := fun h => h5 (by rw [h]; abel)
      simp only [h5, w895458, ite_false, ne_eq, not_false_eq_true, ite_true]
      by_cases hgm : g = m₁
      · simp only [hgm, ite_true, not_true_eq_false, ite_false]
        rw [w888256]
        rw [hgm] at l1
        nlinarith
      · simp only [hgm, ite_false, not_false_eq_true, ite_true]
        rw [Real.log_div hg.ne' (by norm_num)]
        nlinarith

end Kernel

private theorem w373111 {ε L δ H₁ H₂ p₁ p₂ q₁ q₂ : ℝ} (w195725 : L * ε = 7) (hL : 1 ≤ L) (w522544 : 0 < δ)
    (hδ1 : δ ≤ 1) (hδ2 : δ ^ 2 ≤ ε / 14) (hH₁ : 0 ≤ H₁) (hH₂ : 0 ≤ H₂) (hs : H₁ + H₂ < δ ^ 3)
    (hp₁ : L * p₁ ≤ H₁) (hp₂ : L * p₂ ≤ H₂) (hq₁ : δ * q₁ ≤ H₁) (hq₂ : δ * q₂ ≤ H₂) (w505306 : 0 ≤ p₁)
    (w621220 : 0 ≤ p₂) :
    q₁ * H₂ + H₁ * q₂ + (2 + Real.log 3) * p₁ + (2 + Real.log 3) * p₂ + 2 * H₁ * p₂ ≤ ε * (H₁ + H₂) := by
  have w166225 : Real.log 3 ≤ 2 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 3 by norm_num); linarith
  have w224369 : 0 ≤ Real.log 3 := Real.log_nonneg (by norm_num)
  set S := H₁ + H₂ with hS
  have hS0 : 0 ≤ S := by linarith
  have w174466 : δ ^ 3 ≤ δ ^ 2 := by nlinarith [sq_nonneg δ]
  have e1 : δ * (q₁ * H₂ + H₁ * q₂) ≤ 2 * H₁ * H₂ := by nlinarith
  have e2 : 2 * H₁ * H₂ ≤ S * δ ^ 3 / 2 := by nlinarith [sq_nonneg (H₁ - H₂)]
  have w694113 : q₁ * H₂ + H₁ * q₂ ≤ S * δ ^ 2 / 2 := by
    refine le_of_mul_le_mul_left ?_ w522544
    nlinarith
  have w033666 : 7 * (p₁ + p₂) ≤ S * ε := by nlinarith
  have w574061 : p₂ ≤ H₂ := by nlinarith
  have w727708 : 2 * H₁ * p₂ ≤ S * δ ^ 2 / 2 := by nlinarith
  have w586233 : (2 + Real.log 3) * p₁ + (2 + Real.log 3) * p₂ ≤ 4 * (p₁ + p₂) := by nlinarith
  nlinarith

private theorem w149072 {Ω : Type} (μ : w403676 Ω) (E : Ω → Prop) :
    ∑ ω ∈ μ.supp, μ.w ω * (if E ω then 1 else 0) = μ.w987722 E := by
  rw [w403676.w987722, Finset.sum_filter]
  exact Finset.sum_congr rfl fun ω _ => by split_ifs <;> simp


private theorem w841149 {Ω₁ Ω₂ : Type} {μ₁ : w403676 Ω₁} {μ₂ : w403676 Ω₂} (h₁ : μ₁.w249543) (h₂ : μ₂.w249543)
    (F₁ w625884 A₁ : Ω₁ → ℝ) (w702705 F₂ A₂ E₂ : Ω₂ → ℝ) :
    ∑ ω ∈ (μ₁.v227210 μ₂).supp, (μ₁.v227210 μ₂).w ω *
      (F₁ ω.1 * w702705 ω.2 + w625884 ω.1 * F₂ ω.2 + A₁ ω.1 + A₂ ω.2 + 2 * w625884 ω.1 * E₂ ω.2) =
    (∑ a ∈ μ₁.supp, μ₁.w a * F₁ a) * (∑ b ∈ μ₂.supp, μ₂.w b * w702705 b) +
      (∑ a ∈ μ₁.supp, μ₁.w a * w625884 a) * (∑ b ∈ μ₂.supp, μ₂.w b * F₂ b) + ∑ a ∈ μ₁.supp, μ₁.w a * A₁ a +
      ∑ b ∈ μ₂.supp, μ₂.w b * A₂ b + 2 * (∑ a ∈ μ₁.supp, μ₁.w a * w625884 a) * (∑ b ∈ μ₂.supp, μ₂.w b * E₂ b) := by
  have e1 := w749618 μ₁ μ₂ F₁ w702705
  have e2 := w749618 μ₁ μ₂ w625884 F₂
  have w694113 := w749618 μ₁ μ₂ A₁ (fun _ => 1)
  have w033666 := w749618 μ₁ μ₂ (fun _ => 1) A₂
  have w574061 := w749618 μ₁ μ₂ w625884 E₂
  simp only [mul_one, one_mul, h₁.2, h₂.2] at w694113 w033666
  rw [← e1, ← e2, ← w694113, ← w033666, mul_assoc, ← w574061, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun ω _ => by ring

section Side
variable {Ω α G : Type} [Nonempty G] (μ : w403676 Ω) (hμ : μ.w249543) (x : Ω → G) (al : Ω → α) {L δ : ℝ}
include hμ

private theorem w112648 (hδ : δ = Real.exp (-L)) :
    L * ∑ a ∈ μ.supp, μ.w a * (if w782589 μ x al (al a) ≤ δ ∧ x a ≠ w850790 μ x al (al a) then 1 else 0) ≤
      μ.w974530 x al := by
  rw [w009734 μ hμ.1, Finset.mul_sum]
  refine Finset.sum_le_sum fun a ha => ?_
  rcases (hμ.1 a).eq_or_lt with h0 | h0
  · rw [← h0]; simp
  have hc := w667061 μ hμ x al ha h0
  have w308160 : 0 ≤ -Real.log (w460492 μ x al (x a) (al a)) := by
    have := Real.log_nonpos hc.le (w460270 μ hμ x al _ _).2; linarith
  unfold w460492 at hc w308160
  split_ifs with hE
  · have hcu := w624350 μ hμ x al hE.2
    unfold w460492 at hcu
    have w463900 := Real.log_le_log hc (hcu.trans hE.1)
    rw [hδ, Real.log_exp] at w463900
    nlinarith
  · nlinarith

private theorem w536440 :
    δ * ∑ a ∈ μ.supp, μ.w a * (if w782589 μ x al (al a) ≤ δ then 0 else 1) ≤ μ.w974530 x al := by
  rw [w009734 μ hμ.1, Finset.mul_sum]
  refine Finset.sum_le_sum fun a ha => ?_
  rcases (hμ.1 a).eq_or_lt with h0 | h0
  · rw [← h0]; simp
  have hc := w667061 μ hμ x al ha h0
  have w308160 : 0 ≤ -Real.log (w460492 μ x al (x a) (al a)) := by
    have := Real.log_nonpos hc.le (w460270 μ hμ x al _ _).2; linarith
  have w672386 := w709224 μ x al ha
  unfold w460492 at hc w308160 w672386
  split_ifs with hF
  · nlinarith
  · have hu1 : w782589 μ x al (al a) < 1 := by linarith
    have h1 := w601431 hu1
    have h2 := Real.log_le_log hc w672386
    nlinarith

private theorem w918050 :
    ∑ a ∈ μ.supp, μ.w a * ((if w782589 μ x al (al a) ≤ δ then 2 * w782589 μ x al (al a) else 0) +
      Real.log 3 * (if w782589 μ x al (al a) ≤ δ ∧ x a ≠ w850790 μ x al (al a) then 1 else 0)) =
    (2 + Real.log 3) *
      ∑ a ∈ μ.supp, μ.w a * (if w782589 μ x al (al a) ≤ δ ∧ x a ≠ w850790 μ x al (al a) then 1 else 0) := by
  have h := w901730 μ hμ x al (fun a => w782589 μ x al a ≤ δ)
  rw [← w149072] at h
  have h2 : ∑ a ∈ μ.supp, μ.w a * (if w782589 μ x al (al a) ≤ δ then 2 * w782589 μ x al (al a) else 0) =
      2 * ∑ a ∈ μ.supp, μ.w a * (if w782589 μ x al (al a) ≤ δ then w782589 μ x al (al a) else 0) := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun a _ => by split_ifs <;> ring
  simp only [mul_add, Finset.sum_add_distrib]
  rw [h2, h]
  simp only [Finset.mul_sum]
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun a _ => by ring

end Side

private theorem w647240 {Ω₁ Ω₂ G α β : Type} [AddCommGroup G] {ε : ℝ} (hε0 : 0 < ε) (w316566 : ε ≤ 1)
    (μ₁ : w403676 Ω₁) (μ₂ : w403676 Ω₂) (x : Ω₁ → G) (al : Ω₁ → α) (y : Ω₂ → G) (be : Ω₂ → β)
    (h₁ : μ₁.w249543) (h₂ : μ₂.w249543) (hH₁ : 0 ≤ μ₁.w974530 x al) (hH₂ : 0 ≤ μ₂.w974530 y be)
    (hs : μ₁.w974530 x al + μ₂.w974530 y be < Real.exp (-21 / ε)) :
    (μ₁.v227210 μ₂).w974530 (fun ω => x ω.1) (fun ω => (al ω.1, be ω.2, x ω.1 + y ω.2)) ≤
      ε * (μ₁.w974530 x al + μ₂.w974530 y be) := by
  obtain ⟨L, w842274⟩ : ∃ L : ℝ, L = 7 / ε := ⟨_, rfl⟩
  obtain ⟨δ, w930953⟩ : ∃ δ : ℝ, δ = Real.exp (-L) := ⟨_, rfl⟩
  have w566668 : 7 ≤ L := by rw [w842274, le_div_iff₀ hε0]; linarith
  have w195725 : L * ε = 7 := by rw [w842274]; field_simp
  have w522544 : 0 < δ := w930953 ▸ Real.exp_pos _
  have hδ1 : δ ≤ 1 / 4 := by
    have := w214101 (show (0 : ℝ) < L by linarith)
    have : 1 / L ≤ 1 / 7 := one_div_le_one_div_of_le (by norm_num) w566668
    rw [w930953]; linarith
  have w174466 : Real.exp (-21 / ε) = δ ^ 3 := by
    rw [w930953, ← Real.exp_nat_mul]; congr 1; rw [w842274]; push_cast; ring
  have hδ2 : δ ^ 2 ≤ ε / 14 := by
    have h2 : δ ^ 2 = Real.exp (-(2 * L)) := by rw [w930953, ← Real.exp_nat_mul]; congr 1; push_cast; ring
    rw [h2]
    have := w214101 (show (0 : ℝ) < 2 * L by linarith)
    have : 1 / (2 * L) = ε / 14 := by rw [w842274]; field_simp; ring
    linarith
  have hc₁ := w460270 μ₁ h₁ x al
  have hc₂ := w460270 μ₂ h₂ y be
  have hu : ∀ a, 0 ≤ w782589 μ₁ x al a := fun a => by have := (hc₁ (w850790 μ₁ x al a) a).2; unfold w782589; linarith
  have w573381 : ∀ b, 0 ≤ w782589 μ₂ y be b := fun b => by have := (hc₂ (w850790 μ₂ y be b) b).2; unfold w782589; linarith
  have hw : ∀ ω ∈ (μ₁.v227210 μ₂).supp, 0 < (μ₁.v227210 μ₂).w ω →
      ω.1 ∈ μ₁.supp ∧ ω.2 ∈ μ₂.supp ∧ 0 < μ₁.w ω.1 ∧ 0 < μ₂.w ω.2 := by
    intro ω hω hpos
    simp only [w403676.v227210, Finset.mem_product] at hω hpos
    refine ⟨hω.1, hω.2, lt_of_le_of_ne (h₁.1 _) fun h => ?_, lt_of_le_of_ne (h₂.1 _) fun h => ?_⟩ <;>
      rw [← h] at hpos <;> simp at hpos
  have hG := w922613 (μ₁.v227210 μ₂) (w038500 h₁ h₂) (fun ω => x ω.1)
    (fun ω => (al ω.1, be ω.2, x ω.1 + y ω.2))
    (fun g p => w542286 δ (w782589 μ₁ x al p.1) (w782589 μ₂ y be p.2.1) (w850790 μ₁ x al p.1) (w850790 μ₂ y be p.2.1)
      (fun g => w460492 μ₁ x al g p.1) (fun h => w460492 μ₂ y be h p.2.1) p.2.2 g)
    (fun g p => w282293 hδ1 (hu _) (w573381 _) (fun g => (hc₁ g _).1) (fun g => (hc₂ g _).1) _ _)
    (fun p => w403055 hδ1 (hu _) (w573381 _) (fun g => (hc₁ g _).1)
      (fun T => w259573 μ₁ h₁ x al T _) (fun T => w259573 μ₂ h₂ y be T _) _ _)
    (fun ω hω hpos => by
      obtain ⟨h1, h2, hw1, w503105⟩ := hw ω hω hpos
      exact w974208 hδ1 (w573381 _) (w667061 μ₁ h₁ x al h1 hw1) (w667061 μ₂ h₂ y be h2 w503105)
        (fun w713276 => w624350 μ₁ h₁ x al w713276))
  obtain ⟨w625884, hℓ₁⟩ : ∃ f : Ω₁ → ℝ, f = fun a => -Real.log (w460492 μ₁ x al (x a) (al a)) := ⟨_, rfl⟩
  obtain ⟨w702705, hℓ₂⟩ : ∃ f : Ω₂ → ℝ, f = fun b => -Real.log (w460492 μ₂ y be (y b) (be b)) := ⟨_, rfl⟩
  obtain ⟨F₁, hF₁⟩ : ∃ f : Ω₁ → ℝ, f = fun a => if w782589 μ₁ x al (al a) ≤ δ then 0 else 1 := ⟨_, rfl⟩
  obtain ⟨F₂, hF₂⟩ : ∃ f : Ω₂ → ℝ, f = fun b => if w782589 μ₂ y be (be b) ≤ δ then 0 else 1 := ⟨_, rfl⟩
  obtain ⟨E₁, w371426⟩ : ∃ f : Ω₁ → ℝ,
      f = fun a => if w782589 μ₁ x al (al a) ≤ δ ∧ x a ≠ w850790 μ₁ x al (al a) then 1 else 0 := ⟨_, rfl⟩
  obtain ⟨E₂, w463963⟩ : ∃ f : Ω₂ → ℝ,
      f = fun b => if w782589 μ₂ y be (be b) ≤ δ ∧ y b ≠ w850790 μ₂ y be (be b) then 1 else 0 := ⟨_, rfl⟩
  obtain ⟨A₁, hA₁⟩ : ∃ f : Ω₁ → ℝ, f = fun a =>
      (if w782589 μ₁ x al (al a) ≤ δ then 2 * w782589 μ₁ x al (al a) else 0) + Real.log 3 * E₁ a := ⟨_, rfl⟩
  obtain ⟨A₂, hA₂⟩ : ∃ f : Ω₂ → ℝ, f = fun b =>
      (if w782589 μ₂ y be (be b) ≤ δ then 2 * w782589 μ₂ y be (be b) else 0) + Real.log 3 * E₂ b := ⟨_, rfl⟩
  refine hG.trans ((Finset.sum_le_sum (g := fun ω : Ω₁ × Ω₂ => (μ₁.v227210 μ₂).w ω *
      (F₁ ω.1 * w702705 ω.2 + w625884 ω.1 * F₂ ω.2 + A₁ ω.1 + A₂ ω.2 + 2 * w625884 ω.1 * E₂ ω.2)) fun ω hω => ?_).trans ?_)
  · rcases ((w038500 h₁ h₂).1 ω).eq_or_lt with h0 | h0
    · simp only [← h0, zero_mul, le_refl]
    obtain ⟨h1, h2, hw1, w503105⟩ := hw ω hω h0
    refine mul_le_mul_of_nonneg_left ?_ h0.le
    have := w820709 hδ1 (hu _) (w573381 _) (w667061 μ₁ h₁ x al h1 hw1) (hc₁ _ _).2
      (w667061 μ₂ h₂ y be h2 w503105) (hc₂ _ _).2 (fun w713276 => w624350 μ₁ h₁ x al w713276)
      (δ := δ) (m₁ := w850790 μ₁ x al (al ω.1)) (m₂ := w850790 μ₂ y be (be ω.2)) (u := w782589 μ₁ x al (al ω.1))
      (v := w782589 μ₂ y be (be ω.2)) (c₁ := fun g => w460492 μ₁ x al g (al ω.1))
      (c₂ := fun h => w460492 μ₂ y be h (be ω.2)) (g := x ω.1) (y := y ω.2)
    subst hℓ₁ hℓ₂ hF₁ hF₂ w371426 w463963 hA₁ hA₂
    simp only [mul_one, one_mul] at this
    exact this
  · rw [w841149 h₁ h₂]
    have hp₁ := w112648 μ₁ h₁ x al w930953
    have hp₂ := w112648 μ₂ h₂ y be w930953
    have hq₁ := w536440 (δ := δ) μ₁ h₁ x al
    have hq₂ := w536440 (δ := δ) μ₂ h₂ y be
    have w685143 := w918050 (δ := δ) μ₁ h₁ x al
    have w722585 := w918050 (δ := δ) μ₂ h₂ y be
    have w818688 := (w009734 μ₁ h₁.1 x al).symm
    have w309953 := (w009734 μ₂ h₂.1 y be).symm
    have w505306 : 0 ≤ ∑ a ∈ μ₁.supp, μ₁.w a * E₁ a :=
      Finset.sum_nonneg fun a _ => mul_nonneg (h₁.1 a) (by rw [w371426]; dsimp only; split_ifs <;> norm_num)
    have w621220 : 0 ≤ ∑ b ∈ μ₂.supp, μ₂.w b * E₂ b :=
      Finset.sum_nonneg fun b _ => mul_nonneg (h₂.1 b) (by rw [w463963]; dsimp only; split_ifs <;> norm_num)
    subst hℓ₁ hℓ₂ hF₁ hF₂ w371426 w463963 hA₁ hA₂
    unfold w460492 at *
    rw [w685143, w722585, w818688, w309953]
    have key := w373111 w195725 (by linarith) w522544 (by linarith) hδ2 hH₁ hH₂ (w174466 ▸ hs) hp₁ hp₂ hq₁ hq₂
      w505306 w621220
    linarith

theorem w180964 : w435369 := by
  intro w760503 ε hε0 w316566 Ω₁ Ω₂ G α β γ _ μ₁ μ₂ x al y be W h₁ h₂ hW hs
  have hmono := (w760503 (μ₁.v227210 μ₂) (fun ω => x ω.1) (fun ω => (al ω.1, be ω.2, x ω.1 + y ω.2)) W
    (w038500 h₁ h₂)).2.2.2.1 hW
  exact hmono.trans
    (w647240 hε0 w316566 μ₁ μ₂ x al y be h₁ h₂ (w760503 μ₁ x al al h₁).1 (w760503 μ₂ y be be h₂).1 hs)

end w387988.w898504
