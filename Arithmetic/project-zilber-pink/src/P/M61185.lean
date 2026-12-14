module
public import P.M31911
public import P.M21313
public import P.M63950
public import P.M90161
public import P.M83406
public import P.M88122
public import P.M65838
public import P.M71103
public import P.M96917
public import P.M52114

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace w883580.Field.w832911
open w357961 w903466 v767560 w080701

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : v166225 L)

namespace w257681

theorem w344017 (ν : h.v001272) (s : Finset (v921748 L)) (u : ∀ p : v921748 L, (h.A.res p.1.P).M.F) :
    w344779 h ν s u ⊥ = 0 := by
  have hr : ∀ p : v921748 L, (h.res p).red (⊥ : h.W.M.Sub Unit) = ⊥ := fun p =>
    w694147.w974805 (by
      rw [w322504.w230914, (h.res p).w884336, w322504.w629957])
  simp [w344779, h.w896942, w877358.w422231, hr, w560912.w390320, v556251.w753899 (ν.n _).pt.2]

theorem w840402 (ν : h.v001272) (s : Finset (v921748 L)) (u : ∀ p : v921748 L, (h.A.res p.1.P).M.F)
    (w850081 : ∀ p, (u p).v463997 = 0) : w344779 h ν s u ⊤ = 0 := by
  have hb : ∀ p : v921748 L, (h.v485645 p).T.w605439 ((h.v485645 p).w199037 ⊤) (ν.n p).pt.1 = 0 := fun p => by
    have h1 := v556251.w034898 (ι := Unit) (ν.n p).pt.2
    have h2 := ν.w907786 p
    simp only [w877358.w907786] at h2
    have w462571 : v747052.Sub.pow Unit (h.v485645 p).T.o = (h.v485645 p).T.o := v747052.Sub.ext fun x => by
      rw [v747052.Sub.v998217]
      exact ⟨fun hx => hx (), fun hx _ => hx⟩
    rw [w877358.w557385]
    rw [w462571] at h1
    simpa [h2] using h1
  simp [w344779, h.w415814, hb, (h.res _).w771813, w560912.w226703, w560912.w120078, w850081]

theorem w854693 (p : v921748 L) : v296260 ((h.A.res p.1.P).M.Sub Unit) = 1 := by
  rw [w322504.w948958]; exact (h.A.res p.1.P).mass

theorem w863117 {𝔏 : Type} [w694147 𝔏] (hm : v296260 𝔏 = 1) (x B : w560912 𝔏) :
    w530770 x B.w219048 = w530770 x B - x.v463997 * B.v463997 := by
  have h1 := w560912.w401340 hm x B.w219048
  have h2 := w560912.w401340 hm x B
  rw [w560912.w549154 hm, w560912.w432460 hm, mul_zero, sub_zero] at h1
  linarith

theorem w932200 {𝔏 : Type} [w694147 𝔏] (hm : v296260 𝔏 = 1) (x B : w560912 𝔏) :
    w530770 x.w219048 B.w219048 = w530770 x B.w219048 := by
  have h1 := w560912.w401340 hm x B.w219048
  rw [w560912.w549154 hm, w560912.w432460 hm, mul_zero, sub_zero] at h1
  exact h1

theorem w947515 {𝔏 : Type} [w694147 𝔏] (hm : v296260 𝔏 = 1) (x y : w560912 𝔏) :
    w225675 (x ⊞₂ y).w219048 ^ 2 = w530770 x (x ⊞₂ y).w219048 + w530770 y (x ⊞₂ y).w219048 := by
  rw [w863117 hm, w863117 hm, w560912.w643623 hm, w859841.w038111, w560912.w115079,
    w044525 x, w044525 y]
  ring

def v081207 (R : ℝ) : ℝ≥0 := Real.toNNReal (4 * R)⁻¹

theorem w549209 {R : ℝ} (hR : 0 < R) : (v081207 R : ℝ) = (4 * R)⁻¹ :=
  Real.coe_toNNReal _ (by positivity)

theorem w085013 {𝔏 : Type} [w694147 𝔏] {B : w560912 𝔏} {R : ℝ} (hR : 0 < R) (hB : w032032 B (R + R)) :
    (v081207 R • B.w219048).step ((-(2 * R) - B.v463997) / (4 * R)) = ⊤ ∧
      ∀ a, (-(2 * R) - B.v463997) / (4 * R) + 1 < a → (v081207 R • B.w219048).step a = ⊥ := by
  unfold w032032 at hB
  obtain ⟨hB1, w347809⟩ := hB
  have w713276 : v081207 R ≠ 0 := by
    intro h0
    have h1 := w549209 hR
    rw [h0, NNReal.coe_zero] at h1
    have h2 : (0 : ℝ) < (4 * R)⁻¹ := by positivity
    linarith
  have w424931 : ∀ a, (v081207 R • B.w219048).step a = B.step (a * (4 * R) + B.v463997) := fun a => by
    rw [w560912.w927538 w713276, w560912.w219048, w560912.w328518, w549209 hR, div_inv_eq_mul, sub_neg_eq_add]
  have h4 : (0 : ℝ) < 4 * R := by positivity
  refine ⟨?_, fun a ha => ?_⟩
  · rw [w424931]
    have he : (-(2 * R) - B.v463997) / (4 * R) * (4 * R) + B.v463997 = -(R + R) := by
      rw [div_mul_cancel₀ _ h4.ne']; ring
    rw [he]; exact hB1
  · rw [w424931]
    apply w347809
    have hm := mul_lt_mul_of_pos_right ha h4
    rw [add_mul, div_mul_cancel₀ _ h4.ne'] at hm
    linarith

def w829422 (y z : h.W.M.F) (R : ℝ) (p : v921748 L) : (h.A.res p.1.P).M.F :=
  v081207 R • (h.w420401 p y ⊞₂ h.w420401 p z).w219048

theorem w648851 (p : v921748 L) (y z : h.W.M.F) {R : ℝ} (hR : 0 < R) :
    h.w046855 p y z R = w530770 (h.w420401 p y) (w829422 h y z R p) + w530770 (h.w420401 p z) (w829422 h y z R p) -
      w530770 (h.w420401 p (y ⊞₂ z)) (w829422 h y z R p) := by
  have hm := w854693 h p
  unfold v166225.w046855 w829422
  rw [w659468, w659468, w659468, w549209 hR, w932200 hm, w947515 hm]
  rw [div_eq_mul_inv]; ring

end w257681

theorem w631431 : ∃ c : ℝ, ∀ w809109 ≥ c, h.w292158 w809109 := by
  refine ⟨96, fun w809109 w916902 => ?_⟩
  intro y z δ R hδ w899938 w971534 w001209 my w646542 ν s hs
  have hR : 0 < R := lt_of_lt_of_le hδ w899938
  have w850081 : ∀ p, (w257681.w829422 h y z R p).v463997 = 0 := fun p => by
    unfold w257681.w829422
    rw [w560912.w064075, w560912.w432460 (w257681.w854693 h p), mul_zero]
  have w761905 : w032032 y R := by unfold w032032; exact ⟨my.2.1, my.2.2⟩
  have w662402 : w032032 z R := by unfold w032032; exact ⟨w646542.2.1, w646542.2.2⟩
  have w624315 := fun p : v921748 L => w257681.w085013 hR
    (w032032.box ((v166225.w570184 h p (y := y) (δ := δ) (R := R)).1 w761905)
      ((v166225.w570184 h p (y := z) (δ := δ) (R := R)).1 w662402))
  have hsup : ∀ S ∈ {S | h.W.v968609 S}, ∀ S' ∈ {S | h.W.v968609 S},
      w344779 h ν s (w257681.w829422 h y z R) S + w344779 h ν s (w257681.w829422 h y z R) S' - 4 ≤
        w344779 h ν s (w257681.w829422 h y z R) (S ⊔ S') + w344779 h ν s (w257681.w829422 h y z R) (S ⊓ S') :=
    fun S hS S' hS' => w073836 h ν s (w257681.w829422 h y z R) hs
      (fun p => (-(2 * R) - (h.w420401 p y ⊞₂ h.w420401 p z).v463997) / (4 * R)) (fun p => (w624315 p).1)
      (fun p a ha => (w624315 p).2 a ha) w850081 hS hS'
  have w309768 := w883580.Field.w088303 (w344779 h ν s (w257681.w829422 h y z R)) {S | h.W.v968609 S}
    (fun a ha b hb => v747052.v968609.sup ha hb) (fun a ha b hb => v747052.v968609.inf ha hb)
    (w257681.w344017 h ν s _) (w257681.w840402 h ν s _ w850081) (by norm_num : (0 : ℝ) ≤ 4)
    hsup (fun a => w971534.2 a) (fun a => w001209.2 a) hδ w899938 my w646542
  rw [w126040 h ν s _ w850081 w971534, w126040 h ν s _ w850081 w001209,
    w126040 h ν s _ w850081 (h.w939227 w971534 w001209)] at w309768
  have hsum : ∑ p ∈ s, h.w866283 p * h.w046855 p y z R =
      ∑ p ∈ s, h.w866283 p * w530770 (h.w420401 p y) (w257681.w829422 h y z R p) +
        ∑ p ∈ s, h.w866283 p * w530770 (h.w420401 p z) (w257681.w829422 h y z R p) -
        ∑ p ∈ s, h.w866283 p * w530770 (h.w420401 p (y ⊞₂ z)) (w257681.w829422 h y z R p) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [w257681.w648851 h p y z hR]; ring
  have hl : 0 ≤ R * Real.log (2 * R / δ) :=
    mul_nonneg hR.le (Real.log_nonneg (by rw [le_div_iff₀ hδ]; linarith))
  have key : 96 * (R * Real.log (2 * R / δ)) ≤ w809109 * (R * Real.log (2 * R / δ)) :=
    mul_le_mul_of_nonneg_right w916902 hl
  rw [hsum]
  nlinarith

end w883580.Field.w832911
