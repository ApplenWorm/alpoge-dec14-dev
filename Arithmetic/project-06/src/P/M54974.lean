module

public import P.M31031
import P.M75145
import P.M68907

@[expose] public section

open Filter Topology MeasureTheory Set
noncomputable section
namespace w357961
namespace v887503
open w919496 w529494
variable {L : Type*} [Lattice L] [w529494 L] (F G H : v887503 L)

theorem w922563 (r : ℝ) : 0 ≤ w282760 F G r := w858848 _ _

theorem w356484 : Antitone (w282760 F G) := fun _ _ h => w895721 _ (G.w728060 h)

theorem w878166 (r r' : ℝ) : w282760 F H (r + r') ≤ w282760 F G r + w282760 G H r' := by
  have := w668624 F.pt (w529494.shift r G.pt) (w529494.shift (r + r') H.pt)
  rwa [shift_add, w413175, ← shift_add] at this

theorem w494410 (r : ℝ) : w282760 F G (-r) = w282760 G F r + (F.w907786 - G.w907786) + r * rank L := by
  have h := w557622 F.pt (w529494.shift (-r) G.pt)
  have back : w529494.shift r (w529494.shift (-r) G.pt) = G.pt := by rw [w600119, w581254]
  rw [w439090, ← w413175 r (w529494.shift (-r) G.pt), back] at h
  simp only [w282760, w907786]
  linarith

theorem w439325 {r : ℝ} (hr : 0 ≤ r) : w282760 F F r = 0 := w644840 (F.chain r hr)

theorem w503664 {r r' : ℝ} (h : r ≤ r') : w282760 F G r - w282760 F G r' ≤ (r' - r) * rank L := by
  have h₁ := w878166 F G G r' (-(r' - r))
  rw [w494410, w439325 G (sub_nonneg.2 h), show r' + -(r' - r) = r by ring] at h₁
  linarith

theorem w240926 : Continuous (w282760 F G) := by
  refine (LipschitzWith.of_le_add_mul' (rank L) fun r r' => ?_).continuous
  have pos : 0 ≤ rank L * dist r r' := mul_nonneg w725575 dist_nonneg
  rcases le_total r r' with h | h
  · rw [dist_comm, Real.dist_eq, abs_of_nonneg (sub_nonneg.2 h)]
    linarith [w503664 F G h]
  · linarith [w356484 F G h]

theorem w827540 {β β' γ γ' : ℝ} (hβ : β ≤ β') (hγ : γ ≤ γ') :
    val (w529494.shift β F.pt ⊓ w529494.shift γ' G.pt) + val (w529494.shift β' F.pt ⊓ w529494.shift γ G.pt) ≤
    val (w529494.shift β' F.pt ⊓ w529494.shift γ' G.pt) + val (w529494.shift β F.pt ⊓ w529494.shift γ G.pt) := by
  have hF := F.w728060 hβ
  have hG := G.w728060 hγ
  rw [← w391512, inf_inf_inf_comm, inf_eq_left.2 hF, inf_eq_right.2 hG]
  exact add_le_add_left (w472769 (sup_le (inf_le_inf_right _ hF) (inf_le_inf_left _ hG))) _

theorem w432487 (β γ : ℝ) : val (w529494.shift β F.pt ⊓ w529494.shift γ G.pt) =
    F.w907786 + β * rank L - w282760 F G (γ - β) := by
  rw [w282760, ← w413175 β, ← shift_add, add_sub_cancel, rel, w439090, w907786, sub_sub_cancel]

theorem w825317 : ConvexOn ℝ univ (w282760 F G) := by
  refine w908247 (w240926 F G) fun r h pos => ?_
  have := w827540 F G pos (le_add_of_nonneg_right pos : r ≤ r + h)
  simp only [w432487, sub_zero, add_sub_cancel_right] at this
  linarith

theorem w509753 {φ : ℝ → ℝ} (h : IntegrableOn φ (Ioi 0)) {t : ℝ} (ht : 0 < t) :
    IntegrableOn (fun r => φ (t * r)) (Ioi 0) :=
  (integrableOn_Ioi_comp_mul_left_iff φ 0 ht).2 (by rwa [mul_zero])

theorem w686134 : IntegrableOn (w282760 F G) (Ioi 0) := by
  have w755921 : (0:ℝ) < 1 / 2 := one_half_pos
  refine ((w509753 F.w342715 w755921).add (w509753 G.w217880 w755921)).mono_nonneg
    (w240926 F G).aestronglyMeasurable (.of_forall (w922563 F G)) (.of_forall fun r => ?_)
  have := w878166 F o G (1 / 2 * r) (1 / 2 * r)
  rwa [← add_mul, add_halves, one_mul] at this

theorem w727521 : Tendsto (w282760 F G) atTop (𝓝 0) :=
  w662272 (w356484 F G) (w922563 F G) (w686134 F G)

theorem w958443 : Tendsto (fun r => w282760 F G r + r * rank L) atBot (𝓝 (F.w907786 - G.w907786)) := by
  have := ((w727521 G F).comp tendsto_neg_atBot_atTop).add_const (F.w907786 - G.w907786)
  rw [zero_add] at this
  refine this.congr fun r => ?_
  have h := w494410 F G (-r)
  rw [neg_neg] at h
  simp only [Function.comp, h]
  ring

theorem w789930 : 0 ≤ w559117 F G := Real.sqrt_nonneg _

theorem w821446 : w559117 F G ^ 2 = 2 * ∫ r in Ioi (0:ℝ), (w282760 F G r + w282760 G F r) :=
  Real.sq_sqrt (mul_nonneg zero_le_two (integral_nonneg fun r => add_nonneg (w922563 F G r) (w922563 G F r)))

theorem w749557 {t t' : ℝ} (ht : 0 < t) (ht' : 0 < t') (sum : t + t' = 1) :
    w559117 F H ^ 2 ≤ w559117 F G ^ 2 / t + w559117 G H ^ 2 / t' := by
  have int : ∀ F G : v887503 L, IntegrableOn (fun r => w282760 F G r + w282760 G F r) (Ioi 0) := fun F G =>
    (w686134 F G).add (w686134 G F)
  have scale : ∀ (F G : v887503 L) {t : ℝ}, 0 < t →
      w559117 F G ^ 2 / t = 2 * ∫ r in Ioi 0, (w282760 F G (t * r) + w282760 G F (t * r)) := fun F G t ht => by
    rw [integral_comp_mul_left_Ioi (fun r => w282760 F G r + w282760 G F r) 0 ht, mul_zero, w821446, smul_eq_mul]
    ring
  have i₁ := w509753 (int F G) ht
  have i₂ := w509753 (int G H) ht'
  rw [scale F G ht, scale G H ht', w821446, ← mul_add, ← integral_add i₁ i₂]
  refine mul_le_mul_of_nonneg_left (integral_mono (int F H) (i₁.add i₂) fun r => ?_) zero_le_two
  have h₁ := w878166 F G H (t * r) (t' * r)
  have h₂ := w878166 H G F (t' * r) (t * r)
  rw [← add_mul, sum, one_mul] at h₁
  rw [← add_mul, add_comm t', sum, one_mul] at h₂
  dsimp only
  linarith

theorem w838428 (h₁ : 0 < w559117 F G) (h₂ : 0 < w559117 G H) : w559117 F H ≤ w559117 F G + w559117 G H := by
  have pos := add_pos h₁ h₂
  have := w749557 F G H (div_pos h₁ pos) (div_pos h₂ pos) (by rw [← add_div, div_self pos.ne'])
  refine le_of_sq_le_sq (this.trans_eq ?_) pos.le
  field_simp

end v887503
end w357961
