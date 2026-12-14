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

theorem w356484 : Antitone (w282760 F G) := fun _ _ h => w895721 _ (v887503.w728060 G h)

theorem w878166 (r r' : ℝ) : w282760 F H (r + r') ≤ w282760 F G r + w282760 G H r' := by
  have h := w668624 F.pt (w529494.shift r G.pt) (w529494.shift r (w529494.shift r' H.pt))
  rw [w413175] at h
  simpa only [w282760, w529494.shift_add] using h

theorem w494410 (r : ℝ) : w282760 F G (-r) = w282760 G F r + (F.w907786 - G.w907786) + r * rank L := by
  have h := w413175 r F.pt (w529494.shift (-r) G.pt)
  rw [w529494.w600119, w529494.w581254] at h
  unfold w282760 w907786
  linarith [w557622 (w529494.shift r F.pt) G.pt, w529494.w439090 r F.pt]

theorem w439325 {r : ℝ} (hr : 0 ≤ r) : w282760 F F r = 0 := w644840 (F.chain r hr)

theorem w503664 {r r' : ℝ} (h : r ≤ r') : w282760 F G r - w282760 F G r' ≤ (r' - r) * rank L := by
  have h1 := w668624 F.pt (w529494.shift r' G.pt) (w529494.shift r G.pt)
  have h2 := w557622 (w529494.shift r' G.pt) (w529494.shift r G.pt)
  rw [w644840 (v887503.w728060 G h), w529494.w439090, w529494.w439090] at h2
  unfold w282760
  linarith

theorem w240926 : Continuous (w282760 F G) := by
  refine (LipschitzWith.of_le_add_mul' (rank L) fun x y => ?_).continuous
  rcases le_total x y with hxy | hxy
  · rw [dist_comm, Real.dist_eq, abs_of_nonneg (sub_nonneg.2 hxy)]
    linarith [w503664 F G hxy]
  · nlinarith [w356484 F G hxy, w529494.w725575 (L := L), dist_nonneg (x := x) (y := y)]

private theorem w805982 {a a' b b' : L} (ha : a ≤ a') (hb : b ≤ b') :
    val (a ⊓ b') + val (a' ⊓ b) ≤ val (a' ⊓ b') + val (a ⊓ b) := by
  have := w919496.w391512 (a ⊓ b') (a' ⊓ b)
  have := w472769 (sup_le (inf_le_inf_right b' ha) (inf_le_inf_left a' hb))
  have := w472769 (inf_le_inf (inf_le_left : a ⊓ b' ≤ a) (inf_le_right : a' ⊓ b ≤ b))
  linarith

theorem w827540 {β β' γ γ' : ℝ} (hβ : β ≤ β') (hγ : γ ≤ γ') :
    val (w529494.shift β F.pt ⊓ w529494.shift γ' G.pt)
      + val (w529494.shift β' F.pt ⊓ w529494.shift γ G.pt) ≤
    val (w529494.shift β' F.pt ⊓ w529494.shift γ' G.pt)
      + val (w529494.shift β F.pt ⊓ w529494.shift γ G.pt) :=
  w805982 (v887503.w728060 F hβ) (v887503.w728060 G hγ)

theorem w432487 (β γ : ℝ) : val (w529494.shift β F.pt ⊓ w529494.shift γ G.pt) =
    F.w907786 + β * rank L - w282760 F G (γ - β) := by
  have e : w529494.shift β F.pt ⊓ w529494.shift γ G.pt =
      w529494.shift β (F.pt ⊓ w529494.shift (γ - β) G.pt) := by
    rw [OrderIso.map_inf, ← w529494.shift_add, show β + (γ - β) = γ by ring]
  rw [e, w529494.w439090]
  unfold w282760 w919496.rel w907786
  ring

theorem w825317 : ConvexOn ℝ univ (w282760 F G) := by
  refine w908247 (w240926 F G) fun z h hh => ?_
  have e1 := w432487 F G 0 (z + h)
  have e2 := w432487 F G h z
  have w694113 := w432487 F G h (z + h)
  have w033666 := w432487 F G 0 z
  have t := w827540 F G hh (le_add_of_nonneg_right hh : z ≤ z + h)
  simp only [sub_zero, add_sub_cancel_right] at e1 w694113 w033666
  linarith

theorem w509753 {φ : ℝ → ℝ} (h : IntegrableOn φ (Ioi 0)) {t : ℝ} (ht : 0 < t) :
    IntegrableOn (fun r => φ (t * r)) (Ioi 0) :=
  (integrableOn_Ioi_comp_mul_left_iff φ 0 ht).mpr (by rwa [mul_zero])

theorem w686134 : IntegrableOn (w282760 F G) (Ioi 0) := by
  refine ((w509753 F.w342715 one_half_pos).add
    (w509753 G.w217880 one_half_pos)).mono'
      (w240926 F G).aestronglyMeasurable (ae_of_all _ fun r => ?_)
  rw [Real.norm_of_nonneg (w922563 F G r)]
  have h := w878166 F o G (1 / 2 * r) (1 / 2 * r)
  rw [← add_mul, add_halves, one_mul] at h
  exact h

theorem w727521 : Tendsto (w282760 F G) atTop (𝓝 0) :=
  w662272 (w356484 F G) (w922563 F G) (w686134 F G)

theorem w958443 :
    Tendsto (fun r => w282760 F G r + r * rank L) atBot (𝓝 (F.w907786 - G.w907786)) := by
  have h := ((w727521 G F).comp tendsto_neg_atBot_atTop).add_const (F.w907786 - G.w907786)
  rw [zero_add] at h
  refine h.congr fun r => ?_
  have := w494410 F G (-r)
  simp only [neg_neg, Function.comp_apply] at this ⊢
  linarith

theorem w789930 : 0 ≤ w559117 F G := Real.sqrt_nonneg _

theorem w821446 : w559117 F G ^ 2 = 2 * ∫ r in Ioi (0:ℝ), (w282760 F G r + w282760 G F r) :=
  Real.sq_sqrt (mul_nonneg two_pos.le (setIntegral_nonneg measurableSet_Ioi fun r _ =>
    add_nonneg (w922563 F G r) (w922563 G F r)))

theorem w749557 {t t' : ℝ} (ht : 0 < t) (ht' : 0 < t') (sum : t + t' = 1) :
    w559117 F H ^ 2 ≤ w559117 F G ^ 2 / t + w559117 G H ^ 2 / t' := by
  have iA := w509753 ((w686134 F G).add (w686134 G F)) ht
  have w571457 :=
    w509753 ((w686134 G H).add (w686134 H G)) ht'
  have w929975 := integral_comp_mul_left_Ioi (fun r => w282760 F G r + w282760 G F r) 0 ht
  have w010438 := integral_comp_mul_left_Ioi (fun r => w282760 G H r + w282760 H G r) 0 ht'
  simp only [mul_zero, smul_eq_mul, Pi.add_apply] at w929975 w010438 iA w571457
  have key : ∫ r in Ioi (0:ℝ), (w282760 F H r + w282760 H F r) ≤
      ∫ r in Ioi (0:ℝ), ((w282760 F G (t * r) + w282760 G F (t * r))
        + (w282760 G H (t' * r) + w282760 H G (t' * r))) := by
    refine setIntegral_mono ((w686134 F H).add (w686134 H F))
      (iA.add w571457) fun r => ?_
    have h1 := w878166 F G H (t * r) (t' * r)
    have h2 := w878166 H G F (t' * r) (t * r)
    rw [← add_mul, sum, one_mul] at h1
    rw [← add_mul, add_comm t', sum, one_mul] at h2
    linarith
  rw [integral_add iA w571457, w929975, w010438] at key
  simp only [w821446, div_eq_mul_inv]
  linarith

theorem w838428 (h₁ : 0 < w559117 F G) (h₂ : 0 < w559117 G H) :
    w559117 F H ≤ w559117 F G + w559117 G H := by
  have hab := add_pos h₁ h₂
  have h := w749557 F G H (div_pos h₁ hab) (div_pos h₂ hab)
    (by rw [← add_div, div_self hab.ne'])
  field_simp at h
  nlinarith [w789930 F H]

end v887503
end w357961
