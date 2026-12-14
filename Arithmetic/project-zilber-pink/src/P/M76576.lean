import P.M89175
import P.M05383
import P.M95248

set_option autoImplicit false
namespace w399838.v999912.w296983

theorem v791575 : w466965 := fun s ζ F R o b a n f d h z => by
  have u : w544874 900 a ⊆ w544874 1000 a := fun y m j => ⟨(m j).1, (m j).2.trans (by norm_num)⟩
  have l : ((F^[2] R : ℕ) : ℝ) ≤ (F^[3] R : ℕ) := Nat.cast_le.2 (o.mono R (by decide))
  have d' : DifferentiableOn ℂ (fun y => (f y)⁻¹) (w544874 1000 a) := d.differentiableOn.inv z
  have g := fun y m => (w609506 s ζ F R o b a n f d h y m).trans l
  have g' := fun y m => (w324574 o b n h (σ := -1) rfl (by simpa only [zpow_neg_one] using d') y m).trans l
  simp only [zpow_neg_one] at g'
  choose α i j using w421570 (d.differentiableOn.mono u) g (fun y m => z y (u m)) g'
  refine ⟨α, fun j => (i j).trans (Nat.cast_le.2 (o.le 3 R)), fun y m => ?_⟩
  have v := w755921 (d.differentiableOn.mono u) g (fun k => (neg_le_abs _).trans (i k)) (fun k y m => (j k y m).1) m
  have w := w755921 (d'.mono u) g' (fun k => (neg_neg (α k)).trans_le ((le_abs_self _).trans (i k))) (fun k y m => (j k y m).2) m
  simp only [neg_neg, norm_inv] at w
  simp only [zpow_neg, Finset.prod_inv_distrib] at v
  exact ⟨(mul_inv_le_iff₀ (Finset.prod_pos fun j _ => zpow_pos (norm_pos_iff.2 (m j).1) _)).1 v,
    (inv_mul_le_iff₀' (norm_pos_iff.2 (z y fun j => ⟨(m j).1, (m j).2.trans (by norm_num)⟩))).1 w⟩
end w399838.v999912.w296983
