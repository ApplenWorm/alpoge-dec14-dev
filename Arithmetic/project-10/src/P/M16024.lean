import P.M74285
import P.M69044
import P.M48617
import P.M80197

open scoped NNReal BigOperators
noncomputable section
namespace w439130.E.w999802
open w357961 w357961.w080701 w357961.w080701.w849039 w357961.w080701.w502244 w357961.w080701.w551233 w903466

theorem w203391 : w127799 := by
  intro p _ _ W _ n j k l η Δ D L c E₁ E₂ Z y x h hj hk hc hE hi hy hx s
  obtain ⟨O, hG', -⟩ := L.step j
  have hG := L.good j
  have hj' : j + 1 ≤ n := hj
  have w396107 : ((L.G j).up (j + 1)).up n = (L.G j).up n := w204390 j.le_succ hj' _
  have shift : w229237 (w583508.mul (w170394 η l) ((L.G (j + 1)).up n)) (w583508.mul (w170394 η l) ((L.G j).up n)) := by
    refine w229237.smul (fun L₁ L₂ hL => ?_) _
    rw [← w396107]
    exact w365471 hj' (fun _ _ hL' => by simpa only [one_smul] using hG'.shift h hG le_rfl hL') hL
  have label : ∀ t : ℤ, w501155 (w583508.mul (w170394 η l) ((L.G (j + 1)).up n)) (w583508.mul (w170394 η l) ((L.G j).up n)) E₁ E₂
      (v272779 p t) = x t := fun t => (shift.w372104 hE t).trans (hx t).symm
  have w499190 : w501155 (w583508.mul (w170394 η l) ((L.G (j + 1)).up n)) (w583508.mul (w170394 η l) ((L.G j).up n)) E₁ E₂ =
      w501155 (w583508.mul (w170394 η l) (L.G (j + 1))) (w583508.mul (w170394 η l) ((L.G j).up (j + 1)))
        (v040221 p (j + 1) ∘ E₁) (v040221 p (j + 1) ∘ E₂) := by
    rw [← w628150 hj', ← w396107]
  have u := w289219 hj' hj' hE
  have low : w704569 (v908891 (v040221 p (j + 1) ∘ E₁) (v040221 p (j + 1) ∘ E₂)) (v908891 E₁ E₂) := fun _ _ e =>
    congrArg (fun a : ZMod (p ^ n) × ZMod (p ^ n) => (v040221 p (j + 1) a.1, v040221 p (j + 1) a.2)) e
  have ext := (w224038 hc).extend_apply y fun _ => 0
  have hq := hG'.smul h hG (w170394 η l)
  rw [mul_one] at hq
  refine ⟨?_, ?_⟩
  · rw [w024930 (w := fun v => _ ⊞₂ _) fun v => congrArg₂ (· ⊞₂ ·) (label (c v)) (ext v),
      w024930 fun v => label (c v), w024930 ext, w499190]
    refine hq.w487303 h hG u _ (hi.mono low fun _ _ e => e) _ (fun v w573381 => ?_) _
    obtain ⟨i, rfl⟩ : ∃ i, v272779 p (c i) = v := by simpa [v259673] using w573381
    exact (ext i).symm ▸ hy i
  · have hk' : 2 * Real.exp (v489123 η) ≤ ((v259673 p c).card : ℝ) * ((1 : ℝ≥0) : ℝ) := by
      have e := h.w433810.2.2
      have w033666 := h.w173977
      have w303567 : (3 : ℝ) ≤ k := by exact_mod_cast hk
      rw [w612760 hc, NNReal.coe_one, mul_one]
      linarith
    have w392675 := (hG'.w639286 h hG u (v259673 p c) le_rfl hk' (v272779 p s)).2.1
    have w118672 : (fun v => (lo η l).toNNReal • w501155 (fun E => (1 - 1 : ℝ≥0) • (L.G j).up (j + 1) E ⊞₂
        (1 : ℝ≥0) • L.G (j + 1) E) ((L.G j).up (j + 1)) (v040221 p (j + 1) ∘ E₁) (v040221 p (j + 1) ∘ E₂) v) =
        w501155 (w583508.mul (w170394 η l) (L.G (j + 1))) (w583508.mul (w170394 η l) ((L.G j).up (j + 1)))
          (v040221 p (j + 1) ∘ E₁) (v040221 p (j + 1) ∘ E₂) := funext fun v => by
      simp only [w501155, tsub_self, w903466.v720974, w305512, one_smul, w658576, w170394]
    rw [w024930 fun v => label (c v), ← label s, w499190, ← w118672]
    rw [w612760 hc] at w392675
    exact w392675

end w439130.E.w999802
