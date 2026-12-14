import P.M74246
import P.M66878
import P.M15170

open scoped NNReal BigOperators
noncomputable section
namespace w439130.E.w816080
open w357961 w357961.w075803 w903466 w439130.E.v208099 w439130.E.v307400
open w439130.G (w036615 w536022)

theorem w601866 {Γ : Type} (g h : w354531) (X : w131897 → Γ) : w205776 (g * h * g⁻¹) (w205776 g X) = w205776 g (w205776 h X) := by
  funext ω
  show X (g.1.symm ((g * h * g⁻¹).1.symm ω)) = X (h.1.symm (g.1.symm ω))
  congr 1
  rw [Equiv.symm_apply_eq, Equiv.symm_apply_eq]
  simp [Equiv.Perm.mul_apply, Equiv.Perm.inv_def]

theorem w891098 : w672806 := by
  intro w763812 A d n ι _ _ S dep F z g y e p p' m hloc hoff w800729
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, w350770, w650012, w061019, -⟩ := w763812.var
  obtain ⟨B, hB, hP⟩ := w800729
  refine ⟨B, hB, fun P w755951 w982678 E hE => ?_⟩
  have w090448 := w350770 _ (w060389 g F) (G.v099498 dep z F) _ p p' (w650012 _ F E p hE hloc g) hoff
  let Φ := w764687 (dep := dep) (N := (P : ℕ) ^ n) (fun _ => 1) (fun l => ((-z l : ℤ) : ZMod ((P : ℕ) ^ n)))
  have hΦ : Function.Surjective Φ := w183534 _ _ fun _ => isUnit_one
  have hcast : ∀ ω, Φ (fun α => ((G.v099498 dep z F α ω : ℤ) : ZMod ((P : ℕ) ^ n))) =
      fun α => ((F α ω : ℤ) : ZMod ((P : ℕ) ^ n)) := by
    intro ω
    funext α
    rcases α with ⟨β, _ | _⟩
    · show (((F (β, false) + z (G.w036615.v153197 β) • F (β, true)) ω : ℤ) : ZMod ((P : ℕ) ^ n)) +
          ((-z (G.w036615.v153197 β) : ℤ) : ZMod ((P : ℕ) ^ n)) * ((F (β, true) ω : ℤ) : ZMod ((P : ℕ) ^ n)) =
        ((F (β, false) ω : ℤ) : ZMod ((P : ℕ) ^ n))
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      push_cast
      ring
    · show (1 : ZMod ((P : ℕ) ^ n)) * ((F (β, true) ω : ℤ) : ZMod ((P : ℕ) ^ n)) = ((F (β, true) ω : ℤ) : ZMod ((P : ℕ) ^ n))
      exact one_mul _
  obtain ⟨w, hw, hd⟩ := hP P w755951 w982678 _ (w061019 _ (G.v099498 dep z F) (fun α => w205776 g (E α)) (p + p') F Φ w090448 hΦ hcast)
  refine ⟨g⁻¹ • w, fun h hh => ?_, ?_⟩
  · have hk : (g * h * g⁻¹) • w = w := by
      refine hw _ fun β => ?_
      funext ω
      show Φ (fun α => w205776 g (E α) ((g * h * g⁻¹).1.symm ω)) β = Φ (fun α => w205776 g (E α) ω) β
      refine congrArg (fun v => Φ v β) (funext fun α => ?_)
      exact congrFun ((w601866 g h (E α)).trans (congrArg (w205776 g) (hh α))) ω
    rw [← mul_smul, show h * g⁻¹ = g⁻¹ * (g * h * g⁻¹) by group, mul_smul, hk]
  · rw [show A.w420401 P (g⁻¹ • y) = g⁻¹ • A.w420401 P y from v746865.w925127 P g⁻¹ y, _root_.dist_smul]
    exact hd

end w439130.E.w816080
