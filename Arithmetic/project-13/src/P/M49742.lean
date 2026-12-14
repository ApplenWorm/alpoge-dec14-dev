import P.M19417
import P.M50171
import P.M88361
import P.M74619

section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w357961.w080701.w181844
variable [w439130.w181769.v080436]
open w903466
variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : w630197 p} [W.IsDense] {s : Sc} {n C₀ : ℕ}
  (h : w439130.w181769.v037641 s n C₀ p)
include h
theorem _root_.w439130.w181769.w573522 {x x' : (w131897 → ZMod (p ^ n)) → W.M.F} {X Y : w131897 → ℤ} {Q : ℤ}
    {E' L₀ : w131897 → ZMod (p ^ n)} (hx : w762319 x)
    (hx' : w762319 x') (le : Le x (w851296 W)) (w931784 : w369767 L₀)
    (w080451 : v780494 (fun ω => L₀ ω ≠ w398963 _ (fun ω => X ω + Q * Y ω) ω) ≤ 2 * s.J⁻¹ ^ 5) (w143549 : w369767 E')
    (hi : Indep E' fun ω => X ω + Q * Y ω) (w671070 : v780494 (fun ω => E' ω ≠ w398963 _ Y ω) ≤ s.J⁻¹ ^ 5) :
    ∃ E₁ E₂, w369767 (v908891 E₁ E₂) ∧ v780494 (fun ω => E₁ ω ≠ w398963 _ X ω ∨ E₂ ω ≠ w398963 _ Y ω) ≤ 3 * s.J⁻¹ ^ 5 ∧
      ∀ E, w648824 s E (fun ω => X ω + Q * Y ω) →
        dist (w831599 (fun ω => X ω + Q * Y ω) (x (v642264 E₁ E₂ Q) ⊞₂ x' E₂)) (x E) ≤ 8 * w927159 s := by
  obtain ⟨w407511, w886459⟩ := h.v467792 4
  obtain ⟨w130887, w624511⟩ := h.v467792 3
  set V := fun ω => X ω + Q * Y ω with hV
  have w249025 : w704569 (w398963 (p ^ n) V) V := fun ω ω' e => congrArg Int.cast e
  obtain ⟨L, w977210, iL, w663594⟩ := w477446 hi.symm w249025 w931784
  replace w663594 := w663594.trans w080451
  obtain ⟨u₁, i₁⟩ := w337273 (f := fun ω => (Q : ZMod (p ^ n)) * E' ω) w977210
      (w838602 iL (w918754 _ _))
    (by w539688)
  refine ⟨_, E', w291054 u₁ w143549 i₁, ?_, fun E hE => ?_⟩
  · refine (w268309 w663594 w671070 fun ω h₁ h₂ => ?_).trans (by linarith)
    simp only [not_or, not_not, w398963, hV] at h₁ h₂ ⊢
    simp [h₁, h₂]
  rw [show v642264 (fun ω => L ω - (Q : ZMod (p ^ n)) * E' ω) E' Q =
      L from funext fun ω => by simp [v642264], w661912,
    w106827 iL.symm (w240671 _ _) (hx'.w252960 _ w143549) (hx'.eqv.v062926 w143549)
        ((hx.eqv.v062926 w977210).mono (w918754 _ _))]
  have d₁ := w919661 h.w179413 h.w746282 hx.eqv (w877657 le) w977210 hi.2.1 w249025 w663594 (by linarith)
  have d₂ := w305471 h.w179413 h.w746282 hx.eqv (w877657 le) w977210 hE.1
    ((w268309 w663594 hE.2 fun ω h₁ h₂ => not_not.2 ((not_not.1 h₁).trans (not_not.1 h₂).symm)).trans
        (by linarith))
  simp only [NNReal.coe_one] at d₁ d₂
  linarith [dist_triangle_left (w831599 V (x L)) (x E) (x L)]
end w357961.w080701.w181844
