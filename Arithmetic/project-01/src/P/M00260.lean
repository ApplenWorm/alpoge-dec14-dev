import P.M18618
import P.M12605
import P.M74183
import P.M10674
import P.M03765

open scoped NNReal BigOperators
noncomputable section
namespace w439130.w906888.w682013
open w357961 w357961.w075803 w903466 v767560
open w357961.w080701 (v908891 w294322)

namespace w279169
variable {Γ : Type}
theorem w135736 {E₁ E₂ E₃ E₄ : w131897 → Γ} (h : Indep (v908891 E₄ E₃) (v908891 E₂ E₁)) (w175263 : Indep E₄ E₃) (h₂₁ : Indep E₂ E₁)
    (l : w294322 E₃ E₁) : w294322 (v908891 (v908891 E₄ E₃) (v908891 E₂ E₁)) (v908891 (v908891 E₄ E₁) (v908891 E₂ E₃)) := by
  have all : ∀ a b c d : Γ, v780494 (fun ω => (E₄ ω = a ∧ E₃ ω = b) ∧ E₂ ω = c ∧ E₁ ω = d) =
      v780494 (fun ω => E₄ ω = a) * v780494 (fun ω => E₁ ω = b) * (v780494 (fun ω => E₂ ω = c) * v780494 fun ω => E₁ ω = d) := fun a b c d => by
    have e := h.2.2 (a, b) (c, d)
    simp only [Prod.mk.injEq] at e
    rw [e, w175263.2.2, h₂₁.2.2, l b]
  rintro ⟨⟨a, b⟩, c, d⟩
  simp only [Prod.mk.injEq]
  refine (all a b c d).trans (Eq.trans ?_ ((all a d c b).symm.trans (w080701.w063112.w262259 fun ω => by tauto)))
  ring

theorem w455801 (g : w354531) (E : w131897 → Γ) : w205776 g⁻¹ (w205776 g E) = E :=
  funext fun ω => congrArg E (g.1.symm_apply_apply ω)
end w279169
open w279169

theorem w703243 : w069964 := by
  intro K _ W Γ E x δ loc fix w946033
  have w118672 : ∀ a b : w354531, w205776 a E = w205776 b E → a • x = b • x := fun a b e => by
    have := fix (b⁻¹ * a) ((congrArg (w205776 b⁻¹) e).trans (w455801 b E))
    rwa [mul_smul, inv_smul_eq_iff] at this
  have w560302 : ∀ a b : w354531, Indep (w205776 a E) (w205776 b E) → dist (b • x) (a • x) ≤ δ := fun a b h => by
    have h' := h.w205776 b⁻¹
    rw [w455801] at h'
    have := w946033 (b⁻¹ * a) h'
    rwa [← _root_.dist_smul b, mul_smul, smul_inv_smul] at this
  refine ⟨fun h => ?_, fun g g' h₂₁ h => ?_⟩
  · obtain ⟨I, hE, hh⟩ := w080701.w063112.w334028 loc (loc.w205776 h)
    obtain ⟨g, I', w821279, w800454⟩ := w080701.w070184 I ∅
    rw [Finset.union_empty] at w821279
    have hg := w800454.v006956 (Finset.disjoint_empty_left _) (Z := E) (by rwa [Finset.empty_union])
    rw [Finset.empty_union] at hg
    have d₁ := w946033 g (w080701.w188743 hg hE w821279)
    have d₂ := w560302 g h (w080701.w188743 hg hh w821279)
    linarith [dist_triangle_right x (h • x) (g • x)]
  · have h' : Indep (v908891 (w205776 (g' * g) E) (w205776 g' E)) (v908891 (w205776 g E) E) := h
    have w026626 : dist x (g' • x) ≤ δ :=
      w946033 g' (h'.mono (w080701.w063112.w240671 _ _) (w080701.w063112.w240671 _ _))
    have w720062 : dist (g • x) ((g' * g) • x) ≤ δ :=
      w560302 _ g (h'.mono (w080701.w063112.w918754 _ _) (w080701.w063112.w918754 _ _))
    obtain ⟨γ, hγ⟩ := w080701.conj' (h'.1.v908891 h'.2.1) (((loc.w205776 (g' * g)).v908891 loc).v908891 ((loc.w205776 g).v908891 (loc.w205776 g')))
      (w135736 h' (h₂₁.w205776 g') h₂₁ (w080701.w063112.w846984 loc g'))
    have e₄ : γ • (g' * g) • x = (g' * g) • x :=
      (mul_smul γ _ x).symm.trans (w118672 _ _ (funext fun ω => congrArg (·.1.1) (congrFun hγ ω)))
    have e₃ : γ • g' • x = x :=
      (mul_smul γ _ x).symm.trans (fix _ (funext fun ω => congrArg (·.1.2) (congrFun hγ ω)))
    have e₂ : γ • g • x = g • x := (mul_smul γ _ x).symm.trans (w118672 _ _ (funext fun ω => congrArg (·.2.1) (congrFun hγ ω)))
    have e₁ : γ • x = g' • x := w118672 _ _ (funext fun ω => congrArg (·.2.2) (congrFun hγ ω))
    have box : ∀ (a : w354531) (y z : W.M.F), a • (y ⊞₂ z) = a • y ⊞₂ a • z := W.w648701
    have diag : dist (g' • x ⊞₂ g • x) (x ⊞₂ (g' * g) • x) = dist (x ⊞₂ g • x) (g' • x ⊞₂ (g' * g) • x) := by
      rw [← _root_.dist_smul γ (x ⊞₂ g • x), box, box, e₁, e₂, e₃, e₄]
    have left : ∀ z : W.M.F, dist (x ⊞₂ z) (g' • x ⊞₂ z) ≤ δ := fun z =>
      (w933315 _ _ _ _).trans (by rwa [dist_self, add_zero])
    have right : ∀ y : W.M.F, dist (y ⊞₂ g • x) (y ⊞₂ (g' * g) • x) ^ 2 ≤ δ ^ 2 := fun y =>
      pow_le_pow_left₀ dist_nonneg ((w933315 _ _ _ _).trans (by rwa [dist_self, zero_add])) 2
    have δ0 : 0 ≤ δ := dist_nonneg.trans w026626
    have q := w098123 (x ⊞₂ g • x) (g' • x ⊞₂ g • x) (x ⊞₂ (g' * g) • x) (g' • x ⊞₂ (g' * g) • x)
    have prod := mul_le_mul (left (g • x)) (left ((g' * g) • x)) dist_nonneg δ0
    rw [box, ← mul_smul]
    refine (pow_le_pow_iff_left₀ dist_nonneg (by positivity) two_ne_zero).1 ?_
    rw [mul_pow, Real.sq_sqrt zero_le_two]
    rw [diag] at q
    linarith [right x, right (g' • x)]

end w439130.w906888.w682013
