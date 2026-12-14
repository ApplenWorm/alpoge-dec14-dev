import P.M00260
import P.M15258

noncomputable section
namespace w439130.w906888.w682013
open w357961 w357961.w075803 w903466 v767560 w279169
open w357961.w080701 (v908891 w886509)
open w357961.w080701.w063112 (w918754 w240671 w656511)

theorem w404664 : w401200 := by
  intro exchange K _ W Γ E I₀ x δ ind fix w946033
  classical
  have loc := ind.1
  have w118672 : ∀ a b : w354531, w746031 I₀ a → w746031 I₀ b → w205776 a E = w205776 b E → a • x = b • x := fun a b w488808 w091031 e => by
    have := fix (b⁻¹ * a) (w091031.v308409.mul w488808) ((congrArg (w205776 b⁻¹) e).trans (w455801 b E))
    rwa [mul_smul, inv_smul_eq_iff] at this
  have w560302 : ∀ a b : w354531, w746031 I₀ a → w746031 I₀ b → Indep (w205776 a E) (v908891 (w205776 b E) (w886509 I₀)) →
      dist (b • x) (a • x) ≤ δ := fun a b w488808 w091031 h => by
    have h' : Indep (w205776 (b⁻¹ * a) E) (v908891 (w205776 b⁻¹ (w205776 b E)) (w205776 b⁻¹ (w886509 I₀))) := h.w205776 b⁻¹
    rw [w455801, w091031.v308409] at h'
    have := w946033 (b⁻¹ * a) (w091031.v308409.mul w488808) h'
    rwa [← _root_.dist_smul b, mul_smul, smul_inv_smul] at this
  refine ⟨fun h w202795 => ?_, fun g g' w835748 w775905 h₂₁ h => ?_⟩
  · obtain ⟨I, hE, hh⟩ := w080701.w063112.w334028 loc (loc.w205776 h)
    obtain ⟨g, I', w821279, w800454⟩ := w080701.w070184 (I \ I₀) I₀
    rw [Finset.disjoint_union_right] at w821279
    have sub : (I : Set v642603) ⊆ (I₀ ∪ I \ I₀ : Finset v642603) :=
      Finset.coe_subset.2 fun n hn => by
        rw [Finset.union_sdiff_self_eq_union]
        exact Finset.mem_union_right _ hn
    obtain ⟨w835748, free⟩ := exchange E I₀ _ I' g (Finset.disjoint_union_right.2 ⟨Finset.disjoint_sdiff, w821279.2.symm⟩) w821279.1
      (hE.mono sub) w800454 ind
    have copy : ∀ E' : w131897 → Γ, DependsOn E' (I : Set v642603) → Indep (w205776 g E) (v908891 E' (w886509 I₀)) := fun E' d =>
      free.mono (w656511 _) fun _ _ e => Prod.ext (w945478 (d.mono sub) _ _ e) (w945478
        ((w080701.w063112.w866709 I₀).mono (Finset.coe_subset.2 Finset.subset_union_left)) _ _ e)
    exact (dist_triangle_right _ _ _).trans
      ((add_le_add (w946033 g w835748 (copy E hE)) (w560302 g h w835748 w202795 (copy _ hh))).trans_eq (two_mul δ).symm)
  · have h' : Indep (v908891 (w205776 (g' * g) E) (w205776 g' E)) (v908891 (v908891 (w205776 g E) E) (w886509 I₀)) := h
    have w026626 : dist x (g' • x) ≤ δ := w946033 g' w775905 (h'.mono (w240671 _ _) fun _ _ e =>
      Prod.ext (congrArg (·.1.2) e :) (congrArg (·.2) e :))
    have w720062 : dist (g • x) ((g' * g) • x) ≤ δ := w560302 _ g (w775905.mul w835748) w835748 (h'.mono (w918754 _ _) fun _ _ e =>
      Prod.ext (congrArg (·.1.1) e :) (congrArg (·.2) e :))
    have two : Indep (w205776 g E) E := h₂₁.mono (w656511 _) (w918754 _ _)
    have four := (h'.v084743 (h₂₁.v084743 ind).1).1
    have w987737 : Indep (v908891 (v908891 (w205776 (g' * g) E) E) (v908891 (w205776 g E) (w205776 g' E))) (w886509 I₀) :=
      four.mono (fun _ _ e => Prod.ext (Prod.ext (congrArg (·.1.1) e) (congrArg (·.2.2) e))
        (Prod.ext (congrArg (·.2.1) e) (congrArg (·.1.2) e))) (w656511 _)
    obtain ⟨γ, hγ⟩ := w080701.conj' (four.1.v908891 four.2.1) (w987737.1.v908891 w987737.2.1)
      (w080701.w063112.w083852 four w987737 (w135736 (h'.mono (w656511 _) (w918754 _ _)) (two.w205776 g')
        two (w080701.w063112.w846984 loc g')) fun _ => rfl)
    have w798844 : w746031 I₀ γ := funext fun ω => congrArg (·.2) (congrFun hγ ω)
    have e₄ : γ • (g' * g) • x = (g' * g) • x := (mul_smul γ _ x).symm.trans
      (w118672 _ _ (w798844.mul (w775905.mul w835748)) (w775905.mul w835748) (funext fun ω => congrArg (·.1.1.1) (congrFun hγ ω)))
    have e₃ : γ • g' • x = x :=
      (mul_smul γ _ x).symm.trans (fix _ (w798844.mul w775905) (funext fun ω => congrArg (·.1.1.2) (congrFun hγ ω)))
    have e₂ : γ • g • x = g • x :=
      (mul_smul γ _ x).symm.trans (w118672 _ _ (w798844.mul w835748) w835748 (funext fun ω => congrArg (·.1.2.1) (congrFun hγ ω)))
    have e₁ : γ • x = g' • x := w118672 _ _ w798844 w775905 (funext fun ω => congrArg (·.1.2.2) (congrFun hγ ω))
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
