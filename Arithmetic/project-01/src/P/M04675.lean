import P.M02876
import P.M22449
import P.M28761
set_option autoImplicit false

noncomputable section
namespace w675311.W
open MvPolynomial w341306 w341306.w618655 w675311.E Set

theorem w299859 : v119115 → w087046 → w236525 → v612951 := by
  intro _ _ w110838 N n k _ _ I w w942729 hI li
  obtain ⟨P, pr, hP, l1⟩ := w942729.integral k (RingHom.id k)
  rw [show (map (RingHom.id k) : v288669 N k →+* v288669 N k) = RingHom.id _ from RingHom.ext map_id, Ideal.map_id] at hP
  have le : n + 1 ≤ N := by simpa using li.fintype_card_le_finrank
  obtain ⟨J, w630743, w367541, w030712, w437510⟩ := w569026.v005054 I w hI fun P h f z m =>
    (w966260.comp h one_pos m f).symm.trans (by rw [z, map_zero])
  obtain ⟨l, hl, nz⟩ := w110838 N (n + 1) k J w367541 fun l hl => w437510 l (w569026.v439092 (P := P) (o := ⟨0, n.succ_pos.trans_le le⟩)
    (fun f m => (hP f).2 fun _ => ⟨0, I.mul_mem_left _ m⟩) (fun f m => (hP f).1 m)
    (fun m => X_ne_zero _ (l1 _ m (isHomogeneous_X _ _)))
    (fun L _ φ x a b => (w942729.smooth L φ x a b).imp fun _ h _ q => h.2.ge q) l (hl 0))
  obtain ⟨g, κ, inj, H⟩ := w569026.v761929 li l hl fun x m z => nz k (RingHom.id k) x ⟨z, w030712 x m⟩
  refine ⟨g, κ, inj, fun K _ φ x q => ?_, fun v m z => by_contra fun v0 => ?_⟩
  · by_contra! z
    obtain ⟨i, hi⟩ := nz K φ _ ⟨mt (H K φ x).1 q.1, fun f m => by
      refine Eq.trans ?_ (q.2 _ (Ideal.subset_span ⟨f, w630743 m, rfl⟩))
      refine Eq.trans ?_ (eval₂Hom_bind₁ φ x _ f).symm
      exact congrArg (eval₂ φ · f) (funext fun i => by simp [Matrix.mulVec, dotProduct])⟩
    exact hi ((H K φ x).2 z i)
  · obtain ⟨i, hi⟩ := nz k (RingHom.id k) _ ⟨mt (H k (RingHom.id k) v).1 v0, w030712 _ m⟩
    exact hi ((H k _ v).2 z i)

end w675311.W
