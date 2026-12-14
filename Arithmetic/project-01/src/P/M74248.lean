import P.M45289
import P.M44991
set_option autoImplicit false

namespace w675311.E
open MvPolynomial

theorem w878629 : v119115 → w990209 → w450467 := by
  classical
  intro _ e N d K _ _ B w971503
  obtain ⟨T, t1, t2⟩ := e.w063317 K B w971503
  obtain ⟨S, s1, s2⟩ := w387398.v655071 N d T (t2 0 (Height.logHeight₁_zero.le.trans (zero_le_one.trans w971503)))
  refine ⟨(S.image v609327).filter fun J => ∃ G : Set (v288669 N K), (∀ f, f ∈ J ↔ v795985 (Ideal.span G) f) ∧
    ∀ f ∈ G, f.IsHomogeneous d ∧ ∀ α, Height.logHeight₁ (f.coeff α) ≤ B, ?_, fun J => Finset.mem_filter.trans (and_iff_right_of_imp fun ⟨G, g1, g2⟩ =>
      Finset.mem_image.2 ⟨_, s2 G fun f m => ⟨(g2 f m).1, fun α => t2 _ ((g2 f m).2 α)⟩, Ideal.ext fun f => (g1 f).symm⟩)⟩
  refine (Nat.cast_le.2 ((Finset.card_filter_le _ _).trans (Finset.card_image_le.trans s1))).trans ?_
  rw [Nat.cast_pow]
  refine (pow_le_pow_left₀ (Nat.cast_nonneg _) t1 _).trans (le_of_eq ?_)
  rw [← Real.exp_nat_mul]
  congr 1
  push_cast
  ring

end w675311.E
