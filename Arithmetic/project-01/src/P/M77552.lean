import P.M93984
import P.M25377

set_option autoImplicit false
namespace w675311.B
theorem w706123 : w639336 → w737261 → w744221 → w067941 := by
  intro o w733344 pb N n d A E J _ _ _ _ _ _ _ G hG
  have : CharZero E := charZero_of_injective_algebraMap (IsFractionRing.injective A E)
  obtain ⟨u, u0, hu⟩ := o.w911034 N n d 0 0 A E J G hG
  by_cases c : w128340 n d 0 0 (w910061 (algebraMap A E) G) → (v609327 (gen (w910061 (algebraMap E (AlgebraicClosure E)) (w910061 (algebraMap A E) G)))).IsPrime
  · exact ⟨u, u0, fun L _ φ p _ g => ⟨hu L φ p g.1, pb N n d E J _ (hu L φ p g.1) (c (hu L φ p g.1))⟩⟩
  obtain ⟨f, w951349⟩ := Classical.not_imp.1 c
  obtain ⟨f1, f2, -⟩ := ((o.gen N E J _).2.2.2 _ (algebraMap E (AlgebraicClosure E))).2.2.2 n d 0 0 f
  obtain ⟨v, v0, w573381⟩ := w700015.w072617 (w700015.v117812 ((o.gen N _ J _).2.1 (fun _ => d) f1).2.1
    (fun q h => o.radical N _ _ J _ f2 q _ (RingHom.id _) h) w951349)
  refine ⟨v, v0, fun L _ φ p _ g => ?_⟩
  obtain ⟨g1, R, _, _, x, g2, -, w731638, -⟩ := g
  obtain ⟨⟨R', _, _, j, l⟩, k⟩ := (w733344 N d L R J _ x g1.1 g2).2.2.2 _ (algebraMap L (AlgebraicClosure L))
  exact (w700015.v713283 (k R' j w731638 l).1.1.2 (w573381 L φ p)).elim
end w675311.B
