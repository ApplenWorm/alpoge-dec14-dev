import P.M32477
import P.M78914
import P.M35356

set_option autoImplicit false
open MvPolynomial IsLocalRing
namespace w675311.D
theorem w429828 : w591775 → w992467 → v698914 := by
  intro o w592866 N n d a b K _ _ O I m s
  have w237090 : v609327 I = I := by
    have e : I = v609327 (Ideal.span {g | g ∈ I ∧ g.IsHomogeneous d}) := Ideal.ext m.cut
    exact ((congrArg v609327 e).trans (o.sat N K _).2.1).trans e.symm
  obtain ⟨P, p, e, -⟩ := m.integral K (RingHom.id K)
  rw [show map (RingHom.id K) = RingHom.id (v288669 N K) from RingHom.ext map_id, Ideal.map_id] at e
  obtain ⟨P', p', e', l⟩ := s.integral _ (residue O)
  obtain rfl : P' = v609327 ((I.comap (map O.subtype)).map (map (residue O))) := Ideal.ext e'
  have hc : ∀ h ∈ (I.comap (map O.subtype)).map (map (residue O)), ∀ k, ∃ g ∈ I.comap (map O.subtype), g.IsHomogeneous k ∧ map (residue O) g = homogeneousComponent k h := fun h q k => by
    obtain ⟨g, r, rfl⟩ := (Ideal.mem_map_iff_of_surjective _ (map_surjective _ residue_surjective)).1 q
    refine ⟨_, ?_, homogeneousComponent_isHomogeneous k g, (W.w447439.w440814 _ k g).symm⟩
    rw [Ideal.mem_comap, ← W.w447439.w440814]
    exact ((o.w727006 N n K I).1 d a b m).2.1 _ r _
  obtain ⟨e₀, h⟩ := v191352.w865349 fun h q k => (hc h q k).elim fun g r => r.2.2 ▸ Ideal.mem_map_of_mem _ r.1
  refine ⟨((Ideal.ext e : P = v609327 I).trans w237090).subst p, p'.comap _, fun i q => X_ne_zero i ((map_X _ i).symm.trans (l _ q ((isHomogeneous_X _ i).map _))), e₀, fun f k q r t => ?_⟩
  obtain ⟨c, f₀, u, v, w⟩ := (w592866 N k K O I).2 f r t
  refine ⟨c, f₀, u, fun z => ?_, v⟩
  obtain ⟨g, g1, g2, w731638⟩ := hc _ (h k q _ z (u.map _)) k
  exact w g g1 g2 (w731638.trans (homogeneousComponent_eq_self (u.map _)))
end w675311.D
