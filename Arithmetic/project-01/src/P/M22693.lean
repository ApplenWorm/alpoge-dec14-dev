import P.M83250
import P.M12583
import P.M43720
set_option autoImplicit false

open CategoryTheory NumberField Module Additive in
theorem w249175.P.v201439 (wd : w630365.w731238) (w130284 : ∃ B, w630365.v028199 B) : w249175.w318483 := by
  intro K _ g H
  obtain ⟨B, c⟩ := w130284
  obtain ⟨l, -, hl⟩ := c (g + _) (_ + _ + ⌈Real.exp H⌉₊) K (le_min (Nat.le_add_left _ g) ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _)))
    ((Nat.le_add_left _ _).trans (Nat.le_add_right _ _))
  refine ⟨l.map fun A : w630365.w864268 K => w439130.w611278.w864268.mk A.toGrp.X A.toGrp.grp A.proper A.integral, fun A d ⟨_, ⟨S, s1, s2⟩, _⟩ => ?_⟩
  obtain ⟨A', m, ⟨e⟩⟩ := hl ⟨@Grp.mk _ _ _ A.toOver A.grp, A.proper, A.integral⟩ ⟨d.le.trans (Nat.le_add_right _ _), fun w u => (((wd.1 K).2 _).2.1 w).2 (by
    intro p _ e s n P h1 h2 h3 h4
    exact congrArg (fun Q : A.w677912 => (toMul Q).left) (s1 w (fun a => u (v064807.v236714 s2 (Nat.le_add_left _ _) a)) 
      (AlgEquiv.ofRingEquiv (f := s.toRingEquiv) fun q => by rw [eq_ratCast (algebraMap ℚ _) q, map_ratCast]) (fun x => s.commutes x)
      ⟨p, inferInstance, e, h1, h2⟩ n (ofMul P) h3 h4))⟩
  exact ⟨_, List.mem_map_of_mem m, v064807.v939934 e⟩
