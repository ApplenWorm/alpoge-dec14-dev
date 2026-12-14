import P.M62789

noncomputable section

namespace w439130.w893729.Loc

open Module w902588 Val
open scoped NNReal Classical

theorem w035954 : w123414 := by
  intro T hb h1 h2 L Ω F _ _ _ _ _ _ t₀ hB X b S M hM P c hP hE hm
  choose C hc using fun e : P => T.w139770 L Ω F t₀ hB X b S M hM e.1 (hE _ e.2).1 (c e.1) (hm _ e.2)
  obtain ⟨I⟩ := T.w809234 L Ω F S P C hE
  obtain ⟨sp, p, hs⟩ := T.w805439 L Ω F S P C hE I M
  have a1 := T.w352270 L Ω F t₀ hB X b S M hM P c C I sp p hE hc hs
  have hM' : w690427 b.1 (M.v955376 I sp p) := ⟨a1.1, T.w369709 L Ω F t₀ hB X b S M hM P c C I sp p hE hc hs,
    T.w799417 L Ω F t₀ hB X b S M hM P c C I sp p hE hc hs, a1.2⟩
  obtain ⟨g1, g2⟩ := h1 L Ω F t₀ hB X b S M hM P c C I sp p hE hc hs hM'
  have w283160 := fun n => (hb L Ω F t₀ hB X b S M hM n).1
  have inj : ∀ β β', S.w570199 C β = S.w570199 C β' → β = β' := by
    rintro ⟨i, Q⟩ ⟨j, Q'⟩ h
    obtain ⟨h3, h4⟩ := Sigma.mk.inj h
    obtain rfl := Sum.inl.inj h3
    obtain rfl := eq_of_heq h4
    rfl
  refine ⟨I.v801653, M.v955376 I sp p, P.image (S.w570199 C), ⟨T.loc.fill L Ω F t₀ hB X b _ _ hM', ?_, fun β => ?_, ?_⟩,
    fun φ => ?_⟩
  · exact Finset.forall_mem_image.mpr fun β h => (hs.nodes.1 β).mpr (hP.sub h)
  · rcases hs.cases β with ⟨β, rfl⟩ | ⟨e, l, rfl⟩
    · rw [g1]
      exact hP.gen β
    · obtain ⟨s, s1, s2, w624511⟩ := hP.gen e.1
      exact ⟨s, s1, s2, h2 L Ω F t₀ hB X b S M hM P c C I sp p hE hc hs e l 3 s ((w283160 3 s).mp ⟨s1, s2⟩ _) w624511⟩
  · refine Finset.forall_mem_image.mpr fun β h => ?_
    obtain ⟨s, s1, s2, w624511⟩ := hP.free β h
    refine ⟨s, s1, s2, Finset.forall_mem_image.mpr fun β' h' => ?_⟩
    rw [g1]
    refine (w624511 β' h').trans ?_
    by_cases h3 : β' = β
    · exact (if_pos h3).trans (if_pos (congrArg (S.w570199 C) h3)).symm
    · exact (if_neg h3).trans (if_neg (mt (inj _ _) h3)).symm
  · rw [w040462]
    refine and_congr_right fun h => Finset.forall_mem_image.trans (forall₂_congr fun β hβ => ?_)
    rw [g1]
    exact g2 ⟨β, hβ⟩ _ ((w283160 2 φ).mp h β)

end w439130.w893729.Loc
