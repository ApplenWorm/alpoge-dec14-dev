import P.M58392

noncomputable section

namespace w439130.w285463

open w705092

namespace w150525

theorem w112049 {R S : Type} [CommRing R] [CommRing S] [Algebra R S] [Subsingleton S] :
    Module.Finite R S ∧ Algebra.FormallyUnramified R S :=
  ⟨⟨⟨∅, Subsingleton.elim _ _⟩⟩, ⟨Module.subsingleton S _⟩⟩

abbrev v908891 {F : Type} [Field F] (C : w285463 F) (x : C.v294081) : Pair F :=
  ⟨C, x, ∅, by simp, by simp⟩

theorem w765298 {F : Type} [Field F] (C : w285463 F) (x : C.v294081) (O : ValuationSubring F) :
    (v908891 C x).w127933 O ↔ C.w551256 {x.v903378} O := by
  simp [Pair.w127933]

end w150525

open w150525 in
theorem w150525 : w798559 := by
  intro b w578634 w449260 w052117 F _ _ C x w O hO
  have first : C.v718286 O ↔ C.w551256 {x.v903378} O := by
    constructor
    · intro h
      obtain ⟨V, κ, L, _, _, _, ρ, φ, hk⟩ := (b.w308280 F C w O hO).1 h
      obtain ⟨j, hj⟩ := (b.w532696 F C).1 x
      have hg := (b.words' F C).2.2.1
      obtain ⟨μ, Φ, -, -, hn⟩ :=
        w578634 F C.field C.w236986 w O j hO hg hj.1 V φ ⟨κ, L, _, _, _, ρ, hk⟩
      obtain ⟨f, -, -, -, hf⟩ := hn (2 * C.w236986 + 1) (by omega)
      have hw : w989255 C.w236986 w.1 O j (v101491 ((v908891 C x).Δ : Set C.X)) := by
        have : Subsingleton (v911682 O f.1 ⧸ (⊤ : Ideal (v911682 O f.1))) :=
          Ideal.Quotient.subsingleton_iff.2 rfl
        refine ⟨V, f, hf (by omega), ⊤, fun _ => ?_, w112049.1, w112049.2⟩
        simp [v101491]
      exact (w765298 C x O).1 (w449260 F (v908891 C x) w O j hO hj hw)
    · rintro ⟨𝒳, Z, t, i, z, hs, hp, hpb, -, -, -⟩
      exact ⟨𝒳, t, i, hs, hp, hpb⟩
  refine ⟨first, fun j hg hj => ?_⟩
  have hI : (v908891 C x).v450328 j ⊤ := by
    intro f a _
    simp
  rw [first, ← w765298, (w052117 F (v908891 C x) w O hO).1 j ⊤ hg hj hI]
  constructor
  · rintro ⟨ι, μ, O', B, h1, h2, h3, h4, h5, -, -⟩
    exact ⟨ι, μ, O', B, h1, h2, h3, h4, h5⟩
  · rintro ⟨ι, μ, O', B, h1, h2, h3, h4, h5⟩
    have : Subsingleton (B ⧸ (⊤ : Ideal (w801563 j)).comap B.val) :=
      Ideal.Quotient.subsingleton_iff.2 (Ideal.comap_top)
    exact ⟨ι, μ, O', B, h1, h2, h3, h4, h5, w112049.1, w112049.2⟩

end w439130.w285463
