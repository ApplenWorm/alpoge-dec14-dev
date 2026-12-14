module
public import P.M05418

@[expose] public section

noncomputable section
namespace w387988.w430892
open MvPolynomial

theorem w525279 : w277221 := by
  intro hF hC hL k _ r ι ρ hρ T hT
  obtain ⟨o, e, h0⟩ := T.cover (0 : T.w300491 k)
  obtain ⟨ht, M, c, hhom, w062432, w248070⟩ := hF k r ι ρ T o e h0
  obtain ⟨n, law, w451795⟩ := hL k r ι ρ T
  let ω : w473788 ρ :=
    { M := M, g := r + 1, c := c, Λ := fun _ => ∅, homogeneous := hhom
      unit := fun L _ _ x _ _ b _ l hl => absurd hl (Finset.notMem_empty l)
      w049674 := fun L _ _ x _ _ a b hb => by
        have h1 : ∑ l, aeval x (c a b l) * x l = 0 := by simpa using congrArg (aeval x) (w062432 a b)
        simp [w398704, h1]
      glue := fun L _ _ x y hxy _ a b b' hb hb' => by
        rw [← w277221.w270494 (hhom a b) (w062432 a b) hb,
          ← w277221.w270494 (hhom a b') (w062432 a b') hb']
        exact w277221.v569708 T hρ hT w248070 hxy hb hb' a }
  have hΛ : ∀ b, ω.Λ b = ∅ := fun _ => rfl
  let E : ∀ (L : Type) [Field L] [Algebra k L], T.w300491 L ≃ ω.v294081 L := fun L _ _ =>
    w277221.w594519 T hρ hΛ hT
  have hE : ∀ (L : Type) [Field L] [Algebra k L] (P : T.w300491 L) x, (E L P).v753664 x ↔ T.v753664 P x := fun L _ _ P x =>
    w277221.w774276 T hρ hΛ hT P x
  have w745764 : ∀ (L : Type) [Field L] [Algebra k L] (P : ω.v294081 L) x, P.v753664 x → T.v753664 ((E L).symm P) x :=
    fun L _ _ P x h => (hE L _ x).mp (by rwa [Equiv.apply_symm_apply])
  have hat : ∀ (L : Type) [Field L] [Algebra k L] (P : T.w300491 L) (b : Fin (r + 1)) x, T.v753664 P x → ω.w402805 b x →
      T.w588642 P b x := fun L _ _ P b x h hb => by
    simpa [hb.2.1] using w816072.w273894 T h (hT b) (by simp [hb.2.1])
  let grp : ∀ (L : Type) [Field L] [Algebra k L], AddCommGroup (ω.v294081 L) := fun L _ _ => (E L).symm.addCommGroup
  have hsub : ∀ (L : Type) [Field L] [Algebra k L] (P Q : ω.v294081 L),
      (grp L).sub P Q = E L ((E L).symm P - (E L).symm Q) := fun _ _ _ _ _ => rfl
  let G : ω.w606158 :=
    { group := grp, n := n, law := law
      complete := fun L _ _ P Q x y hP hQ => (w451795 L _ _ x y (w745764 L P x hP) (w745764 L Q y hQ)).1
      sound := fun L _ _ P Q x y hP hQ j l h => by
        rw [hsub]
        exact (hE L _ _).mpr ((w451795 L _ _ x y (w745764 L P x hP) (w745764 L Q y hQ)).2 j l h)
      invariant := fun L _ _ P Q x y z o₁ o₂ w165681 hP hQ hz h₁ h₂ h₃ a D => by
        rw [hsub] at hz
        exact w277221.w325784 T h0 ht w248070 (hat L _ o₁ x (w745764 L P x hP) h₁) (hat L _ o₂ y (w745764 L Q y hQ) h₂)
          (hat L _ w165681 z ((hE L _ z).mp hz) h₃) a D }
  refine ⟨ω, G, fun L _ _ b x hx D hD l => ?_, fun L _ _ b x hx a D D' => ?_, hΛ, fun L _ _ => ?_⟩
  · obtain ⟨P, hP⟩ := T.w360555 (hT b) hx.2.1 hx.2.2
    exact w277221.w181630 T h0 w248070 hP D hD l
  · exact hC k r ι ρ T o e c h0 ht w248070 L b x (hT b) hx.2.1 hx.2.2 a D D'
  · refine ⟨{ E L with map_add' := fun P Q => ?_ }, fun P x => hE L P x⟩
    show E L (P + Q) = E L ((E L).symm (E L P) + (E L).symm (E L Q))
    simp

end w387988.w430892
