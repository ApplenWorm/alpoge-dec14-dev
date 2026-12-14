module
public import P.M47112
public import P.M24910

@[expose] public section

noncomputable section
namespace w387988.w430892
open MvPolynomial

namespace w564697
variable {k : Type} [Field k] {r : ℕ} {ι : Type} {ρ : ι → MvPolynomial (Fin (r + 1)) k} (T : w424533 ρ)
  {L : Type} [Field L] [Algebra k L] {ω : w473788 ρ}

theorem v950857 (hρ : v178736 ρ) (hΛ : ∀ b, ω.Λ b = ∅ ↔ T.w449565 b) (P : T.w300491 L) :
    ∃ (P' : ω.v294081 L) (x : Fin (r + 1) → L), P'.v753664 x ∧ T.v753664 P x := by
  obtain ⟨j, x, hx⟩ := T.cover P
  have h1 := T.w400288 hx
  obtain ⟨P', hP'⟩ := w473788.v294081.w345183 (ω := ω) hρ h1.2 ⟨j, (hΛ j).mpr (T.w400542 hx), by simp [h1.1]⟩
  exact ⟨P', x, hP', w277221.w125448 T hx⟩

def tov294081 (hρ : v178736 ρ) (hΛ : ∀ b, ω.Λ b = ∅ ↔ T.w449565 b) (P : T.w300491 L) : ω.v294081 L :=
  (v950857 T hρ hΛ P).choose

theorem w046570 (hρ : v178736 ρ) (hΛ : ∀ b, ω.Λ b = ∅ ↔ T.w449565 b) (P : T.w300491 L)
    (x : Fin (r + 1) → L) : (tov294081 T hρ hΛ P).v753664 x ↔ T.v753664 P x := by
  obtain ⟨x₀, h1, h2⟩ := (v950857 T hρ hΛ P).choose_spec
  refine ⟨fun h => ?_, fun h => ?_⟩
  · obtain ⟨u, hu, rfl⟩ := w473788.v294081.v753664.w317189 h1 h
    exact w277221.w807959 T h2 hu
  · obtain ⟨u, hu, rfl⟩ := w277221.w354084 T h2 h
    exact h1.smul hu

theorem w339135 (hρ : v178736 ρ) (hΛ : ∀ b, ω.Λ b = ∅ ↔ T.w449565 b) :
    Function.Bijective (tov294081 (L := L) T hρ hΛ) := by
  refine ⟨fun P Q hPQ => ?_, fun P' => ?_⟩
  · obtain ⟨x, h1, h2⟩ := (v950857 T hρ hΛ P).choose_spec
    have h3 : (tov294081 T hρ hΛ Q).v753664 x := hPQ ▸ h1
    exact w277221.w824842 T h2 ((w046570 T hρ hΛ Q x).mp h3)
  · have hrep := w473788.v294081.w627354 P'
    obtain ⟨j, hj, hj'⟩ := P'.2.2
    have w573381 := hrep.smul (inv_ne_zero hj')
    obtain ⟨P, hP⟩ := T.w360555 ((hΛ j).mp hj) (by simp [hj']) (w573381.v754373 hρ)
    exact ⟨P, w473788.v294081.v753664.ext ((w046570 T hρ hΛ P _).mpr (w277221.w125448 T hP)) w573381⟩

def w594519 (hρ : v178736 ρ) (hΛ : ∀ b, ω.Λ b = ∅ ↔ T.w449565 b) : T.w300491 L ≃ ω.v294081 L :=
  Equiv.ofBijective _ (w339135 T hρ hΛ)

end w564697

theorem w299808 : w564697 := by
  intro hF hC hL k _ r ι ρ hρ T o e h0 ω h hΛ w248070
  set c : Fin (r + 1) → Fin (r + 1) → Fin (r + 1) → MvPolynomial (Fin (r + 1)) k := fun a => ω.c (a.cast h.symm)
  have hc : ∀ (L : Type) [Field L] [Algebra k L] a b (x : Fin (r + 1) → L) (D : L → L),
      ω.v080867 a b x D = ∑ l, aeval x (c (a.cast h) b l) * D (x l) := fun _ _ _ _ _ _ _ => by
    simp [c, w473788.v080867]
  have w827815 := hΛ
  have ht := (hF k r ι ρ T o e h0).1
  obtain ⟨n, law, w451795⟩ := hL k r ι ρ T
  let E : ∀ (L : Type) [Field L] [Algebra k L], T.w300491 L ≃ ω.v294081 L := fun L _ _ =>
    w564697.w594519 T hρ w827815
  have hE : ∀ (L : Type) [Field L] [Algebra k L] (P : T.w300491 L) x, (E L P).v753664 x ↔ T.v753664 P x := fun L _ _ P x =>
    w564697.w046570 T hρ w827815 P x
  have w745764 : ∀ (L : Type) [Field L] [Algebra k L] (P : ω.v294081 L) x, P.v753664 x → T.v753664 ((E L).symm P) x :=
    fun L _ _ P x h => (hE L _ x).mp (by rwa [Equiv.apply_symm_apply])
  have hat : ∀ (L : Type) [Field L] [Algebra k L] (P : T.w300491 L) (b : Fin (r + 1)) x, T.v753664 P x → ω.w402805 b x →
      T.w588642 P b x := fun L _ _ P b x h hb => by
    simpa [hb.2.1] using w816072.w273894 T h ((w827815 b).mp hb.1) (by simp [hb.2.1])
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
        simp only [hc]
        exact w277221.w325784 T h0 ht w248070 (hat L _ o₁ x (w745764 L P x hP) h₁) (hat L _ o₂ y (w745764 L Q y hQ) h₂)
          (hat L _ w165681 z ((hE L _ z).mp hz) h₃) _ D }
  refine ⟨G, fun L _ _ b x hx D hD l => ?_, fun L _ _ b x hx a D D' => ?_, fun L _ _ => ?_⟩
  · obtain ⟨P, hP⟩ := T.w360555 ((w827815 b).mp hx.1) hx.2.1 hx.2.2
    refine w277221.w181630 T h0 w248070 hP D (fun a => ?_) l
    simpa [hc] using hD (a.cast h.symm)
  · simp only [hc]
    exact hC k r ι ρ T o e c h0 ht w248070 L b x ((w827815 b).mp hx.1) hx.2.1 hx.2.2 _ D D'
  · refine ⟨{ E L with map_add' := fun P Q => ?_ }, fun P x => hE L P x⟩
    show E L (P + Q) = E L ((E L).symm (E L P) + (E L).symm (E L Q))
    simp

end w387988.w430892
