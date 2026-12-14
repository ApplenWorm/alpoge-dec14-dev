import Mathlib
import R.M43690
import R.M97060
import R.M26590
import R.M29553
import R.M29073
import R.M99909
import R.M80962
import R.M88869
import R.M79230
import R.M80012
import R.M62566
import R.M85184

universe u

open CategoryTheory AlgebraicGeometry TopologicalSpace

noncomputable section

namespace w947660

private theorem w774669 {A B C : Scheme.{u}} (ι : A ⟶ B) (F G : B ⟶ C)
    (I J : C.IdealSheafData) (h : (I.comap F).comap ι = (J.comap G).comap ι) :
    I.comap (ι ≫ F) = J.comap (ι ≫ G) := by
  have hF : I.comap (ι ≫ F) = (I.comap F).comap ι := by
    simp [Scheme.IdealSheafData.comap_comp]
  have hG : J.comap (ι ≫ G) = (J.comap G).comap ι := by
    simp [Scheme.IdealSheafData.comap_comp]
  rw [hF, hG]
  exact h

private theorem w895185 {Y Z : Scheme.{u}} (J : Y.IdealSheafData)
    (U : Y.Opens) (g : Z ⟶ U.toScheme) : J.comap (g ≫ U.ι) = (w360251 J U).comap g := by
  show J.comap (g ≫ U.ι) = (J.comap U.ι).comap g
  simp [Scheme.IdealSheafData.comap_comp]

private theorem w516641 {A B : Scheme.{u}} (f : A ⟶ B) (I : B.IdealSheafData) :
    ∃ θ : (I.comap f).subscheme ⟶ I.subscheme,
      θ ≫ I.subschemeι = (I.comap f).subschemeι ≫ f := by
  have h2 : Scheme.Hom.ker I.subschemeι ≤
      Scheme.Hom.ker ((I.comap f).subschemeι ≫ f) := by
    rw [Scheme.Hom.ker_comp, Scheme.IdealSheafData.ker_subschemeι,
      Scheme.IdealSheafData.ker_subschemeι]
    exact Scheme.IdealSheafData.le_map_comap I f
  exact ⟨AlgebraicGeometry.IsClosedImmersion.lift I.subschemeι _ h2,
    AlgebraicGeometry.IsClosedImmersion.lift_fac I.subschemeι _ h2⟩

private theorem w743665 {T W Z S : Scheme.{u}} (w990296 : T ⟶ W) (w618857 : W ⟶ Z)
    (θ : T ⟶ S) (σ : S ⟶ Z) (hθ : θ ≫ σ = w990296 ≫ w618857) (w854001 : Z.Opens)
    (hsub : Set.range ⇑w618857.base ⊆ (w854001 : Set ↥Z)) :
    Set.range ⇑θ.base ⊆ Set.range ⇑((σ ⁻¹ᵁ w854001).ι).base := by
  rw [Scheme.Opens.range_ι]
  rintro z ⟨y, rfl⟩
  show σ.base (θ.base y) ∈ w854001
  have hb : (θ ≫ σ).base y = (w990296 ≫ w618857).base y := by rw [hθ]
  have hb2 : σ.base (θ.base y) = w618857.base (w990296.base y) := hb
  rw [hb2]
  exact hsub ⟨w990296.base y, rfl⟩

private theorem w452556 {T W Z S S' Q : Scheme.{u}}
    (w990296 : T ⟶ W) (w618857 : W ⟶ Z) (σ : S ⟶ Z) (j : S' ⟶ S) (θ : T ⟶ S) (δ : T ⟶ S')
    (F G : Z ⟶ Q) (hθ : θ ≫ σ = w990296 ≫ w618857) (hδ : δ ≫ j = θ)
    (heq : j ≫ σ ≫ F = j ≫ σ ≫ G) :
    w990296 ≫ w618857 ≫ F = w990296 ≫ w618857 ≫ G := by
  have h1 : w990296 ≫ w618857 ≫ F = δ ≫ j ≫ σ ≫ F := by
    rw [← Category.assoc w990296 w618857 F, ← hθ, ← hδ]
    simp only [Category.assoc]
  have h2 : w990296 ≫ w618857 ≫ G = δ ≫ j ≫ σ ≫ G := by
    rw [← Category.assoc w990296 w618857 G, ← hθ, ← hδ]
    simp only [Category.assoc]
  rw [h1, h2, heq]

theorem w170253 (k : Type u) [Field k] [CharZero k] {P : Scheme.{u}}
    (p : P ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p] [LocallyOfFiniteType p]
    (A : P.IdealSheafData) {μ : ℕ} (hμ : 1 ≤ μ) (hinv : w829169 k p A μ)
    (N : List P.IdealSheafData) (H₁ H₂ : P.IdealSheafData)
    (w710292 : w059955 p (H₁ :: N)) (w512207 : w059955 p (H₂ :: N))
    (hadm₁ : w636910 k p A μ H₁)
    (hadm₂ : w636910 k p A μ H₂)
    (pt : P) (w167635 : pt ∈ w185976 A μ) :
    Nonempty (w070234 k p A μ N H₁ H₂ pt) := by
  obtain ⟨V, w440107, w866800, n, c₁, c₂, γ, j₀, hH₁, hH₂, w149838, w805925, w374007, w771784, w734129, w706442,
      _, w248270⟩ :=
    w245321 A hμ N H₁ H₂ w710292 w512207 hadm₁ hadm₂ pt w167635
  have w502111 : LocallyOfFiniteType (w356004 c₁ c₂ ≫ p) := inferInstance
  have w236234 : IsLocallyNoetherian (w528753 c₁ c₂) :=
    LocallyOfFiniteType.isLocallyNoetherian (f := w356004 c₁ c₂ ≫ p)
  have w141982 : IsLocallyNoetherian
      ((w054139 k p A μ).comap (w356004 c₁ c₂)).subscheme := by
    have : LocallyOfFiniteType
        (((w054139 k p A μ).comap (w356004 c₁ c₂)).subschemeι ≫
          (w356004 c₁ c₂ ≫ p)) := inferInstance
    exact LocallyOfFiniteType.isLocallyNoetherian
      (f := ((w054139 k p A μ).comap (w356004 c₁ c₂)).subschemeι ≫
        (w356004 c₁ c₂ ≫ p))
  obtain ⟨w763468, w854001, w702408, w180757, _, w102743, w322605, w437197⟩ :=
    w059737 k p A hμ hinv w440107 c₁ c₂ j₀
      (fun i hi => (w734129 i hi).symm) pt w866800
      ((w945913 k p A μ w440107 c₁ j₀).mp w149838)
      ((w945913 k p A μ w440107 c₂ j₀).mp w805925)
      w374007 w771784 (w240407 k p A hμ w167635)
  obtain ⟨w647341, w416294⟩ : ∃ w647341 : (w528753 c₁ c₂).affineOpens,
      w260349 c₁ c₂ pt w866800 w763468 ∈ w647341.1 := by
    have hx : w260349 c₁ c₂ pt w866800 w763468 ∈
        (⨆ U : (w528753 c₁ c₂).affineOpens, (U : (w528753 c₁ c₂).Opens)) := by
      rw [AlgebraicGeometry.iSup_affineOpens_eq_top (w528753 c₁ c₂)]
      trivial
    obtain ⟨U, hU⟩ := TopologicalSpace.Opens.mem_iSup.mp hx
    exact ⟨U, hU⟩
  obtain ⟨g, w053551, w841817⟩ :=
    w647341.2.exists_basicOpen_le (⟨w260349 c₁ c₂ pt w866800 w763468, w702408⟩ : w854001) w416294
  have w647743 : IsAffineOpen ((w528753 c₁ c₂).basicOpen g) :=
    ((w528753 c₁ c₂).affineBasicOpen g).2
  have w943574 : AlgebraicGeometry.Etale
      (((w528753 c₁ c₂).basicOpen g).ι ≫ w356004 c₁ c₂) := inferInstance
  have w854248 : AlgebraicGeometry.Etale
      (((w528753 c₁ c₂).basicOpen g).ι ≫ w176115 c₁ c₂) := inferInstance
  have w739407 : AlgebraicGeometry.Smooth
      (((w528753 c₁ c₂).basicOpen g).ι ≫ w356004 c₁ c₂) := inferInstance
  have w893933 : LocallyOfFiniteType
      ((((w528753 c₁ c₂).basicOpen g).ι ≫ w356004 c₁ c₂) ≫ p) := inferInstance
  have e1 : H₁.comap (w356004 c₁ c₂)
      = (c₁.w230504 {j₀}).comap (Limits.pullback.fst c₁.map c₂.map) :=
    (w895185 H₁ V (Limits.pullback.fst c₁.map c₂.map)).trans
      (congrArg (fun K : V.toScheme.IdealSheafData =>
        K.comap (Limits.pullback.fst c₁.map c₂.map)) hH₁)
  have e2 : H₂.comap (w176115 c₁ c₂)
      = (c₂.w230504 {j₀}).comap (Limits.pullback.snd c₁.map c₂.map) :=
    (w895185 H₂ V (Limits.pullback.snd c₁.map c₂.map)).trans
      (congrArg (fun K : V.toScheme.IdealSheafData =>
        K.comap (Limits.pullback.snd c₁.map c₂.map)) hH₂)
  have w694113 : H₁.comap (w356004 c₁ c₂) = H₂.comap (w176115 c₁ c₂) :=
    e1.trans (w322605.trans e2.symm)
  refine ⟨{ W := ((w528753 c₁ c₂).basicOpen g).toScheme
          , f₁ := ((w528753 c₁ c₂).basicOpen g).ι ≫ w356004 c₁ c₂
          , f₂ := ((w528753 c₁ c₂).basicOpen g).ι ≫ w176115 c₁ c₂
          , w := ⟨w260349 c₁ c₂ pt w866800 w763468, w841817⟩
          , w949835 := w647743
          , w579716 := w943574
          , w327139 := w854248
          , w762904 := w893933
          , w880486 := ?_
          , w804362 := ?_
          , w676487 := ?_
          , w840059 := ?_
          , w864142 := ?_
          , comp_p := ?_
          , w995004 := ?_ }⟩
  · exact w289405 c₁ c₂ pt w866800 w763468
  · exact w980198 c₁ c₂ pt w866800 w763468
  · refine w774669 ((w528753 c₁ c₂).basicOpen g).ι (w356004 c₁ c₂)
      (w176115 c₁ c₂) A A ?_
    exact w501782 _ _ ((w528753 c₁ c₂).basicOpen g)
      (fun y hy => w180757 y (w053551 hy))
  · refine w774669 ((w528753 c₁ c₂).basicOpen g).ι (w356004 c₁ c₂)
      (w176115 c₁ c₂) H₁ H₂ ?_
    exact congrArg (fun J : (w528753 c₁ c₂).IdealSheafData =>
      J.comap ((w528753 c₁ c₂).basicOpen g).ι) w694113
  · intro J w513829
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp w513829
    have key : (N[i]'hi).comap (w356004 c₁ c₂) = (N[i]'hi).comap (w176115 c₁ c₂) := by
      obtain ⟨hnone, hsome⟩ := w706442 i hi
      have w036517 : (N[i]'hi).comap (w356004 c₁ c₂)
          = (w360251 (N[i]'hi) V).comap (Limits.pullback.fst c₁.map c₂.map) :=
        w895185 _ V _
      have w105700 : (N[i]'hi).comap (w176115 c₁ c₂)
          = (w360251 (N[i]'hi) V).comap (Limits.pullback.snd c₁.map c₂.map) :=
        w895185 _ V _
      rw [w036517, w105700]
      cases hγ : γ i with
      | none =>
        rw [hnone hγ, Scheme.IdealSheafData.comap_top, Scheme.IdealSheafData.comap_top]
      | some w403562 =>
        have w610183 : w403562 ≠ j₀ := by
          intro h
          exact w248270 i (by rw [hγ, h])
        have w828283 : j₀ ∉ ({w403562} : Finset (Fin n)) := by
          simp only [Finset.mem_singleton]
          exact fun h => w610183 h.symm
        rw [hsome w403562 hγ, w691543 c₁ c₂ {w403562}, w437197 {w403562} w828283]
    refine w774669 ((w528753 c₁ c₂).basicOpen g).ι (w356004 c₁ c₂)
      (w176115 c₁ c₂) (N[i]'hi) (N[i]'hi) ?_
    exact congrArg (fun J : (w528753 c₁ c₂).IdealSheafData =>
      J.comap ((w528753 c₁ c₂).basicOpen g).ι) key
  · have hcs := w840506 c₁ c₂
    simp only [Category.assoc] at hcs ⊢
    rw [hcs]
  · have w748284 : w054139 k
          ((((w528753 c₁ c₂).basicOpen g).ι ≫ w356004 c₁ c₂) ≫ p)
          (A.comap (((w528753 c₁ c₂).basicOpen g).ι ≫ w356004 c₁ c₂)) μ
        = ((w054139 k p A μ).comap (w356004 c₁ c₂)).comap
            ((w528753 c₁ c₂).basicOpen g).ι := by
      simp only [w716219]
      rw [w042610 k p
        (((w528753 c₁ c₂).basicOpen g).ι ≫ w356004 c₁ c₂) (μ - 1) A]
      simp [Scheme.IdealSheafData.comap_comp]
    rw [w748284]
    obtain ⟨θ, hθ⟩ :=
      w516641 ((w528753 c₁ c₂).basicOpen g).ι
        ((w054139 k p A μ).comap (w356004 c₁ c₂))
    have hsub : Set.range ⇑(((w528753 c₁ c₂).basicOpen g).ι).base ⊆
        (w854001 : Set ↥(w528753 c₁ c₂)) := by
      rw [Scheme.Opens.range_ι]
      intro z hz
      exact w053551 hz
    have hrange := w743665
      ((((w054139 k p A μ).comap (w356004 c₁ c₂)).comap
        ((w528753 c₁ c₂).basicOpen g).ι).subschemeι)
      ((w528753 c₁ c₂).basicOpen g).ι θ
      (((w054139 k p A μ).comap (w356004 c₁ c₂)).subschemeι) hθ w854001 hsub
    exact w452556 _ _ _
      ((((w054139 k p A μ).comap (w356004 c₁ c₂)).subschemeι ⁻¹ᵁ w854001).ι)
      θ (IsOpenImmersion.lift _ θ hrange) (w356004 c₁ c₂) (w176115 c₁ c₂)
      hθ (IsOpenImmersion.lift_fac _ θ hrange) w102743

theorem w447287 (k : Type u) [Field k] [CharZero k]
    {P : Scheme.{u}} (p : P ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p]
    [LocallyOfFiniteType p] [QuasiCompact p]
    (A : P.IdealSheafData) {μ : ℕ} (hμ : 1 ≤ μ) (hinv : w829169 k p A μ)
    (w177772 : ∀ x : P, w900427 A x ≤ (μ : ℕ∞))
    (N : List P.IdealSheafData) (H₁ H₂ : P.IdealSheafData)
    (w710292 : w059955 p (H₁ :: N)) (w512207 : w059955 p (H₂ :: N))
    (hadm₁ : w636910 k p A μ H₁)
    (hadm₂ : w636910 k p A μ H₂) :
    ∃ (V : Scheme.{u}) (g₁ : V ⟶ P) (g₂ : V ⟶ P) (_ : Etale g₁) (_ : Etale g₂)
      (_ : QuasiCompact (g₁ ≫ p)) (w974165 : LocallyOfFiniteType (g₁ ≫ p)),
      g₁ ≫ p = g₂ ≫ p ∧
      w185976 A μ ⊆ Set.range ⇑g₁.base ∧
      w185976 A μ ⊆ Set.range ⇑g₂.base ∧
      A.comap g₁ = A.comap g₂ ∧
      H₁.comap g₁ = H₂.comap g₂ ∧
      N.map (fun J => J.comap g₁) = N.map (fun J => J.comap g₂) ∧
      (@w054139 k _ _ V (g₁ ≫ p) w974165 (A.comap g₁) μ).subschemeι ≫ g₁ =
        (@w054139 k _ _ V (g₁ ≫ p) w974165 (A.comap g₁) μ).subschemeι ≫ g₂ :=
  w606735 k p A μ N H₁ H₂
    (fun pt w167635 =>
      w170253 k p A hμ hinv N H₁ H₂ w710292 w512207 hadm₁ hadm₂ pt w167635)

end w947660
