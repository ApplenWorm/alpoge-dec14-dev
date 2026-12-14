module

public import P.M44821
public import P.M21962
public import P.M53282

@[expose] public section

noncomputable section

namespace w920300.w196431.w559557

open w357961 w357961.w903466 w357961.w080701 w883580.Field w920300.w196431 w920300.w196431.v556251
open scoped NNReal NumberField

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem w592838 {h : Ext L} {I : Finset v642603} {x : h.W.M.F} (c : ℝ≥0) (hx : w964890 I x) :
    w964890 I (c • x) := by
  intro g I' hg hd
  have e : h.W.v481252 g x = x := hx g I' hg hd
  show h.W.v481252 g (c • x) = c • x
  rw [h.W.w527087, e]

theorem w790042 {h : Ext L} {I : Finset v642603} {x x' : h.W.M.F} (hx : w964890 I x)
    (hx' : w964890 I x') : w964890 I (x ⊞₂ x') := by
  intro g I' hg hd
  have e : h.W.v481252 g x = x := hx g I' hg hd
  have e' : h.W.v481252 g x' = x' := hx' g I' hg hd
  show h.W.v481252 g (x ⊞₂ x') = x ⊞₂ x'
  rw [h.W.w648701, e, e']

theorem w932161 {h : Ext L} (g : w354531 v642603) (x x' : h.W.M.F) : dist (g • x) (g • x') = dist x x' :=
  (h.W.w342734 g).dist_eq x x'

theorem w977072 {h : Ext L} (g : w354531 v642603) (x : h.W.M.F) : w225675 (g • x) = w225675 x := by
  show dist (h.W.v481252 g x) 0 = dist x 0
  calc dist (h.W.v481252 g x) 0 = dist (h.W.v481252 g x) (h.W.v481252 g 0) := by rw [h.W.w396783]
    _ = dist x 0 := (h.W.w342734 g).dist_eq x 0

theorem w368319 {h : Ext L} (g : w354531 v642603) (x : h.W.M.F) : (g • x).v463997 = x.v463997 := h.W.w882102 g x

theorem w061359 {h : Ext L} (g : w354531 v642603) (c : ℝ≥0) (a b : h.W.M.F) :
    g • (c • (a ⊞₂ b)) = c • (g • a ⊞₂ g • b) := by
  show h.W.v481252 g (c • (a ⊞₂ b)) = c • (h.W.v481252 g a ⊞₂ h.W.v481252 g b)
  rw [h.W.w527087, h.W.w648701]

theorem w743898 {h : Ext L} (g : w354531 v642603) (c : ℝ≥0) (a : h.W.M.F) : g • (c • a) = c • (g • a) :=
  h.W.w527087 g c a

theorem w512998 {h : Ext L} (l : List h.W.M.F) (H : ∀ x ∈ l, ∃ I : Finset v642603, w964890 I x) :
    ∃ J₀ : Finset v642603, ∀ x ∈ l, w964890 J₀ x := by
  induction l with
  | nil => exact ⟨∅, fun x hx => by simp at hx⟩
  | cons a l ih =>
    obtain ⟨Ia, ha⟩ := H a (by simp)
    obtain ⟨J₀, w513829⟩ := ih fun x hx => H x (by simp [hx])
    refine ⟨Ia ∪ J₀, fun x hx => ?_⟩
    rcases List.mem_cons.1 hx with rfl | hx
    · exact ha.mono Finset.subset_union_left
    · exact (w513829 x hx).mono Finset.subset_union_right

theorem w844121 {h : v166225 L} {p : v921748 L} (s : v750023 h p) (σ : w354531 v642603)
    (hσ : (h.w167406 p).w640331 σ s.v749107 = s.v749107) (Y X : h.W.M.F) :
    (v640539.w435195 (h.w683382 p)).w464261 s.v749107 (σ • Y) ((v640539.w435195 (h.w683382 p)).R s.v749107 (σ • X)) =
      (v640539.w435195 (h.w683382 p)).w464261 s.v749107 Y ((v640539.w435195 (h.w683382 p)).R s.v749107 X) := by
  have w815496 : (h.w167406 p).w640331 σ (w617739 (h.w683382 p) s.v749107 X) = w617739 (h.w683382 p) s.v749107 (h.W.v481252 σ X) := by
    rw [w750911 (h.w683382 p) (h.w167406 p) (⟨h.W.act, h.W.w610832⟩ : w322504.w696799 (w354531 v642603) h.W.M)
      (h.w774904 p) σ s.v749107 X, hσ] <;> rfl
  have e1 := w982185.w115964 h p σ Y (w617739 (h.w683382 p) s.v749107 X)
  have e2 := w982185.w115964 h p σ Y s.v749107
  rw [w815496] at e1
  rw [hσ] at e2
  show (h.v485645 p).b (h.W.v481252 σ Y) (w617739 (h.w683382 p) s.v749107 (h.W.v481252 σ X)) - (h.v485645 p).b (h.W.v481252 σ Y) s.v749107 =
    (h.v485645 p).b Y (w617739 (h.w683382 p) s.v749107 X) - (h.v485645 p).b Y s.v749107
  rw [e1, e2]

theorem w484661 {h : v166225 L} {p : v921748 L} {ι : Type} {ℓ : ι → h.W.M.F × h.W.M.F} {A : ℝ≥0}
    {ρ o : ℝ} (U : v232698 h p ℓ A ρ o) {y u : h.W.M.F} (w003997 : (y, u) ∈ w038703 h.toExt ℓ o)
    {z w : h.W.M.F} (hz : v721114 h.toExt ρ z) (hw : v721114 h.toExt ρ w)
    (hap : w355524 h.toExt {u} {z, w}) :
    ∃ (i : ι) (u₁ z₁ w₁ : h.W.M.F) (J : Finset v642603), w518530 J ∧ w964890 J z₁ ∧ w964890 J w₁ ∧
      w106374 u₁ ∧ w106374 z₁ ∧ w106374 w₁ ∧ w225675 z₁ ≤ ρ ∧ w225675 w₁ ≤ ρ ∧
      dist u₁ ((w590413 h.toExt).φ (U.w336998 i).2) ≤ U.θ ∧ w225675 ((w590413 h.toExt).φ (U.w336998 i).2) ≤ ρ ∧
      U.s.v963957.b z (U.s.v963957.v885041 (A • (u ⊞₂ w))) - U.s.v963957.b z (U.s.v963957.v885041 (A • w)) =
        (v640539.w435195 (h.w683382 p)).w464261 U.s.v749107 z₁ ((v640539.w435195 (h.w683382 p)).R U.s.v749107 (A • (u₁ ⊞₂ w₁))) -
          (v640539.w435195 (h.w683382 p)).w464261 U.s.v749107 z₁ ((v640539.w435195 (h.w683382 p)).R U.s.v749107 (A • w₁)) := by
  obtain ⟨-, hu0, i, g, -, hdu⟩ := w003997
  have w752010 : u.v463997 = 0 := hu0
  have w425502 : dist u (g • (ℓ i).2) ≤ o := hdu
  obtain ⟨k, I, J, w632629, -, w976842, w892758⟩ := w945056 h.toExt hap g⁻¹ U.I₀
  have hku := w976842 u (Set.mem_singleton u)
  have w881811 : w964890 J (k • z) := w892758 z (by simp)
  have w368782 : w964890 J (k • w) := w892758 w (by simp)
  obtain ⟨g1, hg1⟩ := (w590413 h.toExt).spec (I ∪ J ∪ U.I₀)
  have w237090 : I ⊆ I ∪ J ∪ U.I₀ := Finset.subset_union_left.trans Finset.subset_union_left
  have w527557 : J ⊆ I ∪ J ∪ U.I₀ := Finset.subset_union_right.trans Finset.subset_union_left
  have s0 : U.I₀ ⊆ I ∪ J ∪ U.I₀ := Finset.subset_union_right
  have w196696 : (w590413 h.toExt).φ (k • u) = g1 • (k • u) := hg1 _ (hku.2.mono w237090)
  have w836293 : (w590413 h.toExt).φ (k • z) = g1 • (k • z) := hg1 _ (w881811.mono w527557)
  have hφw : (w590413 h.toExt).φ (k • w) = g1 • (k • w) := hg1 _ (w368782.mono w527557)
  have w916524 : (w590413 h.toExt).φ (U.w336998 i).2 = g1 • (U.w336998 i).2 := hg1 _ ((U.w119464 i).2.mono s0)
  have hφ1 : (w590413 h.toExt).φ (A • (k • u ⊞₂ k • w)) =
      A • ((w590413 h.toExt).φ (k • u) ⊞₂ (w590413 h.toExt).φ (k • w)) := by
    rw [hg1 _ (w592838 A (w790042 (hku.2.mono w237090) (w368782.mono w527557))), w196696, hφw, w061359]
  have hφ2 : (w590413 h.toExt).φ (A • (k • w)) = A • (w590413 h.toExt).φ (k • w) := by
    rw [hg1 _ (w592838 A (w368782.mono w527557)), hφw, w743898]
  obtain ⟨J₀, hJ₀⟩ := w512998 U.s.w846178 fun x hx => (U.s.w278090 x hx).imp fun _ hI => hI.2
  obtain ⟨σ, w312478, w673898, w196975, w965006, -, w382417⟩ := w469682 U.s J₀ hJ₀ w632629.symm
  have hσ := w844121 U.s σ w312478
  have hk : ∀ x, U.s.v963957.b z (U.s.v963957.v885041 x) = U.s.v963957.b (k • z) (U.s.v963957.v885041 (k • x)) := by
    intro x
    rw [w920300.w379801.w275783, w920300.w379801.w115964]
  have hB : ∀ x, U.s.v963957.b (k • z) (U.s.v963957.v885041 x) =
      (v640539.w435195 (h.w683382 p)).w464261 U.s.v749107 ((w590413 h.toExt).φ (k • z))
        ((v640539.w435195 (h.w683382 p)).R U.s.v749107 ((w590413 h.toExt).φ x)) := by
    intro x
    rw [v750023.w782472 U.s (k • z) (m := U.s.v963957.v885041 x) (U.s.v963957.v485645.w453492 x x).2.1,
      v750023.w262975] <;> rfl
  refine ⟨i, σ • (w590413 h.toExt).φ (k • u), σ • (w590413 h.toExt).φ (k • z),
    σ • (w590413 h.toExt).φ (k • w), w196975, w965006, w382417 _ w881811, w382417 _ w368782, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · show (σ • (w590413 h.toExt).φ (k • u)).v463997 = 0
    rw [w196696, w368319, w368319, w368319]
    exact w752010
  · show (σ • (w590413 h.toExt).φ (k • z)).v463997 = 0
    rw [w836293, w368319, w368319, w368319]
    exact hz.1
  · show (σ • (w590413 h.toExt).φ (k • w)).v463997 = 0
    rw [hφw, w368319, w368319, w368319]
    exact hw.1
  · rw [w836293, w977072, w977072, w977072]
    exact hz.2
  · rw [hφw, w977072, w977072, w977072]
    exact hw.2
  · rw [← w673898 _ (U.w119464 i).2, w932161, w196696, w916524, w932161, hku.1]
    have e : dist (g⁻¹ • u) (U.w336998 i).2 = dist u (g • (U.w336998 i).2) := by
      rw [← w932161 g, smul_inv_smul]
    rw [e]
    have t := dist_triangle u (g • (ℓ i).2) (g • (U.w336998 i).2)
    rw [w932161] at t
    have w570428 := (U.w305471 i).2
    rw [dist_comm] at w570428
    linarith
  · rw [w916524, w977072]
    exact (U.norm_le i).2
  · calc U.s.v963957.b z (U.s.v963957.v885041 (A • (u ⊞₂ w))) - U.s.v963957.b z (U.s.v963957.v885041 (A • w))
        = U.s.v963957.b (k • z) (U.s.v963957.v885041 (A • (k • u ⊞₂ k • w))) -
            U.s.v963957.b (k • z) (U.s.v963957.v885041 (A • (k • w))) := by
          rw [hk (A • (u ⊞₂ w)), hk (A • w), w061359 k A u w, w743898 k A w]
      _ = (v640539.w435195 (h.w683382 p)).w464261 U.s.v749107 ((w590413 h.toExt).φ (k • z))
            ((v640539.w435195 (h.w683382 p)).R U.s.v749107 ((w590413 h.toExt).φ (A • (k • u ⊞₂ k • w)))) -
          (v640539.w435195 (h.w683382 p)).w464261 U.s.v749107 ((w590413 h.toExt).φ (k • z))
            ((v640539.w435195 (h.w683382 p)).R U.s.v749107 ((w590413 h.toExt).φ (A • (k • w)))) := by
          rw [hB, hB]
      _ = (v640539.w435195 (h.w683382 p)).w464261 U.s.v749107 ((w590413 h.toExt).φ (k • z))
            ((v640539.w435195 (h.w683382 p)).R U.s.v749107
              (A • ((w590413 h.toExt).φ (k • u) ⊞₂ (w590413 h.toExt).φ (k • w)))) -
          (v640539.w435195 (h.w683382 p)).w464261 U.s.v749107 ((w590413 h.toExt).φ (k • z))
            ((v640539.w435195 (h.w683382 p)).R U.s.v749107 (A • (w590413 h.toExt).φ (k • w))) := by
          rw [hφ1, hφ2]
      _ = _ := by
          rw [← w061359 σ A, ← w743898 σ A, hσ, hσ]

end w920300.w196431.w559557
