module

public import P.M44821
public import P.M74942
public import P.M14894
public import P.M75220
public import P.M27479
public import P.M14136
public import P.M09622
public import P.M52114
public import P.M88122

@[expose] public section

noncomputable section

namespace w920300.w196431.w543356

open w357961 w357961.w903466 w357961.w080701 w883580.Field w920300.w196431.v556251
open scoped NNReal NumberField

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {h : v166225 L} {p : v921748 L} {ι : Type}
  {ℓ : ι → h.W.M.F × h.W.M.F} {A : ℝ≥0} {ρ o : ℝ}

private theorem w856886 {J : Finset v642603} {x : h.W.M.F} (hx : w964890 J x) (a : ℝ) :
    w964890 J (w560912.v777704 (x.step a)) := by
  intro g I' hg hd
  have e : h.W.v481252 g x = x := hx g I' hg hd
  show h.W.v481252 g (w560912.v777704 (x.step a)) = w560912.v777704 (x.step a)
  refine w560912.ext (funext fun b => ?_)
  rw [w058570.w372066, w560912.w340612]
  split_ifs
  · simp
  · rw [← w058570.w372066, e]
  · simp

private theorem w366373 {J : Finset v642603} {w : h.W.M.F} (hw : w964890 J w) : w964890 J w.w219048 := by
  intro g I' hg hd
  have e : h.W.v481252 g w = w := hw g I' hg hd
  show h.W.v481252 g w.w219048 = w.w219048
  unfold w560912.w219048
  rw [w058570.w136304, e]

private theorem w985170 (n : (h.w683382 p).T.tow738040.X) (z : h.W.M.F) :
    w617739 (h.w683382 p) n z.w219048 = w617739 (h.w683382 p) n z := by
  unfold w617739
  split_ifs with hb
  · simp only [w877358.v885041, w560912.w549154 (w883580.Field.w553956.w136977 h.toExt)]
  · rfl

private theorem w227092 (l : List h.W.M.F) (hl : ∀ x ∈ l, ∃ I : Finset v642603, w964890 I x) :
    ∃ J₀ : Finset v642603, ∀ x ∈ l, w964890 J₀ x := by
  classical
  induction l with
  | nil => exact ⟨∅, by simp⟩
  | cons a l ih =>
    obtain ⟨I, hI⟩ := hl a (by simp)
    obtain ⟨J, w513829⟩ := ih (fun x hx => hl x (by simp [hx]))
    refine ⟨I ∪ J, fun x hx => ?_⟩
    rcases List.mem_cons.1 hx with rfl | hx
    · exact hI.mono Finset.subset_union_left
    · exact (w513829 x hx).mono Finset.subset_union_right

theorem w130879 (U : v232698 h p ℓ A ρ o) (i : ι) {J : Finset v642603} (w513829 : Disjoint U.I₀ J)
    {x : h.W.M.F} (hx : w964890 J x) (a : ℝ) :
    w530770 (U.s.v963957.v040221 (U.w336998 i).1).w219048 (w560912.v777704 (U.s.v963957.res.red (x.step a))).w219048 ≤ U.e := by
  have hm1 := w883580.Field.w553956.w136977 h.toExt
  rw [← w920300.w379801.w525306 U.s.v963957.res (U.w336998 i).1 (x.step a)]
  have w573381 : U.s.v963957.w907786 (U.s.v963957.v885041 (w560912.v777704 (x.step a))) = 0 := w883580.Field.v690086.w528661.w247495 _ _
  change U.s.v963957.b (U.w336998 i).1 (U.s.v963957.v885041 (w560912.v777704 (x.step a))) ≤ U.e
  rw [U.s.w782472 (U.w336998 i).1 w573381, U.s.w262975]
  obtain ⟨J₀, hJ₀⟩ := w227092 U.s.w846178 (fun z hz => let ⟨I', _, hI'⟩ := U.s.w278090 z hz; ⟨I', hI'⟩)
  obtain ⟨σ, w796220, w097013, w196975, w965006, -, w382417⟩ := w469682 U.s J₀ hJ₀ w513829
  have hind : w964890 J (w560912.v777704 (x.step a)) := w856886 hx a
  have e1 := w920300.w196431.w559557.w844121 U.s σ w796220 ((w590413 h.toExt).φ (U.w336998 i).1) ((w590413 h.toExt).φ (w560912.v777704 (x.step a)))
  rw [w097013 _ (U.w119464 i).1] at e1
  obtain ⟨w586492, hg0⟩ := (w590413 h.toExt).spec J
  have hφ : (w590413 h.toExt).φ (w560912.v777704 (x.step a)) = w586492 • w560912.v777704 (x.step a) := hg0 _ hind
  have hI1 : w032032 (w560912.v777704 (x.step a)) 1 := by
    refine ⟨by rw [w560912.w340612, if_pos (by norm_num)], fun b hb => ?_⟩
    rw [w560912.w340612, if_neg (by linarith), if_neg (by linarith)]
  have w638893 : w032032 (σ • (w590413 h.toExt).φ (w560912.v777704 (x.step a))) 1 := by
    rw [hφ, w058570.v050755, w058570.v050755]
    exact w883580.Field.w553956.w714998 h.toExt σ (w883580.Field.w553956.w714998 h.toExt w586492 hI1)
  have w041106 : w225675 (σ • (w590413 h.toExt).φ (w560912.v777704 (x.step a))) ≤ 1 := by
    rw [hφ, w920300.w379801.w052195.w960837, w920300.w379801.w052195.w960837]
    exact w357961.w080701.w936444.w345654 hm1 _
  have hA : (σ • (w590413 h.toExt).φ (w560912.v777704 (x.step a))).w219048 ∈ w094200 h.toExt U.r' := by
    refine ⟨w560912.w432460 hm1 _, ⟨_, w638893.v933416 _⟩, ?_, w196975, w965006, w366373 (w382417 _ hind)⟩
    exact (w560912.w257955 hm1 _).trans (w041106.trans U.one_le)
  have hμ : (v640539.w435195 (h.w683382 p)).R U.s.v749107 (σ • (w590413 h.toExt).φ (w560912.v777704 (x.step a))).w219048 ∈
      (v640539.w435195 (h.w683382 p)).w003193 (w094200 h.toExt U.r') U.s.v749107 2 :=
    Or.inl (Or.inr ⟨U.s.v749107, Set.mem_singleton _, _, hA, rfl⟩)
  have key := U.w050415.w152924 _ hμ _ (U.mem i).1
  have w797648 : (v640539.w435195 (h.w683382 p)).R U.s.v749107 (σ • (w590413 h.toExt).φ (w560912.v777704 (x.step a))).w219048 =
      (v640539.w435195 (h.w683382 p)).R U.s.v749107 (σ • (w590413 h.toExt).φ (w560912.v777704 (x.step a))) :=
    w985170 _ _
  rw [w797648, e1] at key
  exact key

theorem w129604 (U : v232698 h p ℓ A ρ o) (i : ι) : (U.w336998 i).1.v463997 = 0 := by
  have hc : ((w590413 h.toExt).φ (U.w336998 i).1).v463997 = 0 := (U.w439389.1 _ (U.mem i).1).1
  obtain ⟨w586492, hg0⟩ := (w590413 h.toExt).spec U.I₀
  rw [hg0 _ (U.w119464 i).1, w058570.v050755, w058570.w882102] at hc
  exact hc

end w920300.w196431.w543356
