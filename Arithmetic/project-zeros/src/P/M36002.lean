module
public import P.M02596

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w357961
open w903466 v767560

namespace w816265
variable (W : w816265) {ρ κ ρ' κ' : Type}

theorem w767385 {x : w142571 v642603} (h : x.v818032) : (W.v644959 x).v818032 :=
  Exists.elim h fun _ hI => ⟨_, W.w744055 hI⟩

theorem w104423 [DecidableEq ρ] {s : w911996 v642603 ρ κ} (h : s.v225906 w142571.v818032) :
    (s.w809305 W.v644959).v225906 w142571.v818032 :=
  ⟨fun i => W.w767385 (h.1 i), h.2⟩

theorem w969344 (s : w911996 v642603 ρ κ) (u : Matrix ρ κ' ℤ) (s' : w911996 v642603 ρ' κ') :
    (s.v108763 u s').w809305 W.v644959 = (s.w809305 W.v644959).v108763 u (s'.w809305 W.v644959) := by
  unfold w911996.v108763 w911996.w809305
  congr 1
  funext i
  cases i <;> rfl

private theorem w070248 (s : w911996 v642603 ρ κ) (s' : w911996 v642603 ρ' κ') :
    (s.v078602 s').w809305 W.v644959 = (s.w809305 W.v644959).v078602 (s'.w809305 W.v644959) :=
  W.w969344 s 0 s'

theorem w638790 (x x' : w142571 v642603) (ϑ : ℝ) :
    (w911996.v908891 x x' ϑ).w809305 W.v644959 = w911996.v908891 (W.v644959 x) (W.v644959 x') ϑ := by
  unfold w911996.v908891 w911996.w809305
  congr 1
  funext b
  cases b <;> rfl

theorem w452047 (s : w911996 v642603 ρ κ) {ξ : ℝ} (hξ : 0 < ξ) :
    (s.v563462 ξ).w809305 W.v644959 = (s.w809305 W.v644959).v563462 ξ := by
  unfold w911996.v563462 w911996.w809305
  congr 1
  funext i
  exact W.w596933 hξ _

theorem w321525 [DecidableEq ρ] [Fintype κ] {s : w911996 v642603 ρ κ} (hs : s.v225906 w142571.v818032)
    {g : Equiv.Perm (v257026 v642603)} (hg : w663204 g) : ∃ g', w663204 g' ∧
      (s.w809305 (w142571.move g)).w809305 W.v644959 = (s.w809305 W.v644959).w809305 (w142571.move g') := by
  obtain ⟨I₀, hI₀⟩ := hg
  obtain ⟨I₁, hI₁⟩ := w142571.w181075 s.x hs.1
  obtain ⟨g', hg', e⟩ := W.w484661 (hI₀.mono (Finset.subset_union_left : I₀ ⊆ I₀ ∪ I₁))
  refine ⟨g', hg', ?_⟩
  unfold w911996.w809305
  congr 1
  funext i
  exact e _ ((hI₁ i).v426630 Finset.subset_union_right)

theorem w664180 {s : w911996 v642603 ρ κ} {I I' : Finset v642603} {x' : w142571 v642603} (hs : s.w662836 I) (hx' : x'.w892331 I')
    (hd : Disjoint I I') :
    (s.w809305 fun x => x.add x').w809305 W.v644959 = (s.w809305 W.v644959).w809305 fun x => x.add (W.v644959 x') := by
  unfold w911996.w809305
  congr 1
  funext i
  exact W.w869188 (hs i) hx' hd
end w816265

section Valid
variable {ρ κ ρ' κ' : Type} [DecidableEq ρ] [DecidableEq ρ'] {Q : w142571 v642603 → Prop}

private theorem w772941 {s : w911996 v642603 ρ κ} {s' : w911996 v642603 ρ' κ'} (h : s.v225906 Q) (h' : s'.v225906 Q) :
    (s.v078602 s').v225906 Q := by
  refine ⟨fun i => ?_, fun j => ?_⟩
  · cases i
    · exact h.1 _
    · exact h'.1 _
  · cases j with
    | inl j =>
      obtain ⟨i, hi⟩ := h.2 j
      exact ⟨Sum.inl i, fun j' => by cases j' <;> simp [w911996.v078602, w911996.v108763, hi]⟩
    | inr j =>
      obtain ⟨i, hi⟩ := h'.2 j
      exact ⟨Sum.inr i, fun j' => by cases j' <;> simp [w911996.v078602, w911996.v108763, hi]⟩

private theorem w120854 {x : ρ → w142571 v642603} (hx : ∀ j, Q (x j)) (β : ρ → ℝ) : (w911996.v930599 x β).v225906 Q :=
  ⟨hx, fun j => ⟨j, fun _ => Matrix.one_apply⟩⟩

end Valid

private theorem w200302 {x : w142571 v642603} (h : x.v818032) {ξ : ℝ} (hξ : 0 < ξ) : (x.v563462 ξ).v818032 :=
  Exists.elim h fun _ hI => ⟨_, hI.v563462 hξ⟩

structure w843695 {I : Type*} (l : Filter I) (W : I → w816265) (f f' : w473935 v642603) : Prop where
  tendsto : ∀ {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] (s : w911996 v642603 ρ κ), s.v225906 w142571.v818032 →
    Tendsto (fun i => f (s.w809305 (W i).v644959)) l (𝓝 (f' s))

namespace w843695
variable {I : Type*} {l : Filter I} [l.NeBot] {W : I → w816265} {f f' : w473935 v642603} (lim : w843695 l W f f')
  {ρ κ ρ' κ' : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] [Fintype ρ'] [DecidableEq ρ'] [Fintype κ']
include lim

theorem eq {s : w911996 v642603 ρ κ} {s' : w911996 v642603 ρ' κ'} (hs : s.v225906 w142571.v818032) (hs' : s'.v225906 w142571.v818032)
    (h : ∀ i, f (s.w809305 (W i).v644959) = f (s'.w809305 (W i).v644959)) : f' s = f' s' :=
  tendsto_nhds_unique ((lim.tendsto s hs).congr h) (lim.tendsto s' hs')

theorem le {s : w911996 v642603 ρ κ} {s' : w911996 v642603 ρ' κ'} (hs : s.v225906 w142571.v818032) (hs' : s'.v225906 w142571.v818032)
    (h : ∀ i, f (s.w809305 (W i).v644959) ≤ f (s'.w809305 (W i).v644959)) : f' s ≤ f' s' :=
  le_of_tendsto_of_tendsto' (lim.tendsto s hs) (lim.tendsto s' hs') h

theorem w727006 (h : v602443 w142571.v818032 f) : v602443 w142571.v818032 f' where
  add s s' hs hs' := by
    refine tendsto_nhds_unique (lim.tendsto _ (w772941 hs hs')) ?_
    refine ((lim.tendsto s hs).add (lim.tendsto s' hs')).congr fun i => ?_
    rw [w816265.w070248, h.add _ _ ((W i).w104423 hs) ((W i).w104423 hs')]
  diag x β hx := by
    refine tendsto_nhds_unique (lim.tendsto _ (w120854 hx β)) ?_
    exact tendsto_const_nhds.congr fun i =>
      (h.diag (fun j => (W i).v644959 (x j)) β fun j => (W i).w767385 (hx j)).symm
  mono s s' p p' q hs hs' hpp hp'p w573381 hx :=
    lim.le hs' hs fun i => h.mono _ _ p p' q ((W i).w104423 hs) ((W i).w104423 hs') hpp hp'p w573381
      fun a b hq => ⟨congrArg (W i).v644959 (hx a b hq).1, (hx a b hq).2⟩
  w881442 s u s' hs hs' hb := by
    refine lim.le (w772941 hs hs') hb fun i => ?_
    have hb' := (W i).w104423 hb
    rw [w816265.w969344] at hb'
    rw [w816265.w070248, w816265.w969344]
    exact h.w881442 _ u _ ((W i).w104423 hs) ((W i).w104423 hs') hb'
  move s g hs hg := by
    have w573381 : (s.w809305 (w142571.move g)).v225906 w142571.v818032 := ⟨fun i => (hs.1 i).move hg, hs.2⟩
    refine lim.eq w573381 hs fun i => ?_
    obtain ⟨g', hg', e⟩ := (W i).w321525 hs hg
    rw [e]
    exact h.move _ g' ((W i).w104423 hs) hg'
  context s I I' x' hs w939158 hx' w738173 hd := by
    have w573381 : (s.w809305 fun x => x.add x').v225906 w142571.v818032 :=
      ⟨fun i => ⟨_, (w939158 i).add w738173 hd⟩, hs.2⟩
    refine lim.eq w573381 hs fun i => ?_
    rw [(W i).w664180 w939158 w738173 hd]
    exact h.context _ _ _ _ ((W i).w104423 hs) (fun j => (W i).w744055 (w939158 j)) ((W i).w767385 hx')
      ((W i).w744055 w738173) ((W i).w436868 hd)
  raise s c hs :=
    tendsto_nhds_unique (lim.tendsto (s.w232864 fun i => s.β i + c) hs)
      (((lim.tendsto s hs).add_const _).congr fun i => (h.raise _ c ((W i).w104423 hs)).symm)

theorem v563462 {Δ : ℕ → w473935 v642603} (h : w887255 w142571.v818032 f Δ) (s : w911996 v642603 ρ κ) {ξ : ℝ} (hξ : 0 < ξ)
    (hs : s.v225906 w142571.v818032) : f' (s.v563462 ξ) = ξ * f' s := by
  have w573381 : (s.v563462 ξ).v225906 w142571.v818032 := ⟨fun i => w200302 (hs.1 i) hξ, hs.2⟩
  refine tendsto_nhds_unique (lim.tendsto _ w573381) (((lim.tendsto s hs).const_mul ξ).congr fun i => ?_)
  rw [(W i).w452047 s hξ]
  exact (h.scale _ ξ hξ ((W i).w104423 hs)).symm

theorem v242335 {Δ : ℕ → w473935 v642603} (h : w887255 w142571.v818032 f Δ) (s : w911996 v642603 ρ κ) (hs : s.v225906 w142571.v818032) :
    ConvexOn ℝ Set.univ fun β => f' (s.w232864 β) := by
  refine ⟨convex_univ, ?_⟩
  intro β _ β' _ a b ha hb hab
  have t : ∀ γ, Tendsto (fun i => f ((s.w232864 γ).w809305 (W i).v644959)) l (𝓝 (f' (s.w232864 γ))) :=
    fun γ => lim.tendsto (s.w232864 γ) hs
  simp only [smul_eq_mul]
  refine le_of_tendsto_of_tendsto' (t _) (((t β).const_mul a).add ((t β').const_mul b)) fun i => ?_
  have hi := (h.convex _ ((W i).w104423 hs)).2 (Set.mem_univ β) (Set.mem_univ β') ha hb hab
  simp only [smul_eq_mul] at hi
  exact hi

theorem w071617 {Δ Δ' : ℕ → w473935 v642603} (h : w988133 w142571.v818032 f Δ)
    (w099867 : ∀ ℓ : ℕ, ℓ.Prime → w843695 l W (Δ ℓ) (Δ' ℓ)) : w988133 w142571.v818032 f' Δ' where
  w727006 ℓ hℓ := (w099867 ℓ hℓ).w727006 (h.w727006 ℓ hℓ)
  prime ℓ hℓ _ _ _ _ _ _ s k hs hs' := (w099867 ℓ hℓ).eq hs' hs fun i =>
    h.prime ℓ hℓ _ k ((W i).w104423 hs) ((W i).w104423 hs')
  le ℓ hℓ _ _ _ _ _ s hs :=
    le_of_tendsto_of_tendsto' ((w099867 ℓ hℓ).tendsto s hs) (lim.tendsto s hs) fun i => h.le ℓ hℓ _ ((W i).w104423 hs)
  star s hs P hP ε hε := by
    obtain ⟨sh, w, share, w758493, w353121⟩ := w641732 l s.v s.β
      (fun i β => f ((s.w232864 β).w809305 (W i).v644959)) (fun β => f' (s.w232864 β))
      (fun i => ∑ ℓ ∈ P, Real.log ℓ * (f (s.w809305 (W i).v644959) - Δ ℓ (s.w809305 (W i).v644959)))
      (∑ ℓ ∈ P, Real.log ℓ * (f' s - Δ' ℓ s)) (fun β => lim.tendsto (s.w232864 β) hs)
      (tendsto_finsetSum _ fun ℓ hℓ => ((lim.tendsto s hs).sub ((w099867 ℓ (hP ℓ hℓ)).tendsto s hs)).const_mul _)
      (.of_forall fun i => h.star _ ((W i).w104423 hs) P hP)
    exact ⟨sh, w, share, w758493, w353121.trans (le_add_of_nonneg_right hε.le)⟩
end w843695

namespace w722610
variable (P : w722610) {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ]

theorem w429520 {s : w911996 v642603 ρ κ} (hs : s.v225906 w142571.v818032) :
    ∃ C, ∀ W : w816265, P.J (s.w809305 W.v644959) ≤ C := by
  have z : (w142571.v665726 : w142571 v642603).v818032 := ⟨∅, w142571.w413883⟩
  refine ⟨w083718 s.v (fun _ => P.F w142571.v665726) s.β + ∑ i, (s.x i).norm, fun W => ?_⟩
  have hx : ∀ i, (W.v644959 (s.x i)).v818032 := fun i => W.w767385 (hs.1 i)
  have hd : ∀ i, dist (P.F (W.v644959 (s.x i))) (P.F w142571.v665726) = (s.x i).norm := fun i => by
    obtain ⟨I, hI⟩ := hx i
    rw [P.rep.w075569 w982588 P.model (hx i) z hI.w742381, hI.w262073, W.w065311 (hs.1 i)]
  rw [← P.rep.deg _ (W.w104423 hs), w694990]
  show w083718 s.v (fun i => P.F (W.v644959 (s.x i))) s.β ≤ _
  have e := w292165 P.rep.mass hs.2 (fun i => P.F (W.v644959 (s.x i))) (fun _ => P.F w142571.v665726) s.β
  simp only [hd] at e
  linarith [le_abs_self (w083718 s.v (fun i => P.F (W.v644959 (s.x i))) s.β - w083718 s.v (fun _ => P.F w142571.v665726) s.β)]

theorem w789234 {f : w473935 v642603} (hf : v354363 w142571.v818032 P.J f) {s : w911996 v642603 ρ κ}
    (hs : s.v225906 w142571.v818032) : ∃ C, ∀ W : w816265, |f (s.w809305 W.v644959)| ≤ C := by
  obtain ⟨C, hC⟩ := P.w429520 hs
  choose c hc using hs.2
  have low : ∀ W : w816265, ∑ j, s.β (c j) ≤ f (s.w809305 W.v644959) := fun W => by
    classical
    have hx : ∀ j, (W.v644959 (s.x (c j))).v818032 := fun j => W.w767385 (hs.1 (c j))
    refine (hf.w727006.diag (fun j => W.v644959 (s.x (c j))) (fun j => s.β (c j)) hx).symm.le.trans ?_
    refine hf.w727006.mono _ _ 1 1 (Matrix.of fun i j => if i = c j then 1 else 0) (W.w104423 hs)
      (w120854 hx _) (Matrix.one_mul 1) (Matrix.one_mul 1) ?_ fun i j hq => ?_
    · ext j' j
      simp [w911996.v930599, w911996.w809305, Matrix.mul_apply, Matrix.one_apply, hc]
    · have e : i = c j := by
        by_contra w713276
        exact hq (by simp [w713276])
      subst e
      exact ⟨rfl, le_rfl⟩
  refine ⟨max C (-∑ j, s.β (c j)), fun W => abs_le.2 ⟨?_, ?_⟩⟩
  · linarith [low W, le_max_right C (-∑ j, s.β (c j))]
  · exact (hf.le _ (W.w104423 hs)).trans ((hC W).trans (le_max_left _ _))

theorem w295440 {f : w473935 v642603} (hf : v354363 w142571.v818032 P.J f) {I : Type*} (𝒰 : Ultrafilter I)
    (W : I → w816265) : w843695 𝒰 W f fun s => w973788 𝒰 fun i => f (s.w809305 (W i).v644959) where
  tendsto s hs := by
    obtain ⟨C, hC⟩ := P.w789234 hf hs
    exact w329950 𝒰 (Filter.Eventually.of_forall fun i => hC (W i))
end w722610

end w357961
