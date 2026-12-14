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

theorem w767385 {x : w142571 v642603} (h : x.v818032) : (W.v644959 x).v818032 := let ⟨_, h⟩ := h; ⟨_, W.w744055 h⟩

theorem w104423 [DecidableEq ρ] {s : w911996 v642603 ρ κ} (h : s.v225906 w142571.v818032) :
    (s.w809305 W.v644959).v225906 w142571.v818032 := ⟨fun i => W.w767385 (h.1 i), h.2⟩

theorem w969344 (s : w911996 v642603 ρ κ) (u : Matrix ρ κ' ℤ) (s' : w911996 v642603 ρ' κ') :
    (s.v108763 u s').w809305 W.v644959 = (s.w809305 W.v644959).v108763 u (s'.w809305 W.v644959) := by
  simp only [w911996.v108763, w911996.w809305, w911996.mk.injEq, true_and, and_true]
  funext i
  cases i <;> rfl

theorem w638790 (x x' : w142571 v642603) (ϑ : ℝ) :
    (w911996.v908891 x x' ϑ).w809305 W.v644959 = w911996.v908891 (W.v644959 x) (W.v644959 x') ϑ := by
  simp only [w911996.v908891, w911996.w809305, apply_ite W.v644959]

theorem w452047 (s : w911996 v642603 ρ κ) {ξ : ℝ} (hξ : 0 < ξ) :
    (s.v563462 ξ).w809305 W.v644959 = (s.w809305 W.v644959).v563462 ξ := by
  simp only [w911996.v563462, w911996.w809305, W.w596933 hξ]

theorem w321525 [DecidableEq ρ] [Fintype κ] {s : w911996 v642603 ρ κ} (hs : s.v225906 w142571.v818032)
    {g : Equiv.Perm (v257026 v642603)} (hg : w663204 g) : ∃ g', w663204 g' ∧
      (s.w809305 (w142571.move g)).w809305 W.v644959 = (s.w809305 W.v644959).w809305 (w142571.move g') := by
  obtain ⟨I, hI⟩ := hg
  obtain ⟨I', hI'⟩ := w142571.w181075 s.x hs.1
  obtain ⟨g', hg', e⟩ := W.w484661 (hI.mono (Finset.subset_union_left (s₂ := I')))
  refine ⟨g', hg', ?_⟩
  simp only [w911996.w809305, fun i => e _ ((hI' i).v426630 Finset.subset_union_right)]

theorem w664180 {s : w911996 v642603 ρ κ} {I I' : Finset v642603} {x' : w142571 v642603} (hs : s.w662836 I) (hx' : x'.w892331 I')
    (hd : Disjoint I I') :
    (s.w809305 fun x => x.add x').w809305 W.v644959 = (s.w809305 W.v644959).w809305 fun x => x.add (W.v644959 x') := by
  simp only [w911996.w809305, fun i => W.w869188 (hs i) hx' hd]
end w816265

section Valid
variable {ρ κ ρ' κ' : Type} [DecidableEq ρ] [DecidableEq ρ'] {Q : w142571 v642603 → Prop}

private theorem w772941 {s : w911996 v642603 ρ κ} {s' : w911996 v642603 ρ' κ'} (h : s.v225906 Q) (h' : s'.v225906 Q) :
    (s.v078602 s').v225906 Q := by
  refine ⟨fun i => by cases i; exacts [h.1 _, h'.1 _], fun j => ?_⟩
  rcases j with j | j
  · obtain ⟨i, hi⟩ := h.2 j
    exact ⟨.inl i, fun j' => by cases j' <;> simp [w911996.v078602, w911996.v108763, hi]⟩
  · obtain ⟨i, hi⟩ := h'.2 j
    exact ⟨.inr i, fun j' => by cases j' <;> simp [w911996.v078602, w911996.v108763, hi]⟩

private theorem w120854 {x : ρ → w142571 v642603} (hx : ∀ j, Q (x j)) (β : ρ → ℝ) : (w911996.v930599 x β).v225906 Q :=
  ⟨hx, fun j => ⟨j, fun _ => Matrix.one_apply⟩⟩
end Valid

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
    refine tendsto_nhds_unique ((lim.tendsto _ (w772941 hs hs')).congr fun i => ?_)
      ((lim.tendsto s hs).add (lim.tendsto s' hs'))
    rw [w911996.v078602, w816265.w969344]
    exact h.add _ _ ((W i).w104423 hs) ((W i).w104423 hs')
  diag x β hx := tendsto_nhds_unique
    ((lim.tendsto _ (w120854 hx β)).congr fun i => h.diag _ β fun j => (W i).w767385 (hx j)) tendsto_const_nhds
  mono s s' p p' q hs hs' e e' w573381 hq := lim.le hs' hs fun i =>
    h.mono _ _ p p' q ((W i).w104423 hs) ((W i).w104423 hs') e e' w573381 fun k k' hk =>
      ⟨congrArg (W i).v644959 (hq k k' hk).1, (hq k k' hk).2⟩
  w881442 s u s' hs hs' hb := lim.le (w772941 hs hs') hb fun i => by
    have valid := (W i).w104423 hb
    rw [w816265.w969344] at valid
    rw [w911996.v078602, w816265.w969344, w816265.w969344]
    exact h.w881442 _ u _ ((W i).w104423 hs) ((W i).w104423 hs') valid
  move s g hs hg := lim.eq ⟨fun k => (hs.1 k).move hg, hs.2⟩ hs fun i => by
    obtain ⟨g', hg', e⟩ := (W i).w321525 hs hg
    rw [e, h.move _ g' ((W i).w104423 hs) hg']
  context s A A' x' hs on hx' w937026 hd := lim.eq ⟨fun k => ⟨_, (on k).add w937026 hd⟩, hs.2⟩ hs fun i => by
    rw [(W i).w664180 on w937026 hd]
    exact h.context _ _ _ _ ((W i).w104423 hs) (fun k => (W i).w744055 (on k)) ((W i).w767385 hx')
      ((W i).w744055 w937026) ((W i).w436868 hd)
  raise s c hs := tendsto_nhds_unique
    ((lim.tendsto (s.w232864 fun k => s.β k + c) hs).congr fun i => h.raise _ c ((W i).w104423 hs))
    ((lim.tendsto s hs).add_const _)

theorem v563462 {Δ : ℕ → w473935 v642603} (h : w887255 w142571.v818032 f Δ) (s : w911996 v642603 ρ κ) {ξ : ℝ} (hξ : 0 < ξ)
    (hs : s.v225906 w142571.v818032) : f' (s.v563462 ξ) = ξ * f' s := by
  have valid : (s.v563462 ξ).v225906 w142571.v818032 := ⟨fun k => w982588.scale (hs.1 k) hξ, hs.2⟩
  refine tendsto_nhds_unique ((lim.tendsto _ valid).congr fun i => ?_) ((lim.tendsto s hs).const_mul ξ)
  rw [(W i).w452047 s hξ]
  exact h.scale _ ξ hξ ((W i).w104423 hs)

theorem v242335 {Δ : ℕ → w473935 v642603} (h : w887255 w142571.v818032 f Δ) (s : w911996 v642603 ρ κ) (hs : s.v225906 w142571.v818032) :
    ConvexOn ℝ Set.univ fun β => f' (s.w232864 β) := by
  refine ⟨convex_univ, fun β _ β' _ a b ha hb hab => ?_⟩
  exact le_of_tendsto_of_tendsto' (lim.tendsto (s.w232864 _) hs)
    (((lim.tendsto (s.w232864 β) hs).const_smul a).add ((lim.tendsto (s.w232864 β') hs).const_smul b))
    fun i => (h.convex _ ((W i).w104423 hs)).2 trivial trivial ha hb hab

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
  refine ⟨w083718 s.v (fun _ => (0 : P.M.F)) s.β + ∑ i, (s.x i).norm, fun W => ?_⟩
  have w994276 := w292165 P.rep.mass hs.2 (fun i => P.F (W.v644959 (s.x i))) (fun _ => 0) s.β
  have norm : ∀ i, dist (P.F (W.v644959 (s.x i))) 0 = (s.x i).norm := fun i =>
    (P.rep.w499633 w982588 P.model (W.w767385 (hs.1 i))).2.trans (W.w065311 (hs.1 i))
  rw [← P.rep.deg _ (W.w104423 hs), w694990]
  simp only [norm] at w994276
  exact sub_le_iff_le_add'.1 (le_of_abs_le w994276)

theorem w789234 {f : w473935 v642603} (hf : v354363 w142571.v818032 P.J f) {s : w911996 v642603 ρ κ}
    (hs : s.v225906 w142571.v818032) : ∃ C, ∀ W : w816265, |f (s.w809305 W.v644959)| ≤ C := by
  obtain ⟨C, hC⟩ := P.w429520 hs
  choose c hc using hs.2
  exact ⟨max |∑ j, s.β (c j)| |C|, fun W => abs_le_max_abs_abs (hf.w727006.w699726 _ c (W.w104423 hs) hc)
    ((hf.le _ (W.w104423 hs)).trans (hC W))⟩

theorem w295440 {f : w473935 v642603} (hf : v354363 w142571.v818032 P.J f) {I : Type*} (𝒰 : Ultrafilter I)
    (W : I → w816265) : w843695 𝒰 W f fun s => w973788 𝒰 fun i => f (s.w809305 (W i).v644959) where
  tendsto _ hs :=
    let ⟨_, hC⟩ := P.w789234 hf hs
    w329950 𝒰 (.of_forall fun i => hC (W i))
end w722610

end w357961
