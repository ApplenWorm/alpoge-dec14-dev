module

public import P.M32518

@[expose] public section

open Filter Topology
noncomputable section
namespace w357961.w253223
open w359708 w142571

structure w181190 {α : Type*} (f : ℝ → α) : Prop where
  finite : (Set.range f).Finite
  left : ∀ t, ∀ᶠ s in 𝓝[≤] t, f s = f t

namespace w181190
variable {α β γ : Type*} {f : ℝ → α} {g : ℝ → β}

theorem const (a : α) : w181190 fun _ : ℝ => a :=
  ⟨(Set.finite_singleton a).subset (by rintro _ ⟨_, rfl⟩; rfl), fun _ => .of_forall fun _ => rfl⟩

theorem map₂ (hf : w181190 f) (hg : w181190 g) (φ : α → β → γ) : w181190 fun t => φ (f t) (g t) where
  finite := (hf.finite.image2 φ hg.finite).subset (by
    rintro _ ⟨t, rfl⟩
    exact ⟨_, ⟨t, rfl⟩, _, ⟨t, rfl⟩, rfl⟩)
  left t := by
    filter_upwards [hf.left t, hg.left t] with s h₁ h₂
    rw [h₁, h₂]

theorem map (hf : w181190 f) (φ : α → γ) : w181190 fun t => φ (f t) := hf.map₂ hf fun a _ => φ a

theorem v036057 (c : ℝ) : w181190 fun t : ℝ => t ≤ c where
  finite := Set.toFinite _
  left t := by
    rcases le_or_gt t c with h | h
    · filter_upwards [self_mem_nhdsWithin] with s (hs : s ≤ t)
      exact propext (iff_of_true (hs.trans h) h)
    · filter_upwards [Ioc_mem_nhdsLE h] with s hs
      exact propext (iff_of_false hs.1.not_ge h.not_ge)

theorem v947633 {f' : ℝ → α} (hf : w181190 f) (hf' : w181190 f') (c : ℝ) : w181190 fun t => if t ≤ c then f t else f' t := by
  classical
  convert (v036057 c).map₂ (hf.map₂ hf' Prod.mk) fun p z => if p then z.1 else z.2

theorem comp (hf : w181190 f) {φ : ℝ → ℝ} (hc : Continuous φ) (hm : Monotone φ) : w181190 fun t => f (φ t) where
  finite := hf.finite.subset (Set.range_comp_subset_range φ f)
  left t :=
    have maps : Set.MapsTo φ (Set.Iic t) (Set.Iic (φ t)) := fun _ hs => hm hs
    (hc.continuousWithinAt.tendsto_nhdsWithin maps).eventually (hf.left (φ t))

theorem w291367 (hf : w181190 f) (t : ℝ) : ∃ ε > 0, ∀ s ∈ Set.Ioc (t - ε) t, f s = f t := by
  obtain ⟨l, hl, h⟩ := mem_nhdsLE_iff_exists_Ioc_subset.1 (hf.left t)
  exact ⟨t - l, sub_pos.2 hl, fun s hs => h (by simpa using hs)⟩

end w181190

set_option linter.unusedSectionVars false
set_option warn.classDefReducibility false
variable {N : Type} [w855532 N] [DecidableEq N] {I I' : Finset N} {x x' : w142571 N} {Y Y' : ℝ → v973332 N}

theorem w222765 (h : x.w892331 I) : w181190 x where
  finite := h.finite
  left t := by
    obtain ⟨ε, hε, h⟩ := h.left t
    filter_upwards [Ioc_mem_nhdsLE (sub_lt_self t hε)] with s hs using h s hs

structure w314403 (I : Finset N) (Y : ℝ → v973332 N) : Prop where
  w321324 : w181190 Y
  mono : Monotone Y
  on : ∀ t, (Y t).w662836 I
  low : ∃ t, Y t ≤ w253013 I
  high : ∃ t, Y t = ⊤

def w090351 (I : Finset N) (Y : ℝ → v973332 N) : w142571 N := fun t => if t ≤ 0 then Y t ⊓ v187697 I else Y t

theorem w245513 (x : w142571 N) (I : Finset N) (t : ℝ) : (x.v377247 I t).w662836 I := le_sup_right

theorem w654479 (h : ∀ t, (Y t).w662836 I) : (w090351 I Y).v377247 I = Y := by
  funext t
  rw [w142571.v377247, w090351]
  split_ifs
  exacts [w373396 (h t), sup_eq_left.2 (h t)]

theorem w021210 (h : x.w892331 I) : w090351 I (x.v377247 I) = x := by
  funext t
  rw [w090351]
  split_ifs with ht
  exacts [(h.neg t ht).symm, sup_eq_left.2 (h.pos t (not_le.1 ht))]

theorem w023586 (h : x.w892331 I) : w314403 I (x.v377247 I) where
  w321324 := (w222765 h).map (· ⊔ w253013 I)
  mono _ _ st := sup_le_sup_right (h.mono st) _
  on := w245513 x I
  low := h.low.imp fun t ht => by rw [w142571.v377247, ht, bot_sup_eq]
  high := h.high.imp fun t ht => by rw [w142571.v377247, ht, top_sup_eq]

theorem w314403.w366008 (h : w314403 I Y) : (w090351 I Y).w892331 I := by
  have w321324 : w181190 (w090351 I Y) := (h.w321324.map (· ⊓ v187697 I)).v947633 h.w321324 0
  refine ⟨fun s t st => ?_, w321324.finite, w321324.w291367, ?_, ?_, fun t ht => ?_, fun t ht => ?_⟩
  · rw [w090351, w090351]
    split_ifs with hs ht ht
    exacts [inf_le_inf_right _ (h.mono st), inf_le_left.trans (h.mono st), absurd (st.trans ht) hs, h.mono st]
  · obtain ⟨t, ht⟩ := h.low
    exact ⟨min t 0, (ite_eq_left (min_le_right _ _)).trans (w758129 ((h.mono (min_le_left _ _)).trans ht))⟩
  · obtain ⟨t, ht⟩ := h.high
    exact ⟨max t 1, (ite_eq_right (zero_lt_one.trans_le (le_max_right _ _)).not_ge).trans
      (top_le_iff.1 (ht.ge.trans (h.mono (le_max_left _ _))))⟩
  · rw [w090351, ite_eq_right ht.not_ge]
    exact h.on t
  · rw [w654479 h.on, w090351, ite_eq_left ht]

theorem w314403.comp (h : w314403 I Y) {φ : ℝ → ℝ} (hc : Continuous φ) (hm : Monotone φ) (hs : φ.Surjective) :
    w314403 I fun t => Y (φ t) :=
  ⟨h.w321324.comp hc hm, h.mono.comp hm, fun _ => h.on _, hs.exists.1 h.low, hs.exists.1 h.high⟩

theorem w314403.v467638 (h : w314403 I Y) (h' : w314403 I' Y') : w314403 (I ∪ I') fun t => Y t ⊓ Y' t where
  w321324 := h.w321324.map₂ h'.w321324 (· ⊓ ·)
  mono := h.mono.inf h'.mono
  on t := w787083 (h.on t) (h'.on t)
  low := by
    obtain ⟨t, ht⟩ := h.low
    obtain ⟨t', ht'⟩ := h'.low
    refine ⟨min t t', fun a b e => w947243.2 fun n hn => ?_⟩
    rcases Finset.mem_union.1 hn with hn | hn
    exacts [w947243.1 (ht (h.mono (min_le_left _ _) e.1)) n hn,
      w947243.1 (ht' (h'.mono (min_le_right _ _) e.2)) n hn]
  high := by
    obtain ⟨t, ht⟩ := h.high
    obtain ⟨t', ht'⟩ := h'.high
    exact ⟨max t t', top_le_iff.1 (le_inf (ht.ge.trans (h.mono (le_max_left _ _)))
      (ht'.ge.trans (h'.mono (le_max_right _ _))))⟩

theorem w597445 {Z : v973332 N} (h : Z.w662836 I) (a b : ℝ) (hab : a ≤ b) :
    w314403 I fun t => if t ≤ a then w253013 I else if t ≤ b then Z else ⊤ where
  w321324 := (w181190.const _).v947633 ((w181190.const _).v947633 (w181190.const _) b) a
  mono s t st := by
    dsimp only
    split_ifs <;> first | exact le_rfl | exact le_top | exact h | (exfalso; linarith)
  on t := by
    split_ifs
    exacts [le_rfl, h, le_top]
  low := ⟨a, (ite_eq_left le_rfl).le⟩
  high := ⟨b + 1, by rw [ite_eq_right (by linarith), ite_eq_right (by linarith)]⟩

theorem w753883 (Z : v973332 N) (I : Finset N) :
    F Z = w090351 I fun t => if t ≤ 0 then w253013 I else if t ≤ 1 then Z else ⊤ := by
  funext t
  rw [F, w090351]
  split_ifs
  exacts [w918819.symm, rfl, rfl]

theorem w892503 (Z : v973332 N) (I : Finset N) :
    w747705 Z I = w090351 I fun t => if t ≤ -1 then w253013 I else if t ≤ 0 then Z else ⊤ := by
  funext t
  rw [w747705, w090351]
  split_ifs
  exacts [w918819.symm, by exfalso; linarith, rfl, rfl]

theorem v456568 (ϱ : ℝ) (I : Finset N) (x : w142571 N) : x.lift ϱ I = w090351 I fun t => x.v377247 I (t - ϱ) := rfl

theorem w412240 {ξ t : ℝ} (hξ : 0 < ξ) : t / ξ ≤ 0 ↔ t ≤ 0 := by rw [div_le_iff₀ hξ, zero_mul]

theorem w657641 {ξ : ℝ} (hξ : 0 < ξ) : (w090351 I Y).v563462 ξ = w090351 I fun t => Y (t / ξ) := by
  funext t
  simp only [v563462, w090351, w412240 hξ]

theorem w895854 (h : ∀ t, (Y t).w662836 I) (h' : ∀ t, (Y' t).w662836 I') (hd : Disjoint I I') :
    (w090351 I Y).add (w090351 I' Y') = w090351 (I ∪ I') fun t => Y t ⊓ Y' t := by
  funext t
  simp only [add, w090351]
  split_ifs
  exacts [w430595 (h t) (h' t) hd, rfl]

theorem w161201 {g : Equiv.Perm (v257026 N)} (h : (v187697 I).move g = v187697 I') :
    (w090351 I Y).move g = w090351 I' fun t => (Y t).move g := by
  funext t
  simp only [w142571.move, w090351]
  split_ifs
  exacts [by rw [v973332.w005936, h], rfl]

theorem w314403.move (h : w314403 I Y) {g : Equiv.Perm (v257026 N)} (hg : (w253013 I).move g = w253013 I') :
    w314403 I' fun t => (Y t).move g where
  w321324 := h.w321324.map _
  mono := (w312022 g).comp h.mono
  on t := hg.ge.trans (w312022 g (h.on t))
  low := h.low.imp fun _ ht => (w312022 g ht).trans hg.le
  high := h.high.imp fun _ ht => by rw [ht, w977452]

theorem v987777 (h : x.w892331 I) (h' : x'.w892331 I') (hd : Disjoint I I') :
    x.add x' = w090351 (I ∪ I') fun t => x.v377247 I t ⊓ x'.v377247 I' t := by
  rw [← w895854 (w245513 x I) (w245513 x' I') hd, w021210 h, w021210 h']

theorem w876356 (h : x.w892331 I) (h' : x.w892331 I') : x.w892331 (I ∩ I') := by
  refine ⟨h.mono, h.finite, h.left, h.low, h.high, fun t ht => w133270 (h.pos t ht) (h'.pos t ht), fun t ht => ?_⟩
  have w171420 : ∀ {J}, x.w892331 J → w773527 J (x t) := fun w513829 => w513829.neg t ht ▸ w190002 (w245513 x _ t)
  exact ((w171420 h).v003453 (w171420 h')).w479554
    (w220362 ((h.neg t ht).le.trans inf_le_right) ((h'.neg t ht).le.trans inf_le_right))

end w357961.w253223
