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
  ⟨(Set.finite_singleton a).subset Set.range_const_subset, fun _ => .of_forall fun _ => rfl⟩

theorem map₂ (hf : w181190 f) (hg : w181190 g) (φ : α → β → γ) : w181190 fun t => φ (f t) (g t) :=
  ⟨(hf.finite.image2 φ hg.finite).subset
      (Set.range_subset_iff.2 fun t => Set.mem_image2_of_mem ⟨t, rfl⟩ ⟨t, rfl⟩),
    fun t => ((hf.left t).and (hg.left t)).mono fun s h => by rw [h.1, h.2]⟩

theorem map (hf : w181190 f) (φ : α → γ) : w181190 fun t => φ (f t) :=
  hf.map₂ (const ()) fun a _ => φ a

theorem v036057 (c : ℝ) : w181190 fun t : ℝ => t ≤ c := by
  refine ⟨Set.toFinite _, fun t => ?_⟩
  rcases le_or_gt t c with h | h
  · exact eventually_nhdsWithin_of_forall fun s hs => propext (iff_of_true (le_trans hs h) h)
  · exact eventually_nhdsWithin_of_eventually_nhds ((lt_mem_nhds h).mono fun s hs =>
      propext (iff_of_false (not_le.2 hs) (not_le.2 h)))

theorem v947633 {f' : ℝ → α} (hf : w181190 f) (hf' : w181190 f') (c : ℝ) : w181190 fun t => if t ≤ c then f t else f' t := by
  classical
  convert (v036057 c).map₂ (hf.map₂ hf' Prod.mk) fun b p => if b then p.1 else p.2

theorem comp (hf : w181190 f) {φ : ℝ → ℝ} (hc : Continuous φ) (hm : Monotone φ) : w181190 fun t => f (φ t) :=
  ⟨hf.finite.subset (Set.range_comp_subset_range φ f), fun t =>
    ((hc.continuousWithinAt.tendsto_nhdsWithin fun _ hs => hm hs :
      Tendsto φ (𝓝[≤] t) (𝓝[≤] (φ t))).eventually (hf.left (φ t)))⟩

theorem w291367 (hf : w181190 f) (t : ℝ) : ∃ ε > 0, ∀ s ∈ Set.Ioc (t - ε) t, f s = f t := by
  obtain ⟨l, hl, h⟩ := mem_nhdsLE_iff_exists_Ioc_subset.1 (hf.left t)
  exact ⟨t - l, sub_pos.2 hl, fun s hs => h (by rwa [sub_sub_cancel] at hs)⟩

end w181190

set_option linter.unusedSectionVars false
set_option warn.classDefReducibility false
variable {N : Type} [w855532 N] [DecidableEq N] {I I' : Finset N} {x x' : w142571 N} {Y Y' : ℝ → v973332 N}

theorem w222765 (h : x.w892331 I) : w181190 x :=
  ⟨h.finite, fun t => by
    obtain ⟨ε, hε, hs⟩ := h.left t
    exact mem_nhdsLE_iff_exists_Ioc_subset.2 ⟨t - ε, sub_lt_self t hε, hs⟩⟩

structure w314403 (I : Finset N) (Y : ℝ → v973332 N) : Prop where
  w321324 : w181190 Y
  mono : Monotone Y
  on : ∀ t, (Y t).w662836 I
  low : ∃ t, Y t ≤ w253013 I
  high : ∃ t, Y t = ⊤

def w090351 (I : Finset N) (Y : ℝ → v973332 N) : w142571 N := fun t => if t ≤ 0 then Y t ⊓ v187697 I else Y t

private theorem w495706 (h : w181190 Y) : w181190 (w090351 I Y) :=
  w181190.v947633 (h.map (· ⊓ v187697 I)) h 0

theorem w245513 (x : w142571 N) (I : Finset N) (t : ℝ) : (x.v377247 I t).w662836 I := le_sup_right

theorem w654479 (h : ∀ t, (Y t).w662836 I) : (w090351 I Y).v377247 I = Y := by
  funext t
  simp only [w142571.v377247, w090351]
  split_ifs
  exacts [w373396 (h t), sup_eq_left.2 (h t)]

theorem w021210 (h : x.w892331 I) : w090351 I (x.v377247 I) = x := by
  funext t
  simp only [w090351]
  split_ifs with ht
  exacts [(h.neg t ht).symm, sup_eq_left.2 (h.pos t (not_le.1 ht))]

theorem w023586 (h : x.w892331 I) : w314403 I (x.v377247 I) where
  w321324 := (w222765 h).map (· ⊔ w253013 I)
  mono _ _ hst := sup_le_sup_right (h.mono hst) _
  on := w245513 x I
  low := h.low.imp fun t ht => show x t ⊔ w253013 I ≤ w253013 I by rw [ht, bot_sup_eq]
  high := h.high.imp fun t ht => show x t ⊔ w253013 I = ⊤ by rw [ht, top_sup_eq]

theorem w314403.w366008 (h : w314403 I Y) : (w090351 I Y).w892331 I where
  mono s t hst := by
    simp only [w090351]
    split_ifs with hs ht ht
    exacts [inf_le_inf_right _ (h.mono hst), inf_le_left.trans (h.mono hst),
      absurd (hst.trans ht) hs, h.mono hst]
  finite := (w495706 h.w321324).finite
  left := (w495706 h.w321324).w291367
  low := h.low.elim fun t ht => ⟨min t 0, by
    simpa only [w090351, ite_eq_left (min_le_right t 0)] using
      w758129 ((h.mono (min_le_left t 0)).trans ht)⟩
  high := h.high.elim fun t ht => ⟨max t 1, by
    simpa only [w090351, ite_eq_right (not_le.2 (one_pos.trans_le (le_max_right t 1)))] using
      top_unique (ht.ge.trans (h.mono (le_max_left t 1)))⟩
  pos t ht := by simpa only [w090351, ite_eq_right (not_le.2 ht)] using h.on t
  neg t ht := by simp only [w654479 h.on, w090351, ite_eq_left ht]

theorem w314403.comp (h : w314403 I Y) {φ : ℝ → ℝ} (hc : Continuous φ) (hm : Monotone φ) (hs : φ.Surjective) :
    w314403 I fun t => Y (φ t) where
  w321324 := h.w321324.comp hc hm
  mono := h.mono.comp hm
  on t := h.on (φ t)
  low := hs.exists.1 h.low
  high := hs.exists.1 h.high

theorem w314403.v467638 (h : w314403 I Y) (h' : w314403 I' Y') : w314403 (I ∪ I') fun t => Y t ⊓ Y' t where
  w321324 := h.w321324.map₂ h'.w321324 (· ⊓ ·)
  mono _ _ hst := inf_le_inf (h.mono hst) (h'.mono hst)
  on t := w787083 (h.on t) (h'.on t)
  low := h.low.elim fun t ht => h'.low.elim fun t' ht' =>
    ⟨min t t', (inf_le_inf ((h.mono (min_le_left t t')).trans ht)
      ((h'.mono (min_le_right t t')).trans ht')).trans fun _ _ e =>
      w947243.2 fun n hn => (Finset.mem_union.1 hn).elim (w947243.1 e.1 n) (w947243.1 e.2 n)⟩
  high := h.high.elim fun t ht => h'.high.elim fun t' ht' => ⟨max t t', by
    rw [top_unique (ht.ge.trans (h.mono (le_max_left t t'))),
      top_unique (ht'.ge.trans (h'.mono (le_max_right t t'))), inf_top_eq]⟩

theorem w597445 {Z : v973332 N} (h : Z.w662836 I) (a b : ℝ) (hab : a ≤ b) :
    w314403 I fun t => if t ≤ a then w253013 I else if t ≤ b then Z else ⊤ where
  w321324 := (w181190.const _).v947633 ((w181190.const _).v947633 (w181190.const _) b) a
  mono s t hst := by
    dsimp only
    split_ifs <;> first | exact le_rfl | exact h | exact le_top | linarith
  on t := show w253013 I ≤ _ by split_ifs; exacts [le_rfl, h, le_top]
  low := ⟨a, by rw [ite_eq_left le_rfl]⟩
  high := ⟨b + 1, by rw [ite_eq_right (by linarith), ite_eq_right (by linarith)]⟩

theorem w753883 (Z : v973332 N) (I : Finset N) :
    F Z = w090351 I fun t => if t ≤ 0 then w253013 I else if t ≤ 1 then Z else ⊤ := by
  funext t
  simp only [w142571.F, w090351]
  split_ifs <;> first | rfl | exact w918819.symm

theorem w892503 (Z : v973332 N) (I : Finset N) :
    w747705 Z I = w090351 I fun t => if t ≤ -1 then w253013 I else if t ≤ 0 then Z else ⊤ := by
  funext t
  simp only [w142571.w747705, w090351]
  split_ifs <;> first | rfl | exact w918819.symm | linarith

theorem v456568 (ϱ : ℝ) (I : Finset N) (x : w142571 N) : x.lift ϱ I = w090351 I fun t => x.v377247 I (t - ϱ) :=
  rfl

theorem w412240 {ξ t : ℝ} (hξ : 0 < ξ) : t / ξ ≤ 0 ↔ t ≤ 0 := by
  rw [div_le_iff₀ hξ, zero_mul]

theorem w657641 {ξ : ℝ} (hξ : 0 < ξ) : (w090351 I Y).v563462 ξ = w090351 I fun t => Y (t / ξ) := by
  funext t
  simp only [w142571.v563462, w090351, w412240 hξ]

theorem w895854 (h : ∀ t, (Y t).w662836 I) (h' : ∀ t, (Y' t).w662836 I') (hd : Disjoint I I') :
    (w090351 I Y).add (w090351 I' Y') = w090351 (I ∪ I') fun t => Y t ⊓ Y' t := by
  funext t
  simp only [w142571.add, w090351]
  split_ifs
  exacts [w430595 (h t) (h' t) hd, rfl]

theorem w161201 {g : Equiv.Perm (v257026 N)} (h : (v187697 I).move g = v187697 I') :
    (w090351 I Y).move g = w090351 I' fun t => (Y t).move g := by
  funext t
  simp only [w142571.move, w090351]
  split_ifs
  exacts [by rw [← h]; exact (w627128 g).map_inf _ _, rfl]

theorem w314403.move (h : w314403 I Y) {g : Equiv.Perm (v257026 N)} (hg : (w253013 I).move g = w253013 I') :
    w314403 I' fun t => (Y t).move g where
  w321324 := h.w321324.map (v973332.move g)
  mono := (w312022 g).comp h.mono
  on t := show w253013 I' ≤ _ by rw [← hg]; exact w312022 g (h.on t)
  low := h.low.imp fun t ht => by rw [← hg]; exact w312022 g ht
  high := h.high.imp fun t ht => by rw [ht, w977452]

theorem v987777 (h : x.w892331 I) (h' : x'.w892331 I') (hd : Disjoint I I') :
    x.add x' = w090351 (I ∪ I') fun t => x.v377247 I t ⊓ x'.v377247 I' t :=
  by rw [← w895854 (w245513 x I) (w245513 x' I') hd, w021210 h, w021210 h']

theorem w876356 (h : x.w892331 I) (h' : x.w892331 I') : x.w892331 (I ∩ I') :=
  { h with
    pos := fun t ht => w133270 (h.pos t ht) (h'.pos t ht)
    neg := fun t ht => by
      have b {J} (w513829 : x.w892331 J) : w773527 J (x t) ∧ x t ≤ v187697 J := by
        rw [w513829.neg t ht]; exact ⟨w190002 (w245513 x J t), inf_le_right⟩
      exact ((b h).1.v003453 (b h').1).w479554 (w220362 (b h).2 (b h').2) }

end w357961.w253223
