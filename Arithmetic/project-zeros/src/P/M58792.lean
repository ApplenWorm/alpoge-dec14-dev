module
public import P.M53727

@[expose] public section

noncomputable section
namespace w357961.w561779

structure w891620 (g : Equiv.Perm (v257026 v642603)) (I B : Finset v642603) : Prop where
  w727026 : (w253013 I).move g = w253013 B
  w249021 : (v187697 I).move g = v187697 B

private theorem w947243 {I : Finset v642603} {ω ω' : v257026 v642603} : w253013 I ω ω' ↔ ∀ n ∈ I, ω n = ω' n :=
  ⟨fun h n hn => congrFun h ⟨n, hn⟩, fun h => funext fun n => h n n.2⟩

private theorem w741378 {I : Finset v642603} {ω ω' : v257026 v642603} : v187697 I ω ω' ↔ ∀ n ∉ I, ω n = ω' n :=
  ⟨fun h n hn => congrFun h ⟨n, hn⟩, fun h => funext fun n => h n n.2⟩

namespace w891620
variable {g g' : Equiv.Perm (v257026 v642603)} {I B B' : Finset v642603}

theorem mul (h' : w891620 g' B B') (h : w891620 g I B) : w891620 (g' * g) I B' :=
  ⟨by rw [v973332.move_mul, h.w727026, h'.w727026], by rw [v973332.move_mul, h.w249021, h'.w249021]⟩

theorem v308409 (h : w891620 g I B) : w891620 g⁻¹ B I :=
  ⟨by rw [← h.w727026, ← v973332.move_mul, inv_mul_cancel, v973332.w194015],
    by rw [← h.w249021, ← v973332.move_mul, inv_mul_cancel, v973332.w194015]⟩

theorem w366008 (h : w891620 g I B) {x : w142571 v642603} (hx : x.w892331 I) : (x.move g).w892331 B :=
  hx.move h.w727026 h.w249021

theorem w947950 (h : w891620 g I B) {ω ω' : v257026 v642603} :
    (∀ n ∈ B, g ω n = g ω' n) ↔ ∀ n ∈ I, ω n = ω' n := by
  rw [← w947243, ← w947243, ← h.w727026]
  show w253013 I (g.symm (g ω)) (g.symm (g ω')) ↔ _
  rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]
end w891620

private theorem w021775 {B : Finset v642603} {g g' : Equiv.Perm (v257026 v642603)}
    (h₁ : ∀ ω, w253013 B (g.symm ω) (g'.symm ω)) (h₂ : (v187697 B).move g = (v187697 B).move g')
    {x : w142571 v642603} (hx : x.w892331 B) : x.move g = x.move g' := by
  have key : ∀ Y : v973332 v642603, w253013 B ≤ Y → Y.move g = Y.move g' := fun Y hY => by
    ext a b
    show Y (g.symm a) (g.symm b) ↔ Y (g'.symm a) (g'.symm b)
    exact ⟨fun e => Y.trans (Y.symm (hY (h₁ a))) (Y.trans e (hY (h₁ b))),
      fun e => Y.trans (hY (h₁ a)) (Y.trans e (Y.symm (hY (h₁ b))))⟩
  funext t
  show v973332.move g (x t) = v973332.move g' (x t)
  by_cases ht : t ≤ 0
  · rw [hx.neg t ht, v973332.w005936, v973332.w005936, h₂, key (x.v377247 B t) le_sup_right]
  · exact key _ (hx.pos t (not_le.1 ht))

section Swap
variable {u : Equiv.Perm (v257026 v642603)} {B B' : Finset v642603}

private def w113406 (u : Equiv.Perm (v257026 v642603)) (B B' : Finset v642603) (ω : v257026 v642603) : v257026 v642603 :=
  fun n => if n ∈ B' then u ω n else if n ∈ B then u⁻¹ ω n else ω n

private theorem w196071 {n : v642603} (hn : n ∈ B') (ω : v257026 v642603) :
    w113406 u B B' ω n = u ω n := by simp [w113406, hn]

private theorem w183040 (hd : Disjoint B B') {n : v642603} (hn : n ∈ B) (ω : v257026 v642603) :
    w113406 u B B' ω n = u⁻¹ ω n := by simp [w113406, hn, Finset.disjoint_left.1 hd hn]

private theorem w245358 {n : v642603} (hn : n ∉ B) (hn' : n ∉ B') (ω : v257026 v642603) :
    w113406 u B B' ω n = ω n := by simp [w113406, hn, hn']

private theorem w256906 (hu : w891620 u B B') (hd : Disjoint B B') :
    Function.Involutive (w113406 u B B') := by
  intro ω
  funext n
  by_cases h' : n ∈ B'
  · rw [w196071 h', hu.w947950.2 (fun m hm => w183040 hd hm ω) n h',
      ← Equiv.Perm.mul_apply, mul_inv_cancel, Equiv.Perm.one_apply]
  · by_cases h : n ∈ B
    · rw [w183040 hd h, hu.v308409.w947950.2 (fun m hm => w196071 hm ω) n h,
        ← Equiv.Perm.mul_apply, inv_mul_cancel, Equiv.Perm.one_apply]
    · rw [w245358 h h', w245358 h h']

theorem w891620.w707871 (hu : w891620 u B B') (hd : Disjoint B B') :
    ∃ h, Renaming h (B ∪ B') ∧ ∀ x : w142571 v642603, x.w892331 B → x.move h = x.move u := by
  have hi := w256906 hu hd
  refine ⟨⟨w113406 u B B', w113406 u B B', hi, hi⟩, ⟨fun ω => ?_, fun ω ω' hω => ?_⟩,
    fun x hx => w021775 (fun ω => ?_) ?_ hx⟩
  · show v187697 (B ∪ B') (w113406 u B B' ω) ω
    refine w741378.2 fun n hn => ?_
    rw [Finset.mem_union, not_or] at hn
    exact w245358 hn.1 hn.2 ω
  · show w253013 (B ∪ B') (w113406 u B B' ω) (w113406 u B B' ω')
    have w399353 := w947243.1 hω
    refine w947243.2 fun n hn => ?_
    rcases Finset.mem_union.1 hn with hn | hn
    · rw [w183040 hd hn, w183040 hd hn]
      exact hu.v308409.w947950.2 (fun m hm => w399353 m (Finset.mem_union_right _ hm)) n hn
    · rw [w196071 hn, w196071 hn]
      exact hu.w947950.2 (fun m hm => w399353 m (Finset.mem_union_left _ hm)) n hn
  · exact w947243.2 fun n hn => w183040 hd hn ω
  · rw [hu.w249021]
    ext a b
    show v187697 B (w113406 u B B' a) (w113406 u B B' b) ↔ v187697 B' a b
    rw [w741378, w741378]
    constructor
    · intro h n hn
      by_cases hB : n ∈ B
      · refine hu.w947950.1 (fun m hm => ?_) n hB
        rw [← w196071 hm, ← w196071 hm]
        exact h m (Finset.disjoint_right.1 hd hm)
      · simpa only [w245358 hB hn] using h n hB
    · intro h n hn
      by_cases hB' : n ∈ B'
      · rw [w196071 hB', w196071 hB']
        exact hu.w947950.2 (fun m hm => h m (Finset.disjoint_left.1 hd hm)) n hB'
      · rw [w245358 hn hB', w245358 hn hB']
        exact h n hB'
end Swap

variable {A : Type} {s : Finset A} {u : A → Equiv.Perm (v257026 v642603)} {B B' : A → Finset v642603}

private theorem w017569 (hu : ∀ a ∈ s, w891620 (u a) (B a) (B' a))
    (hd : ∀ a ∈ s, Disjoint (B a) (B' a)) (hs : (s : Set A).PairwiseDisjoint fun a => B a ∪ B' a) :
    ∃ h, Renaming h (s.biUnion fun a => B a ∪ B' a) ∧
      ∀ a ∈ s, ∀ x : w142571 v642603, x.w892331 (B a) → x.move h = x.move (u a) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1, Renaming.v122109 _, by simp⟩
  | insert b s hb ih =>
    obtain ⟨h₁, hr₁, hm₁⟩ := ih (fun a ha => hu a (Finset.mem_insert_of_mem ha))
      (fun a ha => hd a (Finset.mem_insert_of_mem ha)) (hs.subset (by simp))
    obtain ⟨h₀, hr₀, hm₀⟩ := (hu b (Finset.mem_insert_self b s)).w707871
      (hd b (Finset.mem_insert_self b s))
    have hdis : Disjoint (B b ∪ B' b) (s.biUnion fun a => B a ∪ B' a) := by
      refine (Finset.disjoint_biUnion_right _ _ _).2 fun a ha =>
        hs (by simp) (by simp [ha]) fun e => hb (e ▸ ha)
    refine ⟨h₁ * h₀, ?_, fun a ha x hx => ?_⟩
    · rw [Finset.biUnion_insert]
      exact (hr₁.mono Finset.subset_union_right).mul (hr₀.mono Finset.subset_union_left)
    rw [w142571.move_mul]
    obtain rfl | ha := Finset.mem_insert.1 ha
    · rw [hm₀ x hx]
      exact ((hu a (Finset.mem_insert_self a s)).w366008 hx).w258253 hr₁
        (hdis.symm.mono_right Finset.subset_union_right)
    · rw [hx.w258253 hr₀ (hdis.mono_right
        (Finset.subset_union_left.trans (Finset.subset_biUnion_of_mem (fun a => B a ∪ B' a) ha))), hm₁ a ha x hx]

theorem w356576 (hu : ∀ a ∈ s, w891620 (u a) (B a) (B' a)) (hB : (s : Set A).PairwiseDisjoint B)
    (hB' : (s : Set A).PairwiseDisjoint B') :
    ∃ h, w663204 h ∧ ∀ a ∈ s, ∀ x : w142571 v642603, x.w892331 (B a) → x.move h = x.move (u a) := by
  classical
  obtain ⟨σ, hσ, -, w243059, hfix⟩ := w357961.v970255 (s.biUnion B) (s.biUnion B')
  obtain ⟨w, hw, -, w554065⟩ := w820164 σ (fun n => congrArg (· + 2) (hσ n)) _ hfix
  have hC : ∀ a ∈ s, (B a).image σ ⊆ (s.biUnion B).image σ := fun a ha =>
    Finset.image_subset_image (Finset.subset_biUnion_of_mem B ha)
  have hwc : ∀ a, w891620 w (B a) ((B a).image σ) := fun a => ⟨(w554065 _).1, (w554065 _).2⟩
  have w215328 : ∀ a ∈ s, ∀ b ∈ s, Disjoint ((B a).image σ) (B' b) := fun a ha b hb =>
    (w243059.mono (hC a ha) Finset.subset_union_left).mono_right (Finset.subset_biUnion_of_mem B' hb)
  obtain ⟨h₂, hr₂, hm₂⟩ := w017569 (u := fun a => u a * w⁻¹)
    (B := fun a => (B a).image σ) (B' := B') (fun a ha => (hu a ha).mul (hwc a).v308409)
    (fun a ha => w215328 a ha a ha) (fun a ha b hb hab => by
      refine Finset.disjoint_union_left.2 ⟨Finset.disjoint_union_right.2 ⟨?_, w215328 a ha b hb⟩,
        Finset.disjoint_union_right.2 ⟨(w215328 b hb a ha).symm, hB' ha hb hab⟩⟩
      exact (Finset.disjoint_image σ.injective).2 (hB ha hb hab))
  refine ⟨h₂ * w, w663204.mul ⟨_, hr₂⟩ ⟨_, hw⟩, fun a ha x hx => ?_⟩
  rw [w142571.move_mul, hm₂ a ha _ ((hwc a).w366008 hx), ← w142571.move_mul, inv_mul_cancel_right]

def w248916 (φ : w142571 v642603 → w142571 v642603) (I B : Finset v642603) : Prop :=
  ∃ g, w663204 g ∧ w891620 g I B ∧ ∀ x : w142571 v642603, x.w892331 I → φ x = x.move g

namespace w248916
variable {φ φ' : w142571 v642603 → w142571 v642603} {I B B' : Finset v642603} {x : w142571 v642603}

theorem w366008 (h : w248916 φ I B) (hx : x.w892331 I) : (φ x).w892331 B :=
  let ⟨_, _, hc, hφ⟩ := h
  hφ x hx ▸ hc.w366008 hx

theorem norm (h : w248916 φ I B) (hx : x.w892331 I) : (φ x).norm = x.norm :=
  let ⟨_, hg, _, hφ⟩ := h
  hφ x hx ▸ w142571.v818032.w381395 ⟨I, hx⟩ hg

theorem comp (h' : w248916 φ' B B') (h : w248916 φ I B) : w248916 (fun x => φ' (φ x)) I B' := by
  obtain ⟨g, hg, hc, hφ⟩ := h
  obtain ⟨g', hg', hc', hφ'⟩ := h'
  refine ⟨g' * g, hg'.mul hg, hc'.mul hc, fun x hx => ?_⟩
  show φ' (φ x) = _
  rw [hφ x hx, hφ' _ (hc.w366008 hx), w142571.move_mul]
end w248916

theorem w268868 (c : ℕ) (I : Finset v642603) : w248916 (w142571.v003468 c) I (I.image (v642603.v602423 c)) := by
  obtain ⟨g, h₁, h₂, h₃⟩ := w828516 c I
  exact ⟨g.1, g.2, ⟨h₁, h₂⟩, h₃⟩

theorem w621901 {m : ℕ} (c : w895936 m) (j : Fin m) (k : Fin (c.q j)) :
    w248916 (w142571.move (c.g j k).1) (c.I j) (c.I' j k) :=
  ⟨_, (c.g j k).2, ⟨c.w727026 j k, c.w249021 j k⟩, fun _ _ => rfl⟩

theorem w467031 {I : A → Finset v642603} {φ φ' : A → w142571 v642603 → w142571 v642603}
    (h : ∀ a ∈ s, w248916 (φ a) (I a) (B a)) (h' : ∀ a ∈ s, w248916 (φ' a) (I a) (B' a))
    (hB : (s : Set A).PairwiseDisjoint B) (hB' : (s : Set A).PairwiseDisjoint B') :
    ∃ g, w663204 g ∧ ∀ a ∈ s, ∀ x : w142571 v642603, x.w892331 (I a) → (φ a x).move g = φ' a x := by
  simp only [w248916] at h h'
  choose! g hg using h
  choose! g' hg' using h'
  obtain ⟨k, hk, w815056⟩ := w356576 (u := fun a => g' a * (g a)⁻¹)
    (fun a ha => (hg' a ha).2.1.mul (hg a ha).2.1.v308409) hB hB'
  refine ⟨k, hk, fun a ha x hx => ?_⟩
  rw [(hg a ha).2.2 x hx, w815056 a ha _ ((hg a ha).2.1.w366008 hx), ← w142571.move_mul, inv_mul_cancel_right, (hg' a ha).2.2 x hx]

end w357961.w561779
