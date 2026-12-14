module

public import P.M53727

@[expose] public section

noncomputable section
namespace w357961.w561779

private theorem w947243 {I : Finset v642603} {ω ω' : v257026 v642603} : w253013 I ω ω' ↔ ∀ n ∈ I, ω n = ω' n :=
  funext_iff.trans Subtype.forall

private theorem w741378 {I : Finset v642603} {ω ω' : v257026 v642603} : v187697 I ω ω' ↔ ∀ n ∉ I, ω n = ω' n :=
  funext_iff.trans Subtype.forall

structure w891620 (g : Equiv.Perm (v257026 v642603)) (I B : Finset v642603) : Prop where
  w727026 : (w253013 I).move g = w253013 B
  w249021 : (v187697 I).move g = v187697 B

namespace w891620
variable {g g' : Equiv.Perm (v257026 v642603)} {I B B' : Finset v642603}

theorem mul (h' : w891620 g' B B') (h : w891620 g I B) : w891620 (g' * g) I B' :=
  ⟨by rw [v973332.move_mul, h.w727026, h'.w727026], by rw [v973332.move_mul, h.w249021, h'.w249021]⟩

theorem v308409 (h : w891620 g I B) : w891620 g⁻¹ B I :=
  ⟨by rw [← h.w727026, ← v973332.move_mul, inv_mul_cancel, v973332.w194015],
    by rw [← h.w249021, ← v973332.move_mul, inv_mul_cancel, v973332.w194015]⟩

theorem w366008 (h : w891620 g I B) {x : w142571 v642603} (hx : x.w892331 I) : (x.move g).w892331 B := hx.move h.w727026 h.w249021

theorem w947950 (h : w891620 g I B) {ω ω' : v257026 v642603} :
    (∀ n ∈ B, g ω n = g ω' n) ↔ ∀ n ∈ I, ω n = ω' n := by
  rw [← w947243, ← w947243, ← h.w727026]
  change w253013 I (g.symm (g ω)) (g.symm (g ω')) ↔ _
  rw [g.symm_apply_apply, g.symm_apply_apply]
end w891620

section Swap
variable {u : Equiv.Perm (v257026 v642603)} {B B' : Finset v642603}

private def w113406 (u : Equiv.Perm (v257026 v642603)) (B B' : Finset v642603) (ω : v257026 v642603) : v257026 v642603 :=
  fun n => if n ∈ B' then u ω n else if n ∈ B then u⁻¹ ω n else ω n

private theorem w196071 {n : v642603} (hn : n ∈ B') (ω : v257026 v642603) : w113406 u B B' ω n = u ω n :=
  ite_eq_left hn

private theorem w183040 (hd : Disjoint B B') {n : v642603} (hn : n ∈ B) (ω : v257026 v642603) :
    w113406 u B B' ω n = u⁻¹ ω n := by
  rw [w113406, ite_eq_right (Finset.disjoint_left.1 hd hn), ite_eq_left hn]

private theorem w245358 {n : v642603} (hn : n ∉ B) (hn' : n ∉ B') (ω : v257026 v642603) :
    w113406 u B B' ω n = ω n := by
  rw [w113406, ite_eq_right hn', ite_eq_right hn]

private theorem w256906 (hu : w891620 u B B') (hd : Disjoint B B') :
    Function.Involutive (w113406 u B B') := fun ω => funext fun n => by
  by_cases hn' : n ∈ B'
  · rw [w196071 hn', hu.w947950.2 (fun m hm => w183040 hd hm ω) n hn']
    simp
  by_cases hn : n ∈ B
  · rw [w183040 hd hn, hu.v308409.w947950.2 (fun m hm => w196071 hm ω) n hn]
    simp
  · rw [w245358 hn hn', w245358 hn hn']

theorem w891620.w707871 (hu : w891620 u B B') (hd : Disjoint B B') :
    ∃ h, Renaming h (B ∪ B') ∧ ∀ x : w142571 v642603, x.w892331 B → x.move h = x.move u := by
  have inv := w256906 hu hd
  have on : ∀ Y : v973332 v642603, Y.w662836 B → Y.move inv.toPerm = Y.move u := fun Y hY => by
    have w305471 : ∀ ω, Y (w113406 u B B' ω) (u⁻¹ ω) := fun ω => hY (w947243.2 fun n hn => w183040 hd hn ω)
    ext ω ω'
    exact ⟨fun e => Y.trans' (Y.symm' (w305471 ω)) (Y.trans' e (w305471 ω')),
      fun e => Y.trans' (w305471 ω) (Y.trans' e (Y.symm' (w305471 ω')))⟩
  have away : (v187697 B).move inv.toPerm = v187697 B' := by
    ext ω ω'
    change v187697 B (w113406 u B B' ω) (w113406 u B B' ω') ↔ _
    rw [w741378, w741378]
    refine ⟨fun e n hn' => ?_, fun e n hn => ?_⟩
    · by_cases hn : n ∈ B
      · refine hu.w947950.1 (fun m hm => ?_) n hn
        simpa only [w196071 hm] using e m (Finset.disjoint_right.1 hd hm)
      · simpa only [w245358 hn hn'] using e n hn
    · by_cases hn' : n ∈ B'
      · rw [w196071 hn', w196071 hn']
        exact hu.w947950.2 (fun m hm => e m (Finset.disjoint_left.1 hd hm)) n hn'
      · rw [w245358 hn hn', w245358 hn hn', e n hn']
  refine ⟨inv.toPerm, ⟨fun ω => w741378.2 fun n hn => ?_, fun ω ω' e => w947243.2 fun n hn => ?_⟩, fun x hx => ?_⟩
  · rw [Finset.notMem_union] at hn
    exact w245358 hn.1 hn.2 ω
  · rw [w947243] at e
    change w113406 u B B' ω n = w113406 u B B' ω' n
    rcases Finset.mem_union.1 hn with hn | hn
    · rw [w183040 hd hn, w183040 hd hn]
      exact hu.v308409.w947950.2 (fun m hm => e m (Finset.mem_union_right _ hm)) n hn
    · rw [w196071 hn, w196071 hn]
      exact hu.w947950.2 (fun m hm => e m (Finset.mem_union_left _ hm)) n hn
  · funext t
    rcases le_or_gt t 0 with ht | ht
    · rw [w142571.move, w142571.move, hx.neg t ht, v973332.w005936, v973332.w005936, away, hu.w249021,
        on (x.v377247 B t) le_sup_right]
    · exact on _ (hx.pos t ht)
end Swap

variable {A : Type} {s : Finset A} {u : A → Equiv.Perm (v257026 v642603)} {B B' : A → Finset v642603}

private theorem w077191 (hu : ∀ a ∈ s, w891620 (u a) (B a) (B' a))
    (hd : ∀ a ∈ s, Disjoint (B a) (B' a)) (hs : (s : Set A).PairwiseDisjoint fun a => B a ∪ B' a) :
    ∃ h, Renaming h (s.biUnion fun a => B a ∪ B' a) ∧
      ∀ a ∈ s, ∀ x : w142571 v642603, x.w892331 (B a) → x.move h = x.move (u a) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1, Renaming.v122109 _, by simp⟩
  | insert a s ha ih =>
    obtain ⟨h, w876644, e⟩ := ih (fun b hb => hu b (Finset.mem_insert_of_mem hb))
      (fun b hb => hd b (Finset.mem_insert_of_mem hb)) (hs.subset (by simp))
    obtain ⟨h₀, w554936, e₀⟩ := (hu a (Finset.mem_insert_self _ _)).w707871 (hd a (Finset.mem_insert_self _ _))
    have w560302 : ∀ b ∈ s, Disjoint (B a ∪ B' a) (B b ∪ B' b) := fun b hb =>
      hs (by simp) (by simp [hb]) fun eq => ha (eq ▸ hb)
    rw [Finset.biUnion_insert]
    refine ⟨h₀ * h, (w554936.mono Finset.subset_union_left).mul (w876644.mono Finset.subset_union_right), fun b hb x hx => ?_⟩
    rw [w142571.move_mul]
    rcases Finset.mem_insert.1 hb with rfl | hb'
    · rw [hx.w258253 w876644, e₀ x hx]
      exact (Finset.disjoint_biUnion_left _ _ _).2 fun c hc => (w560302 c hc).symm.mono_right Finset.subset_union_left
    · rw [e b hb' x hx]
      exact ((hu b hb).w366008 hx).w258253 w554936 ((w560302 b hb').mono_right Finset.subset_union_right)

theorem w356576 (hu : ∀ a ∈ s, w891620 (u a) (B a) (B' a)) (hB : (s : Set A).PairwiseDisjoint B)
    (hB' : (s : Set A).PairwiseDisjoint B') :
    ∃ h, w663204 h ∧ ∀ a ∈ s, ∀ x : w142571 v642603, x.w892331 (B a) → x.move h = x.move (u a) := by
  obtain ⟨σ, size, -, w215328, fix⟩ := v970255 (s.biUnion B') (s.biUnion B)
  obtain ⟨τ, w876644, -, carry⟩ := w820164 σ (fun n => congrArg (· + 2) (size n)) _ fix
  have w560302 : ∀ a ∈ s, ∀ b ∈ s, Disjoint (B a) ((B' b).image σ) := fun a ha b hb =>
    w215328.symm.mono ((Finset.subset_biUnion_of_mem B ha).trans Finset.subset_union_left)
      (Finset.image_subset_image (Finset.subset_biUnion_of_mem B' hb))
  obtain ⟨h, w713157, e⟩ := w077191 (u := fun a => τ * u a) (B' := fun a => (B' a).image σ)
    (fun a ha => w891620.mul ⟨(carry _).1, (carry _).2⟩ (hu a ha)) (fun a ha => w560302 a ha a ha)
    fun a ha b hb ne => Finset.disjoint_union_left.2
      ⟨Finset.disjoint_union_right.2 ⟨hB ha hb ne, w560302 a ha b hb⟩, Finset.disjoint_union_right.2
        ⟨(w560302 b hb a ha).symm, (Finset.disjoint_image σ.injective).2 (hB' ha hb ne)⟩⟩
  refine ⟨τ⁻¹ * h, w663204.mul ⟨_, w876644.v308409⟩ ⟨_, w713157⟩, fun a ha x hx => ?_⟩
  rw [w142571.move_mul, e a ha x hx, ← w142571.move_mul, inv_mul_cancel_left]

def w248916 (φ : w142571 v642603 → w142571 v642603) (I B : Finset v642603) : Prop :=
  ∃ g, w663204 g ∧ w891620 g I B ∧ ∀ x : w142571 v642603, x.w892331 I → φ x = x.move g

namespace w248916
variable {φ φ' : w142571 v642603 → w142571 v642603} {I B B' : Finset v642603} {x : w142571 v642603}

theorem w366008 (h : w248916 φ I B) (hx : x.w892331 I) : (φ x).w892331 B :=
  let ⟨_, _, carry, e⟩ := h
  e x hx ▸ carry.w366008 hx

theorem norm (h : w248916 φ I B) (hx : x.w892331 I) : (φ x).norm = x.norm :=
  let ⟨_, w876644, _, e⟩ := h
  e x hx ▸ w142571.v818032.w381395 ⟨I, hx⟩ w876644

theorem comp (h' : w248916 φ' B B') (h : w248916 φ I B) : w248916 (fun x => φ' (φ x)) I B' :=
  let ⟨g, w876644, carry, e⟩ := h
  let ⟨g', w003400, w476315, e'⟩ := h'
  ⟨g' * g, w003400.mul w876644, w476315.mul carry, fun x hx => by
    rw [w142571.move_mul, ← e x hx, ← e' _ (h.w366008 hx)]⟩
end w248916

theorem w268868 (c : ℕ) (I : Finset v642603) : w248916 (w142571.v003468 c) I (I.image (v642603.v602423 c)) :=
  let ⟨g, w253013, off, e⟩ := w828516 c I
  ⟨g.1, g.2, ⟨w253013, off⟩, e⟩

theorem w621901 {m : ℕ} (c : w895936 m) (j : Fin m) (k : Fin (c.q j)) :
    w248916 (w142571.move (c.g j k).1) (c.I j) (c.I' j k) :=
  ⟨_, (c.g j k).2, ⟨c.w727026 j k, c.w249021 j k⟩, fun _ _ => rfl⟩

theorem w467031 {I : A → Finset v642603} {φ φ' : A → w142571 v642603 → w142571 v642603}
    (h : ∀ a ∈ s, w248916 (φ a) (I a) (B a)) (h' : ∀ a ∈ s, w248916 (φ' a) (I a) (B' a))
    (hB : (s : Set A).PairwiseDisjoint B) (hB' : (s : Set A).PairwiseDisjoint B') :
    ∃ g, w663204 g ∧ ∀ a ∈ s, ∀ x : w142571 v642603, x.w892331 (I a) → (φ a x).move g = φ' a x := by
  choose! g _ carry e using h
  choose! g' _ w476315 e' using h'
  obtain ⟨r, w876644, hr⟩ := w356576 (u := fun a => g' a * (g a)⁻¹)
    (fun a ha => (w476315 a ha).mul (carry a ha).v308409) hB hB'
  refine ⟨r, w876644, fun a ha x hx => ?_⟩
  rw [e a ha x hx, hr a ha _ ((carry a ha).w366008 hx), ← w142571.move_mul, inv_mul_cancel_right, e' a ha x hx]

end w357961.w561779
