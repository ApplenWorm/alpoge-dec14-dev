module

public import P.M84759
public import P.M36728

@[expose] public section

open Finset Filter Topology
open scoped NNReal
noncomputable section
namespace w357961.v174784.w765066

variable {I I' J : Finset w656522} {ι κ : Type} [Fintype ι] [Fintype κ] {F : Flat}

def val (F : Flat) (I : Finset w656522) (b : κ → Tag (w142571 w656522)) (a : ι → Tag (w142571 w656522)) (m : Matrix κ ι ℚ)
    (j : ℕ) : ℝ :=
  (w482381 1 (fun k => (w928243 I j (b k).c).up (-(b k).h)) (fun i => (w928243 I j (a i).c).up (a i).h) m).ex F 1

theorem w237824 : (v706521 : Filter ℕ) ≤ atTop := Nat.hyperfilter_le_atTop

private theorem w884026 {A B : Type} (e : v879065 A) (f : v879065 B) (c : ℝ) : (e.mul f).up c = (e.up c).mul f := by
  simp only [v879065.mul, v879065.up]
  congr 1
  ring

private theorem w269494 {u v : ℝ} (h : ∀ η > (1 : ℝ), u ≤ η * v) : u ≤ v := by
  have : Tendsto (fun η : ℝ => η * v) (𝓝[>] 1) (𝓝 (1 * v)) :=
    (tendsto_id.mul_const v).mono_left nhdsWithin_le_nhds
  rw [one_mul] at this
  exact ge_of_tendsto this (eventually_nhdsWithin_of_forall h)

private theorem w651317 (I' : Finset w656522) {b : κ → Tag (w142571 w656522)} {a : ι → Tag (w142571 w656522)}
    {m : Matrix κ ι ℚ} {v : ℝ} (h : Tendsto (val F I b a m) v706521 (𝓝 v)) :
    Tendsto (fun j => (w482381 1 (fun k : κ × Unit => ((w928243 I j (b k.1).c).mul (w928243 I' j .v665726)).up (-(b k.1).h))
      (fun i : ι × Unit => ((w928243 I j (a i.1).c).mul (w928243 I' j .v665726)).up (a i.1).h)
      (Matrix.kroneckerMap (· * ·) m (1 : Matrix Unit Unit ℚ))).ex F 1) v706521 (𝓝 v) := by
  let R : ℕ → ℝ := fun j => ∑ k, (w928243 I j (b k).c).w570589 + ∑ i, (w928243 I j (a i).c).w570589
  have hR : Tendsto R atTop (𝓝 0) := by
    simpa using (tendsto_finsetSum univ fun k _ => w957591 I (b k).c).add
      (tendsto_finsetSum univ fun i _ => w957591 I (a i).c)
  have w974735 := h.mul ((((hR.mono_left w237824).const_mul 7).mul_const
    (Real.log (Fintype.card (ι × Unit)) + Real.log (Fintype.card (κ × Unit)))).div_const 1).rexp
  simp only [mul_zero, zero_mul, zero_div, Real.exp_zero, mul_one v] at w974735
  have key : ∀ᶠ j in (v706521 : Filter ℕ), max #I #I' ≤ j := (eventually_ge_atTop _).filter_mono w237824
  have both : ∀ᶠ j in (v706521 : Filter ℕ), _ := key.mono fun j hj => by
    have := w731238.v221347 (max_le_iff.1 hj).1
    have := w731238.v221347 (max_le_iff.1 hj).2
    have hb : 0 ≤ ∑ k, (w928243 I j (b k).c).w570589 := sum_nonneg fun _ _ => v879065.w806102 _
    have ha : 0 ≤ ∑ i, (w928243 I j (a i).c).w570589 := sum_nonneg fun _ _ => v879065.w806102 _
    have hp : (v879065.v425603 (w731238 I' j)).w570589 ≤ R j := (w551072 _).trans_le (add_nonneg hb ha)
    have H := w873096 F (s := 1) (R := R j) one_pos (fun k => (w928243 I j (b k).c).up (-(b k).h))
      (fun i => (w928243 I j (a i).c).up (a i).h) m (fun _ : Unit => v879065.v425603 (w731238 I' j))
      (fun _ : Unit => v879065.v425603 _) 1 (add_nonneg hb ha)
      (fun k => (single_le_sum (f := fun k => (w928243 I j (b k).c).w570589) (fun _ _ => v879065.w806102 _)
        (mem_univ k)).trans (le_add_of_nonneg_right ha))
      (fun i => (single_le_sum (f := fun i => (w928243 I j (a i).c).w570589) (fun _ _ => v879065.w806102 _)
        (mem_univ i)).trans (le_add_of_nonneg_left hb)) (fun _ => hp) fun _ => hp
    simp only [w483122, w465424 F zero_le_one, mul_one] at H
    exact H
  simp only [w884026]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h w974735 (both.mono fun j hj => hj.1.trans ?_)
    (both.mono fun j hj => le_trans ?_ (hj.2.trans_eq (by simp only [val, Fintype.card_prod])))
  · exact w930260.w671985.w222813 F (w590455 (fun _ => (v879065.w671985.v419109 _).mul w328008.2)
      (fun _ => (v879065.w671985.v419109 _).mul w328008.2) _) one_pos
  · exact w930260.w671985.w222813 F (w590455 (fun _ => (v879065.w671985.v419109 _).mul w328008.1)
      (fun _ => (v879065.w671985.v419109 _).mul w328008.1) _) one_pos

private theorem w627405 (hd : Disjoint I I') {b : κ → Tag (w142571 w656522)} {a : ι → Tag (w142571 w656522)}
    {m : Matrix κ ι ℚ} (hb : ∀ k, w338030 I (b k).c) (ha : ∀ i, w338030 I (a i).c) {v v' : ℝ}
    (h : Tendsto (val F I b a m) v706521 (𝓝 v))
    (h' : Tendsto (val F (I ∪ I') (fun k : κ × Unit => b k.1) (fun i : ι × Unit => a i.1)
      (Matrix.kroneckerMap (· * ·) m (1 : Matrix Unit Unit ℚ))) v706521 (𝓝 v')) : v' = v := by
  have hQ := w651317 I' h
  have cover := fun η (hη : 1 < η) => (w111686 F hd (fun k : κ × Unit => ⟨((b k.1).c, .v665726), (b k.1).h⟩)
    (fun i : ι × Unit => ⟨((a i.1).c, .v665726), (a i.1).h⟩) (Matrix.kroneckerMap (· * ·) m (1 : Matrix Unit Unit ℚ))
    (fun k => ⟨hb k.1, w356567 I'⟩) (fun i => ⟨ha i.1, w356567 I'⟩) hη).filter_mono w237824
  simp only [(w020905 _).1] at cover
  exact le_antisymm
    (w269494 fun η hη => le_of_tendsto_of_tendsto h' (hQ.const_mul η) ((cover η hη).mono fun _ H => H.1))
    (w269494 fun η hη => le_of_tendsto_of_tendsto hQ (h'.const_mul η) ((cover η hη).mono fun _ H => H.2))

set_option warn.classDefReducibility false in
open Classical in
def w190449 (I : Finset w656522) (x : w142571 w656522) : w142571 w656522 := if w338030 I x then x else .v665726

theorem w067217 (I : Finset w656522) (x : w142571 w656522) : w338030 I (w190449 I x) := by
  unfold w190449
  split_ifs with h
  exacts [h, w356567 I]

theorem w439363 {x : w142571 w656522} (h : w338030 I x) : w190449 I x = x := by classical exact ite_eq_left h

structure w184823 (F : Flat) (I : Finset w656522) (r : w879198 (w142571 w656522) (w142571 w656522)) : Prop where
  lim : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (b : κ → Tag (w142571 w656522)) (a : ι → Tag (w142571 w656522))
    (m : Matrix κ ι ℚ), Tendsto (val F I (Tag.map (w190449 I) ∘ b) (Tag.map (w190449 I) ∘ a) m) v706521 (𝓝 (r.N b a m))

theorem w500200 (F : Flat) (I : Finset w656522) : ∃ r, w184823 F I r ∧ r.w633124 := by
  have hs : w023300 (v706521 : Filter ℕ) fun c j => w928243 I j (w190449 I c) := fun c =>
    (w957591 I _).mono_left w237824
  obtain ⟨r, hr, hr'⟩ := w564593 F v706521 one_pos _ _ hs hs fun c k =>
    (w024411 F (w067217 I c) (w067217 I k) one_pos).imp fun _ h => h.filter_mono w237824
  refine ⟨r, ⟨fun b a m => ?_⟩, hr'⟩
  have := hr b a m
  simp only [one_mul] at this
  exact this

omit [Fintype ι] in
private theorem w077129 {a : ι → Tag (w142571 w656522)} (ha : ∀ i, w338030 I (a i).c) : Tag.map (w190449 I) ∘ a = a :=
  funext fun i => Tag.ext (w439363 (ha i)) rfl

theorem w184823.v840176 {r} (h : w184823 F I r) {b : κ → Tag (w142571 w656522)} {a : ι → Tag (w142571 w656522)}
    (hb : ∀ k, w338030 I (b k).c) (ha : ∀ i, w338030 I (a i).c) (m : Matrix κ ι ℚ) :
    Tendsto (val F I b a m) v706521 (𝓝 (r.N b a m)) := by
  have := h.lim b a m
  rwa [w077129 hb, w077129 ha] at this

theorem w184823.w503430 {r} (h : w184823 F J r) (w513829 : I ⊆ J) {b : κ → Tag (w142571 w656522)}
    {a : ι → Tag (w142571 w656522)} (hb : ∀ k, w338030 I (b k).c) (ha : ∀ i, w338030 I (a i).c) (m : Matrix κ ι ℚ) :
    Tendsto (val F I b a m) v706521 (𝓝 (r.N b a m)) := by
  obtain ⟨r', hr', -⟩ := w500200 F I
  obtain ⟨I', hd, rfl⟩ : ∃ I', Disjoint I I' ∧ I ∪ I' = J := ⟨J \ I, disjoint_sdiff, union_sdiff_of_subset w513829⟩
  have hm : Matrix.kroneckerMap (· * ·) m (1 : Matrix Unit Unit ℚ) =
      m.submatrix (Equiv.prodPUnit κ) (Equiv.prodPUnit ι) := by
    ext k i
    simp
  have H := h.v840176 (b := fun k : κ × Unit => b k.1) (a := fun i : ι × Unit => a i.1)
    (fun k => (hb k.1).mono w513829) (fun i => (ha i.1).mono w513829) (Matrix.kroneckerMap (· * ·) m (1 : Matrix Unit Unit ℚ))
  have H' : r.N (fun k : κ × Unit => b k.1) (fun i : ι × Unit => a i.1)
      (Matrix.kroneckerMap (· * ·) m (1 : Matrix Unit Unit ℚ)) = r.N b a m :=
    hm ▸ r.v182645 b a m (Equiv.prodPUnit ι) (Equiv.prodPUnit κ)
  rw [← H', w627405 hd hb ha (hr'.v840176 hb ha m) H]
  exact hr'.v840176 hb ha m

private theorem w687703 (x : w142571 w656522) : ∃ I x', w338030 I x' ∧ ∀ J, I ⊆ J → w190449 J x = x' := by
  by_cases h : ∃ I, w338030 I x
  · obtain ⟨I, h⟩ := h
    exact ⟨I, x, h, fun J w513829 => w439363 (h.mono w513829)⟩
  · classical
    exact ⟨∅, .v665726, w356567 _, fun J _ => ite_eq_right fun H => h ⟨J, H⟩⟩

private theorem v959242 {r : Finset w656522 → w879198 (w142571 w656522) (w142571 w656522)} (h : ∀ J, w184823 F J (r J))
    (b : κ → Tag (w142571 w656522)) (a : ι → Tag (w142571 w656522)) (m : Matrix κ ι ℚ) :
    ∃ v, ∀ᶠ J in atTop, (r J).N b a m = v := by
  choose w245446 w698452 hb hb' using fun k => w687703 (b k).c
  choose Ia xa ha ha' using fun i => w687703 (a i).c
  let I := univ.biUnion w245446 ∪ univ.biUnion Ia
  have w582664 : ∀ k, w245446 k ⊆ I := fun k => (subset_biUnion_of_mem w245446 (mem_univ k)).trans subset_union_left
  have w537118 : ∀ i, Ia i ⊆ I := fun i => (subset_biUnion_of_mem Ia (mem_univ i)).trans subset_union_right
  let b' : κ → Tag (w142571 w656522) := fun k => ⟨w698452 k, (b k).h⟩
  let a' : ι → Tag (w142571 w656522) := fun i => ⟨xa i, (a i).h⟩
  have pb : ∀ k, w338030 I (b' k).c := fun k => (hb k).mono (w582664 k)
  have pa : ∀ i, w338030 I (a' i).c := fun i => (ha i).mono (w537118 i)
  refine ⟨(r I).N b' a' m, (eventually_ge_atTop I).mono fun J w513829 => NNReal.coe_injective ?_⟩
  have w779527 : Tag.map (w190449 J) ∘ b = b' := funext fun k => Tag.ext (hb' k J ((w582664 k).trans w513829)) rfl
  have w986238 : Tag.map (w190449 J) ∘ a = a' := funext fun i => Tag.ext (ha' i J ((w537118 i).trans w513829)) rfl
  have h₁ := (h J).lim b a m
  rw [w779527, w986238] at h₁
  exact (tendsto_nhds_unique h₁ ((h J).v840176 (fun k => (pb k).mono w513829) (fun i => (pa i).mono w513829) m)).trans
    (tendsto_nhds_unique ((h J).w503430 w513829 pb pa m) ((h I).v840176 pb pa m))

theorem w728565 (F : Flat) : ∃ r, w375746 F r ∧ r.w633124 := by
  choose r hr hs using w500200 F
  have h𝒰 := Ultrafilter.of_le (atTop : Filter (Finset w656522))
  obtain ⟨r', hr'⟩ := w141786.w326539 (Ultrafilter.of atTop) r fun b a => by
    obtain ⟨v, w573381⟩ := v959242 hr (fun _ : Unit => b) (fun _ : Unit => a) 1
    exact ⟨v, (w573381.filter_mono h𝒰).mono fun J w513829 => (congrArg NNReal.toReal w513829).le⟩
  have key : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (b : κ → Tag (w142571 w656522)) (a : ι → Tag (w142571 w656522))
      (m : Matrix κ ι ℚ), ∀ᶠ J in atTop, r'.N b a m = (r J).N b a m := fun b a m => by
    obtain ⟨v, w573381⟩ := v959242 hr b a m
    rw [tendsto_nhds_unique (hr' b a m) (tendsto_const_nhds.congr' ((w573381.filter_mono h𝒰).mono fun _ h => h.symm))]
    exact w573381.mono fun _ h => h.symm
  refine ⟨r', fun I ι κ _ _ b a m hb ha => ?_, fun b a m c => ?_, fun b a m c => ?_⟩
  · obtain ⟨J, h₁, h₂⟩ := ((key b a m).and (eventually_ge_atTop I)).exists
    exact h₁ ▸ (hr J).w503430 h₂ hb ha m
  · obtain ⟨J, h₁, h₂⟩ := ((key b a m).and (key b (Tag.up c ∘ a) m)).exists
    rw [h₁, h₂, (hs J).col]
  · obtain ⟨J, h₁, h₂⟩ := ((key b a m).and (key (Tag.up c ∘ b) a m)).exists
    rw [h₁, h₂, (hs J).row]

theorem w504200 {F F' : Flat} (hm : w012116 F F') {r} (h : w375746 F r) : w375746 F' r.v388146 := by
  intro I ι κ _ _ b a m hb ha
  rw [w141786.w703749]
  refine (h I (Tag.v480196 ∘ a) (Tag.v480196 ∘ b) m.transpose ha hb).congr fun j => ?_
  rw [w110623 hm]
  simp only [Function.comp, Tag.v480196, neg_neg]
  exact le_antisymm
    (w930260.w671985.w222813 F (w590455 (fun _ => w602821.2.up le_rfl) (fun _ => w602821.2.up le_rfl) _) one_pos)
    (w930260.w671985.w222813 F (w590455 (fun _ => w602821.1.up le_rfl) (fun _ => w602821.1.up le_rfl) _) one_pos)

end w357961.v174784.w765066
