module

public import P.M84759
public import P.M36728

@[expose] public section

open Finset Filter Topology
open scoped NNReal
noncomputable section
namespace w357961.v174784.w765066

variable {I I' J : Finset w656522} {ι κ : Type} [Fintype ι] [Fintype κ] {F : Flat}

def val (F : Flat) (I : Finset w656522) (b : κ → Tag (w142571 w656522)) (a : ι → Tag (w142571 w656522))
    (m : Matrix κ ι ℚ) (j : ℕ) : ℝ :=
  (w482381 1 (fun k => (w928243 I j (b k).c).up (-(b k).h)) (fun i => (w928243 I j (a i).c).up (a i).h)
    m).ex F 1

theorem w237824 : (v706521 : Filter ℕ) ≤ atTop := Nat.hyperfilter_le_atTop

private theorem w884026 {A B : Type} (e : v879065 A) (f : v879065 B) (c : ℝ) :
    (e.mul f).up c = (e.up c).mul f := by
  simp only [v879065.mul, v879065.up]; congr 1; ring

private theorem w269494 {u v : ℝ} (h : ∀ η > (1 : ℝ), u ≤ η * v) : u ≤ v := by
  have ht : Tendsto (fun η : ℝ => η * v) (𝓝[>] 1) (𝓝 v) := by
    simpa using ((tendsto_id (x := 𝓝 (1 : ℝ))).mul_const v).mono_left nhdsWithin_le_nhds
  exact ge_of_tendsto ht (eventually_nhdsWithin_of_forall h)

private theorem w651317 (I' : Finset w656522) {b : κ → Tag (w142571 w656522)}
    {a : ι → Tag (w142571 w656522)} {m : Matrix κ ι ℚ} {v : ℝ} (h : Tendsto (val F I b a m) v706521 (𝓝 v)) :
    Tendsto (fun j => (w482381 1
      (fun k : κ × Unit => ((w928243 I j (b k.1).c).mul (w928243 I' j .v665726)).up (-(b k.1).h))
      (fun i : ι × Unit => ((w928243 I j (a i.1).c).mul (w928243 I' j .v665726)).up (a i.1).h)
      (Matrix.kroneckerMap (· * ·) m (1 : Matrix Unit Unit ℚ))).ex F 1) v706521 (𝓝 v) := by
  have w057762 : ∀ {A : Type} (e : v879065 A), 0 ≤ e.w570589 := fun e => Real.iSup_nonneg fun _ => norm_nonneg _
  have s0 : ∀ j, 0 ≤ ∑ k, (w928243 I j (b k).c).w570589 := fun j => sum_nonneg fun _ _ => w057762 _
  have s1 : ∀ j, 0 ≤ ∑ i, (w928243 I j (a i).c).w570589 := fun j => sum_nonneg fun _ _ => w057762 _
  have hR := ((tendsto_finsetSum univ fun k _ => w957591 I (b k).c).add
    (tendsto_finsetSum univ fun i _ => w957591 I (a i).c)).mono_left w237824
  have w974735 : Tendsto (fun j => val F I b a m j * Real.exp (7 * (∑ k, (w928243 I j (b k).c).w570589 +
      ∑ i, (w928243 I j (a i).c).w570589) * (Real.log (Fintype.card (ι × Unit)) +
      Real.log (Fintype.card (κ × Unit))) / 1)) v706521 (𝓝 v) := by
    simpa using h.mul ((Real.continuous_exp.tendsto _).comp (((hR.const_mul 7).mul_const
      (Real.log (Fintype.card (ι × Unit)) + Real.log (Fintype.card (κ × Unit)))).div_const 1))
  simp only [w884026]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h w974735 ?_ ?_
  all_goals
    filter_upwards [(eventually_ge_atTop (max #I #I')).filter_mono w237824] with j hj
    have := w731238.v221347 (le_of_max_le_left hj)
    have := w731238.v221347 (le_of_max_le_right hj)
    obtain ⟨h1, h2⟩ := w873096 F one_pos (fun k => (w928243 I j (b k).c).up (-(b k).h))
      (fun i => (w928243 I j (a i).c).up (a i).h) m (fun _ : Unit => v879065.v425603 (w731238 I' j))
      (fun _ => v879065.v425603 _) (1 : Matrix Unit Unit ℚ) (add_nonneg (s0 j) (s1 j))
      (fun k => (single_le_sum (f := fun k => (w928243 I j (b k).c).w570589) (fun k _ => w057762 _)
        (mem_univ k)).trans (le_add_of_nonneg_right (s1 j)))
      (fun i => (single_le_sum (f := fun i => (w928243 I j (a i).c).w570589) (fun i _ => w057762 _)
        (mem_univ i)).trans (le_add_of_nonneg_left (s0 j)))
      (fun _ => (w551072 _).trans_le (add_nonneg (s0 j) (s1 j)))
      (fun _ => (w551072 _).trans_le (add_nonneg (s0 j) (s1 j)))
    rw [w483122, w465424 F zero_le_one, mul_one] at h1 h2
    first
    | exact h1.trans (w930260.w671985.w222813 F (w590455 (fun k => (v879065.w671985.v419109 _).mul w328008.2)
        (fun i => (v879065.w671985.v419109 _).mul w328008.2) _) one_pos)
    | exact (w930260.w671985.w222813 F (w590455 (fun k => (v879065.w671985.v419109 _).mul w328008.1)
        (fun i => (v879065.w671985.v419109 _).mul w328008.1) _) one_pos).trans h2

private theorem w627405 (hd : Disjoint I I') {b : κ → Tag (w142571 w656522)} {a : ι → Tag (w142571 w656522)}
    {m : Matrix κ ι ℚ} (hb : ∀ k, w338030 I (b k).c) (ha : ∀ i, w338030 I (a i).c) {v v' : ℝ}
    (h : Tendsto (val F I b a m) v706521 (𝓝 v))
    (h' : Tendsto (val F (I ∪ I') (fun k : κ × Unit => b k.1) (fun i : ι × Unit => a i.1)
      (Matrix.kroneckerMap (· * ·) m (1 : Matrix Unit Unit ℚ))) v706521 (𝓝 v')) : v' = v := by
  have hc := fun {η : ℝ} (hη : 1 < η) => w111686 F hd
    (fun k : κ × Unit => ⟨((b k.1).c, .v665726), (b k.1).h⟩)
    (fun i : ι × Unit => ⟨((a i.1).c, .v665726), (a i.1).h⟩) (Matrix.kroneckerMap (· * ·) m 1)
    (fun k => ⟨hb k.1, w356567 I'⟩) (fun i => ⟨ha i.1, w356567 I'⟩) hη
  simp only [(w020905 _).1] at hc
  have hq := w651317 I' h
  refine le_antisymm (w269494 fun η hη => ?_) (w269494 fun η hη => ?_)
  · exact le_of_tendsto_of_tendsto h' (hq.const_mul η)
      (((hc hη).filter_mono w237824).mono fun j hj => hj.1)
  · exact le_of_tendsto_of_tendsto hq (h'.const_mul η)
      (((hc hη).filter_mono w237824).mono fun j hj => hj.2)

set_option warn.classDefReducibility false in
open Classical in
def w190449 (I : Finset w656522) (x : w142571 w656522) : w142571 w656522 := if w338030 I x then x else .v665726

theorem w067217 (I : Finset w656522) (x : w142571 w656522) : w338030 I (w190449 I x) := by
  unfold w190449; split_ifs with h
  exacts [h, w356567 I]

theorem w439363 {x : w142571 w656522} (h : w338030 I x) : w190449 I x = x := by
  simp [w190449, h]

structure w184823 (F : Flat) (I : Finset w656522) (r : w879198 (w142571 w656522) (w142571 w656522)) : Prop where
  lim : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (b : κ → Tag (w142571 w656522)) (a : ι → Tag (w142571 w656522))
    (m : Matrix κ ι ℚ),
    Tendsto (val F I (Tag.map (w190449 I) ∘ b) (Tag.map (w190449 I) ∘ a) m) v706521 (𝓝 (r.N b a m))

theorem w500200 (F : Flat) (I : Finset w656522) : ∃ r, w184823 F I r ∧ r.w633124 := by
  obtain ⟨r, hr, hs⟩ := w564593 F (v706521 : Ultrafilter ℕ) one_pos (fun c j => w928243 I j (w190449 I c))
    (fun c j => w928243 I j (w190449 I c)) (fun c => (w957591 I _).mono_left w237824)
    (fun c => (w957591 I _).mono_left w237824)
    fun c r => (w024411 F (w067217 I c) (w067217 I r) one_pos).imp fun B hB => w237824 hB
  exact ⟨r, ⟨fun b a m => (hr b a m).congr fun j => by simp [val, Tag.map]⟩, hs⟩

omit [Fintype ι] in
private theorem w077129 {a : ι → Tag (w142571 w656522)} (ha : ∀ i, w338030 I (a i).c) :
    Tag.map (w190449 I) ∘ a = a :=
  funext fun i => Tag.ext (w439363 (ha i)) rfl

theorem w184823.v840176 {r} (h : w184823 F I r) {b : κ → Tag (w142571 w656522)} {a : ι → Tag (w142571 w656522)}
    (hb : ∀ k, w338030 I (b k).c) (ha : ∀ i, w338030 I (a i).c) (m : Matrix κ ι ℚ) :
    Tendsto (val F I b a m) v706521 (𝓝 (r.N b a m)) := by
  simpa only [w077129 hb, w077129 ha] using h.lim b a m

theorem w184823.w503430 {r} (h : w184823 F J r) (w513829 : I ⊆ J) {b : κ → Tag (w142571 w656522)}
    {a : ι → Tag (w142571 w656522)} (hb : ∀ k, w338030 I (b k).c) (ha : ∀ i, w338030 I (a i).c)
    (m : Matrix κ ι ℚ) : Tendsto (val F I b a m) v706521 (𝓝 (r.N b a m)) := by
  obtain ⟨r', h', -⟩ := w500200 F I
  have hu := h.v840176 (b := fun k : κ × Unit => b k.1) (a := fun i : ι × Unit => a i.1)
    (fun k => w338030.mono (hb k.1) w513829) (fun i => w338030.mono (ha i.1) w513829)
    (Matrix.kroneckerMap (· * ·) m 1)
  rw [← union_sdiff_of_subset w513829] at hu
  have hk : Matrix.kroneckerMap (· * ·) m (1 : Matrix Unit Unit ℚ) =
      m.submatrix (Equiv.prodPUnit κ) (Equiv.prodPUnit ι) := by
    ext ⟨k, ⟨⟩⟩ ⟨i, ⟨⟩⟩; simp
  have e : r.N (fun k : κ × Unit => b k.1) (fun i : ι × Unit => a i.1)
      (Matrix.kroneckerMap (· * ·) m 1) = r.N b a m := by
    rw [hk]; exact w141786.v182645 r b a m (Equiv.prodPUnit ι) (Equiv.prodPUnit κ)
  rw [← e, w627405 disjoint_sdiff hb ha (h'.v840176 hb ha m) hu]
  exact h'.v840176 hb ha m

private theorem w687703 (x : w142571 w656522) :
    ∃ I x', w338030 I x' ∧ ∀ J, I ⊆ J → w190449 J x = x' := by
  by_cases h : ∃ I, w338030 I x
  · obtain ⟨I, hI⟩ := h
    exact ⟨I, x, hI, fun J w513829 => w439363 (w338030.mono hI w513829)⟩
  · exact ⟨∅, .v665726, w356567 ∅, fun J _ => by simp [w190449, show ¬w338030 J x from fun w513829 => h ⟨J, w513829⟩]⟩

private theorem v959242 {r : Finset w656522 → w879198 (w142571 w656522) (w142571 w656522)}
    (h : ∀ J, w184823 F J (r J)) (b : κ → Tag (w142571 w656522)) (a : ι → Tag (w142571 w656522))
    (m : Matrix κ ι ℚ) : ∃ v, ∀ᶠ J in atTop, (r J).N b a m = v := by
  choose w245446 w698452 hb w779527 using fun k => w687703 (b k).c
  choose Ia xa ha w986238 using fun i => w687703 (a i).c
  let I₀ := univ.biUnion w245446 ∪ univ.biUnion Ia
  have w582664 : ∀ k, w245446 k ⊆ I₀ := fun k =>
    (subset_biUnion_of_mem w245446 (mem_univ k)).trans subset_union_left
  have w537118 : ∀ i, Ia i ⊆ I₀ := fun i =>
    (subset_biUnion_of_mem Ia (mem_univ i)).trans subset_union_right
  let b' : κ → Tag (w142571 w656522) := fun k => ⟨w698452 k, (b k).h⟩
  let a' : ι → Tag (w142571 w656522) := fun i => ⟨xa i, (a i).h⟩
  have hb' : ∀ k, w338030 I₀ (b' k).c := fun k => w338030.mono (hb k) (w582664 k)
  have ha' : ∀ i, w338030 I₀ (a' i).c := fun i => w338030.mono (ha i) (w537118 i)
  refine ⟨(r I₀).N b' a' m, eventually_atTop.2 ⟨I₀, fun J w513829 => ?_⟩⟩
  have l1 := (h J).lim b a m
  rw [show Tag.map (w190449 J) ∘ b = b' from funext fun k => Tag.ext (w779527 k J ((w582664 k).trans w513829)) rfl,
    show Tag.map (w190449 J) ∘ a = a' from
      funext fun i => Tag.ext (w986238 i J ((w537118 i).trans w513829)) rfl] at l1
  have w079641 := (h J).v840176 (fun k => w338030.mono (hb' k) w513829)
    (fun i => w338030.mono (ha' i) w513829) m
  exact NNReal.coe_injective ((tendsto_nhds_unique l1 w079641).trans
    (tendsto_nhds_unique ((h J).w503430 w513829 hb' ha' m) ((h I₀).v840176 hb' ha' m)))

theorem w728565 (F : Flat) : ∃ r, w375746 F r ∧ r.w633124 := by
  choose r hr hs using w500200 F
  let U := Ultrafilter.of (atTop : Filter (Finset w656522))
  have hU : (U : Filter (Finset w656522)) ≤ atTop := Ultrafilter.of_le _
  obtain ⟨r', hr'⟩ := w141786.w326539 U r fun b a => by
    obtain ⟨v, w573381⟩ := v959242 hr (fun _ : Unit => b) (fun _ : Unit => a) 1
    exact ⟨v, (w573381.filter_mono hU).mono fun J w513829 => by simp [w141786.v122109, w513829]⟩
  have key : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (b : κ → Tag (w142571 w656522))
      (a : ι → Tag (w142571 w656522)) (m : Matrix κ ι ℚ),
      ∀ᶠ J in (U : Filter _), (r J).N b a m = r'.N b a m := by
    intro ι κ _ _ b a m
    obtain ⟨v, w573381⟩ := v959242 hr b a m
    have e := tendsto_nhds_unique (hr' b a m)
      (tendsto_const_nhds.congr' ((w573381.filter_mono hU).mono fun J w513829 => w513829.symm))
    exact (w573381.filter_mono hU).mono fun J w513829 => w513829.trans e.symm
  refine ⟨r', ?_, ⟨?_, ?_⟩⟩
  · intro I ι κ _ _ b a m hb ha
    obtain ⟨J, w513829, e⟩ := (((eventually_ge_atTop I).filter_mono hU).and (key b a m)).exists
    rw [← e]; exact (hr J).w503430 w513829 hb ha m
  all_goals
    intro ι κ _ _ b a m c
    obtain ⟨J, e1, e2⟩ := ((key _ _ m).and (key b a m)).exists
    rw [← e1, ← e2]
    first | exact (hs J).col b a m c | exact (hs J).row b a m c

theorem w504200 {F F' : Flat} (hm : w012116 F F') {r} (h : w375746 F r) :
    w375746 F' r.v388146 := by
  intro I ι κ _ _ b a m hb ha
  rw [w141786.w703749]
  refine (h I (Tag.v480196 ∘ a) (Tag.v480196 ∘ b) m.transpose ha hb).congr fun j => ?_
  rw [w110623 hm]
  have w338389 : ∀ (e : v879065 (w731238 I j)) c, (e.up c).v388146 = e.v388146.up c := fun _ _ => rfl
  simp only [Function.comp, Tag.v480196, neg_neg, w338389]
  exact le_antisymm
    (w930260.w671985.w222813 F (w590455 (fun i => w602821.2.up le_rfl) (fun k => w602821.2.up le_rfl) _)
      one_pos)
    (w930260.w671985.w222813 F (w590455 (fun i => w602821.1.up le_rfl) (fun k => w602821.1.up le_rfl) _)
      one_pos)

end w357961.v174784.w765066
