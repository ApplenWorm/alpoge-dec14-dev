module

public import P.M35296
import P.M24769

@[expose] public section

open Filter Topology
open scoped ENNReal
noncomputable section
namespace w357961.v517067
open v556251
variable {T : v556251} {ι : Type} [Fintype ι] {S S' : T.Sub ι}

theorem w623840 (hS : S ∈ T.L ι) (hS' : S' ∈ T.L ι) (le : S' ≤ S) :
    T.rel S S' = ENNReal.ofReal (T.tow738040.w907786 S - T.tow738040.w907786 S') := by
  have fin : T.rel S S' ≠ ∞ :=
    ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨(T.fin S hS).1, (T.fin S' hS').2⟩) (T.w668624 _ _ _)
  rw [← w629995 hS hS', v498322, T.w644840 le, ENNReal.toReal_zero, sub_zero, ENNReal.ofReal_toReal fin]

theorem w775045 (hS : S ∈ T.L ι) (hS' : S' ∈ T.L ι) (le : S' ≤ S) : T.tow738040.w907786 S' ≤ T.tow738040.w907786 S :=
  (T.tow738040.w391940 ι).monotone (show (⟨S', hS'⟩ : T.L ι) ≤ ⟨S, hS⟩ from le)

theorem w460113 {a : ℕ → T.Sub ι} (ha : ∀ n, a n ∈ T.L ι) (mono : Monotone a) {v : ℝ}
    (lim : Tendsto (fun n => T.tow738040.w907786 (a n)) atTop (𝓝 v)) :
    ∃ b ∈ T.L ι, IsLUB (Set.range a) b ∧ T.tow738040.w907786 b = v := by
  obtain ⟨b, le, lim'⟩ := T.tow738040.w513480 ι (fun n => ⟨a n, ha n⟩) mono lim.bddAbove_range
  refine ⟨b, b.2, ⟨Set.forall_mem_range.2 le, fun U hU => T.w105734 (l := atTop) (.w848808
    (by simpa using ENNReal.tendsto_ofReal (lim'.const_sub (T.tow738040.w907786 b.1))) (.of_forall fun n => ?_))⟩,
    tendsto_nhds_unique lim' lim⟩
  exact (T.w895721 _ (hU ⟨n, rfl⟩)).trans_eq (w623840 b.2 (ha n) (le n))

theorem w272480 {a : ℕ → T.Sub ι} (ha : ∀ n, a n ∈ T.L ι) (anti : Antitone a) {v : ℝ}
    (lim : Tendsto (fun n => T.tow738040.w907786 (a n)) atTop (𝓝 v)) :
    ∃ b ∈ T.L ι, IsGLB (Set.range a) b ∧ T.tow738040.w907786 b = v := by
  obtain ⟨b, le, lim'⟩ := T.tow738040.w003570 ι (fun n => ⟨a n, ha n⟩) anti lim.bddBelow_range
  refine ⟨b, b.2, ⟨Set.forall_mem_range.2 le, fun U hU => T.w105734 (l := atTop) (.w848808
    (by simpa using ENNReal.tendsto_ofReal (lim'.sub_const (T.tow738040.w907786 b.1))) (.of_forall fun n => ?_))⟩,
    tendsto_nhds_unique lim' lim⟩
  exact (T.w473026 (hU ⟨n, rfl⟩) _).trans_eq (w623840 (ha n) b.2 (le n))

theorem v482028 {G : Set (T.Sub ι)} (hG : ∀ g ∈ G, g ∈ T.C ι) {φ : ℝ} (hφ : T.w857491 φ (T.o.pow ι) ∈ G)
    (hS : S ∈ T.L ι) (le : S ∈ upperBounds G) : ∃ N ∈ T.L ι, IsLUB G N := by
  let s : Set (T.L ι) := {J | J.1 ∈ lowerBounds (upperBounds G)}
  have w247121 : ∀ g (hg : g ∈ G), (⟨_, T.w830435 φ g (hG g hg)⟩ : T.L ι) ∈ s :=
    fun g hg U hU => sup_le (hU hg) (hU hφ)
  obtain ⟨N, hN, w573381⟩ := w919496.v482028 (s := s)
    (fun J w513829 J' hJ' => ⟨J ⊔ J', fun U hU => sup_le (w513829 hU) (hJ' hU), le_sup_left, le_sup_right⟩)
    ⟨_, w247121 _ hφ⟩ ⟨_, Set.forall_mem_image.2 fun J w513829 => w775045 hS J.2 (w513829 le)⟩
  refine ⟨N, N.2, fun g hg => le_sup_left.trans (show _ ≤ N.1 from hN.1 (w247121 g hg)),
    fun U hU => T.w190289 fun ε hε => ?_⟩
  obtain ⟨δ, hδ, w456419⟩ := ENNReal.lt_iff_exists_real_btwn.1 hε
  have hδ₀ : 0 < δ := ENNReal.ofReal_pos.1 w456419.1
  obtain ⟨_, ⟨J, w513829, rfl⟩, lt, -⟩ := w573381.exists_between (sub_lt_self _ hδ₀)
  refine (T.w895721 _ (w513829 hU)).trans ((w623840 N.2 J.2 (hN.1 w513829)).trans_le ?_)
  exact (ENNReal.ofReal_le_ofReal (sub_le_comm.1 lt.le)).trans w456419.2.le

end w357961.v517067
