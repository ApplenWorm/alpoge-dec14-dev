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
  rw [← w629995 hS hS', v556251.v498322, T.w644840 le, ENNReal.toReal_zero, sub_zero,
    ENNReal.ofReal_toReal (w738040.w306537 ⟨S, hS⟩ ⟨S', hS'⟩)]

theorem w775045 (hS : S ∈ T.L ι) (hS' : S' ∈ T.L ι) (le : S' ≤ S) : T.tow738040.w907786 S' ≤ T.tow738040.w907786 S := by
  have h := w629995 hS hS'
  rw [v556251.v498322, T.w644840 le, ENNReal.toReal_zero, sub_zero] at h
  linarith [ENNReal.toReal_nonneg (a := T.rel S S')]

theorem w460113 {a : ℕ → T.Sub ι} (ha : ∀ n, a n ∈ T.L ι) (mono : Monotone a) {v : ℝ}
    (lim : Tendsto (fun n => T.tow738040.w907786 (a n)) atTop (𝓝 v)) :
    ∃ b ∈ T.L ι, IsLUB (Set.range a) b ∧ T.tow738040.w907786 b = v := by
  obtain ⟨b, hb, lb⟩ := T.tow738040.w513480 ι (fun n => ⟨a n, ha n⟩) (fun _ _ h => mono h) lim.bddAbove_range
  refine ⟨b.1, b.2, ⟨by rintro _ ⟨n, rfl⟩; exact hb n, fun U hU => T.strict (nonpos_iff_eq_zero.1 ?_)⟩,
    tendsto_nhds_unique lb lim⟩
  refine ge_of_tendsto' (by simpa using ENNReal.tendsto_ofReal (lb.const_sub (T.tow738040.w907786 b.1))) fun n => ?_
  exact (T.w668624 _ (a n) U).trans_eq (by rw [T.w644840 (hU ⟨n, rfl⟩), add_zero, w623840 b.2 (ha n) (hb n)])

theorem w272480 {a : ℕ → T.Sub ι} (ha : ∀ n, a n ∈ T.L ι) (anti : Antitone a) {v : ℝ}
    (lim : Tendsto (fun n => T.tow738040.w907786 (a n)) atTop (𝓝 v)) :
    ∃ b ∈ T.L ι, IsGLB (Set.range a) b ∧ T.tow738040.w907786 b = v := by
  obtain ⟨b, hb, lb⟩ := T.tow738040.w003570 ι (fun n => ⟨a n, ha n⟩) (fun _ _ h => anti h) lim.bddBelow_range
  refine ⟨b.1, b.2, ⟨by rintro _ ⟨n, rfl⟩; exact hb n, fun U hU => T.strict (nonpos_iff_eq_zero.1 ?_)⟩,
    tendsto_nhds_unique lb lim⟩
  refine ge_of_tendsto' (by simpa using ENNReal.tendsto_ofReal (lb.sub_const (T.tow738040.w907786 b.1))) fun n => ?_
  exact (T.w668624 U (a n) _).trans_eq (by rw [T.w644840 (hU ⟨n, rfl⟩), zero_add, w623840 (ha n) b.2 (hb n)])

theorem v482028 {G : Set (T.Sub ι)} (hG : ∀ g ∈ G, g ∈ T.C ι) {φ : ℝ} (hφ : T.w857491 φ (T.o.pow ι) ∈ G)
    (hS : S ∈ T.L ι) (le : S ∈ upperBounds G) : ∃ N ∈ T.L ι, IsLUB G N := by
  let K := {X | X ∈ T.L ι ∧ X ∈ lowerBounds (upperBounds G)}
  have sup_mem : ∀ X ∈ K, ∀ Y ∈ K, X ⊔ Y ∈ K := fun X hX Y hY =>
    ⟨(T.L ι).sup_mem hX.1 hY.1, fun U hU => sup_le (hX.2 hU) (hY.2 hU)⟩
  have bdd : BddAbove (T.tow738040.w907786 '' K) := ⟨_, by rintro _ ⟨X, hX, rfl⟩; exact w775045 hS hX.1 (hX.2 le)⟩
  have w : T.w857491 φ (T.o.pow ι) ∈ K := ⟨w366062 φ (T.w217317 ι), fun U hU => hU hφ⟩
  obtain ⟨u, -, hu, w494513⟩ := exists_seq_tendsto_sSup ⟨_, Set.mem_image_of_mem T.tow738040.w907786 w⟩ bdd
  choose X hX w815779 using w494513
  have w688049 : ∀ n, partialSups X n ∈ K := fun n => by
    rw [partialSups_apply]; exact Finset.sup'_induction _ _ sup_mem fun i _ => hX i
  obtain ⟨b, hbL, w215440, w573381⟩ := w460113 (fun n => (w688049 n).1) (partialSups X).monotone
    (tendsto_of_tendsto_of_tendsto_of_le_of_le (hu.congr fun n => (w815779 n).symm) tendsto_const_nhds
      (fun n => w775045 (w688049 n).1 (hX n).1 (le_partialSups X n)) fun n => le_csSup bdd ⟨_, w688049 n, rfl⟩)
  have w791419 : b ∈ K := ⟨hbL, fun U hU => w215440.2 (by rintro _ ⟨n, rfl⟩; exact (w688049 n).2 hU)⟩
  refine ⟨b, hbL, fun g hg => ?_, fun U hU => w791419.2 hU⟩
  have hc : b ⊔ T.w247121 φ g ∈ K := sup_mem b w791419 _ ⟨T.w830435 φ g (hG g hg), fun U hU => sup_le (hU hg) (hU hφ)⟩
  have hcb : b ⊔ T.w247121 φ g ≤ b := T.strict (by
    rw [w623840 hc.1 hbL le_sup_left, ENNReal.ofReal_eq_zero, sub_nonpos, w573381]
    exact le_csSup bdd ⟨_, hc, rfl⟩)
  exact (show g ≤ T.w247121 φ g from le_sup_left).trans (le_sup_right.trans hcb)

end w357961.v517067
