module

public import P.M72267

namespace w357961.w534253.w357961.w080701.w036615
export _root_.w357961.w080701.w036615 (v480196)
end w357961.w534253.w357961.w080701.w036615
namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

open Filter Topology MeasureTheory

open scoped NNReal BigOperators

noncomputable section

namespace w357961.w534253.w357961.w080701
open _root_.w357961 _root_.w357961.w080701

open w903466 v767560

variable {p : ℕ} [Fact p.Prime] {W : w630197 p} {j : ℕ}

namespace w703576
open _root_.w357961.w080701.w703576

private def w259721 (D : v873289 W) (η l : ℝ) (G : w583508 W j) (g : w234091 p j) (i : ℕ) (t : Finset ℕ) :
    W.M.F :=
  (w381257 t (fun a => v749107 G (a ≠ i) (w864189 (v099498 g a))) ⊞₂ w381257 t fun a => w686899 D η l j (w864189 (v099498 1 a))) ⊞₂
    w457746 W (w773382 (p ^ (j + 1)) w509575 t)

variable [W.IsDense] {D : v873289 W} {η l : ℝ} (h : w478944 p η l) {G : w583508 W j}
  (hG : w767388 D η l j G) {g : w234091 p j} {i : ℕ} {t : Finset ℕ}

include h hG

private theorem w567211 (hi : i ∈ t) (hsupp : ∀ m, (v099498 g m).support ⊆ {m, i}) :
    v050344 (w886509 (w773382 (p ^ (j + 1)) w509575 t)) (w381257 t fun m => v749107 G (m ≠ i) (w864189 (v099498 g m))) ∧
      v050344 (w886509 (w773382 (p ^ (j + 1)) w509575 t)) (w381257 t fun m => w686899 D η l j (w864189 (v099498 (1 : w234091 p j) m))) :=
  ⟨(w146366 h hG g t (fun m => m ≠ i) fun m hm =>
      (hsupp m).trans (Finset.insert_subset hm (Finset.singleton_subset_iff.2 hi))).2,
    (w363585 h hG (1 : w234091 p j) t (t := t) fun m hm =>
      Finsupp.support_single_subset.trans (Finset.singleton_subset_iff.2 hm)).2⟩

private theorem w527719 (hi : i ∈ t) (hsupp : ∀ m, (v099498 g m).support ⊆ {m, i}) {a : ℕ}
    (ha : a ∉ t) (hfr : v099498 g a = v663444 a) : w259721 D η l G g i (insert a t) = w259721 D η l G g i t := by
  have hai : a ≠ i := fun e => ha (e ▸ hi)
  obtain ⟨w005573, w205870⟩ := w567211 h hG hi hsupp
  have w639430 : w369767 (w864189 (v663444 a : w617383 p j)) := by simpa [v099498] using w142250 (1 : w234091 p j) a
  have w707145 : w851296 W (w864189 (v663444 a : w617383 p j)) = w851296 W (w886509 {v558972 (p ^ (j + 1)) (w509575 a)}) := by
    have e := w289687 (W := W) w509575 (1 : w234091 p j) a
    rwa [show w636091 w509575 (1 : w234091 p j) a = w036615.v114596 {v558972 (p ^ (j + 1)) (w509575 a)} by
      unfold w636091 w036615.v114596; rw [map_one], w983851, eq_comm] at e
  have hdis : Disjoint (w773382 (p ^ (j + 1)) w509575 t) {v558972 (p ^ (j + 1)) (w509575 a)} := by
    rw [Finset.disjoint_singleton_right, w773382, Finset.mem_image]
    rintro ⟨m, hm, e⟩
    exact ha ((w509575.injective (by simpa [v558972] using congrArg Prod.snd e) : m = a) ▸ hm)
  have hsub : w773382 (p ^ (j + 1)) w509575 t ⊆ w773382 (p ^ (j + 1)) w509575 (insert a t) :=
    Finset.image_subset_image (Finset.subset_insert a t)
  have hf := hG.w628497 h
  unfold w259721
  rw [(w992815 h hG g (insert a t) (fun m => m ≠ i)).v354434 ha, w795465 G hai, hfr,
    (w526740 (w618105 (1 : w234091 p j) (insert a t))
      fun m _ => w789232 h hG (w142250 1 m)).v354434 ha, show v099498 (1 : w234091 p j) a = v663444 a from rfl,
    w841144 hdis,
    show w773382 (p ^ (j + 1)) w509575 t ∪ {v558972 (p ^ (j + 1)) (w509575 a)} = w773382 (p ^ (j + 1)) w509575 (insert a t) by
      rw [w773382, w773382, Finset.image_insert, Finset.union_comm, ← Finset.insert_eq],
    w249741 ((w070183 _).1.box _ ((w005573.w658189 (w866709 _)).mono hsub) _
      ((w205870.w658189 (w866709 _)).mono hsub)) (by
      rw [← w707145]
      exact (w236607.eqv.v062926 w639430).w658189 (w896041 w509575 (Finsupp.support_single_subset.trans
        (Finset.singleton_subset_iff.2 (Finset.mem_insert_self a t)))))]
  congr 1
  rw [(w986775 (w981815 ha) (hf.w252960 _ w639430) (w789232 h hG w639430).1
      (by rw [hG.w427619 h w639430]; exact w236607.w252960 _ w639430)
      (hf.eqv.v062926 w639430) (w789232 h hG w639430).2 w005573 w205870).2.2, hG.w427619 h w639430, w707145, w661912]

private theorem w637846 (hi : i ∈ t) (hsupp : ∀ m, (v099498 g m).support ⊆ {m, i})
    (hoff : ∀ m ∉ t, v099498 g m = v663444 m) (u : Finset ℕ) (hu : Disjoint u t) :
    w259721 D η l G g i (t ∪ u) = w259721 D η l G g i t := by
  induction u using Finset.induction_on with
  | empty => rw [Finset.union_empty]
  | insert a u ha ih =>
    have hat : a ∉ t := Finset.disjoint_left.1 hu (Finset.mem_insert_self a u)
    rw [Finset.union_insert, w527719 h hG (Finset.mem_union_left u hi) hsupp
      (fun hm => (Finset.mem_union.1 hm).elim hat ha) (hoff a hat),
      ih (Finset.disjoint_of_subset_left (Finset.subset_insert a u) hu)]

private theorem w903403 {φ : w042895 p} (hi : i ∈ t) (hsupp : ∀ m, (v099498 g m).support ⊆ {m, i})
    (hoff : ∀ m ∉ t, v099498 g m = v663444 m)
    (w437290 : ∀ d, t ⊆ Finset.range d →
      v976633 g ((Finset.range d).erase i) d (LinearMap.ker φ ⊓ w691908 p d))
    {d : ℕ} (ht : t ⊆ Finset.range d) : w135317 D η l G 1 φ d = w259721 D η l G g i t := by
  have hz : w332852 G (LinearMap.ker φ ⊓ w691908 p d) d =
      w381257 (Finset.range d) fun a => v749107 G (a ≠ i) (w864189 (v099498 g a)) := by
    rw [w573309 h hG (w437290 d ht), w090382]
    refine w660159 fun m hm => ?_
    by_cases e : m = i
    · rw [w000785 G (by simp [e]), w000785 G (by simp [e])]
    · rw [w795465 G (Finset.mem_erase.2 ⟨e, hm⟩), w795465 G e]
  have hy : w135317 D η l G 1 φ d = w259721 D η l G g i (Finset.range d) := by
    show w332852 G _ d ⊞₂ (_ ⊞₂ _) = _
    rw [w249741 (w703288 h hG inf_le_right)
      ((w567211 h hG (ht hi) hsupp).2.w658189 (w866709 _)), hz]
    rfl
  rw [hy, ← Finset.union_sdiff_of_subset ht, w637846 h hG hi hsupp hoff _ Finset.sdiff_disjoint]

end w703576

open w703576

variable [W.IsDense] {D : v873289 W} {η l : ℝ} (h : w478944 p η l) {G : w583508 W j}
  (hG : w767388 D η l j G) {d : ℕ}

include h hG

variable {φ : w042895 p} (hφ : w736061 p φ)

include hφ

theorem w602559 (hd : ∀ i, d ≤ i → φ (Finsupp.single i 1) = 0) :
    w096572 D η l G φ = w135317 D η l G 1 φ d := by
  obtain ⟨g, i, t, hi, ht, hoff, -, hsupp, w437290⟩ := w297253 (j := j) hφ
  have key : ∀ e, (∀ i, e ≤ i → φ (Finsupp.single i 1) = 0) →
      w135317 D η l G 1 φ e = w259721 D η l G g i t := fun e he => w903403 h hG hi hsupp hoff w437290
    fun m hm => Finset.mem_range.2 (lt_of_not_ge fun hle => (ht m).1 hm (he m hle))
  have hex : ∃ d, ∀ i, d ≤ i → φ (Finsupp.single i 1) = 0 := ⟨d, hd⟩
  rw [w096572, dite_eq_left_of_eq_true (eq_true hex), key _ hex.choose_spec, key d hd]

theorem w231025 : w521195 (w096572 D η l G φ) ∧ ∀ s : Finset ℕ, (∀ i ∉ s, φ (Finsupp.single i 1) = 0) →
    w964890 (s.image fun i => v558972 (p ^ (j + 1)) (w509575 i)) (w096572 D η l G φ) := by
  obtain ⟨d, hd⟩ := eventually_atTop.1 hφ.2
  obtain ⟨g, i, t, hi, ht, hoff, -, hsupp, w437290⟩ := w297253 (j := j) hφ
  have htd : t ⊆ Finset.range d :=
    fun m hm => Finset.mem_range.2 (lt_of_not_ge fun hle => (ht m).1 hm (hd m hle))
  rw [w602559 h hG hφ hd]
  refine ⟨?_, fun s hs => ?_⟩
  · have w573381 := w521168 h hG (w008213 d : w666990.w231743 (1 : w234091 p j) d)
    have hK : LinearMap.ker φ ⊓ w691908 p d ≤ w691908 p d := inf_le_right
    have := (w524001 w573381.1 ⟨(w386418 h hG le_rfl).1, _, w703288 h hG le_rfl⟩
      ⟨w573381.2.1, _, w573381.2.2.1⟩ (w386418 h hG hK).1 (w573381.2.2.2.1 _ d hK le_rfl) 1).2
    rwa [one_smul] at this
  · obtain ⟨w005573, w205870⟩ := w703576.w567211 h hG hi hsupp
    have hc := (w070183 (X := W.M.F) (w773382 (p ^ (j + 1)) w509575 t)).1
    rw [w903403 h hG hi hsupp hoff w437290 htd]
    exact (hc.box _ (hc.box _ (w005573.w658189 (w866709 _)) _ (w205870.w658189 (w866709 _))) _
      (w191077.w732726 _)).mono
      (Finset.image_subset_image fun m hm => not_not.1 fun hms => (ht m).1 hm (hs m hms))

theorem w060543 : ∀ᶠ d in atTop, w530770 (w071100 G d) (w096572 D η l G φ) = 0 := by
  obtain ⟨d₀, hd₀⟩ := eventually_atTop.1 hφ.2
  filter_upwards [eventually_ge_atTop d₀] with d hd
  rw [w602559 h hG hφ fun i hi => hd₀ i (hd.trans hi)]
  have w573381 := w521168 h hG (w008213 d : w666990.w231743 (1 : w234091 p j) d)
  have w431140 : w560912.w746031 (w385731 G d) (w100423 D η l (1 : w234091 p j) d) (w071100 G d) := by
    rw [← w710765 h hG]; exact w573381.2.2.2.1 ⊥ d bot_le le_rfl
  have hp := w573381.1.w083920.1 w431140
  unfold w903466.w478944 at hp
  show w530770 (w071100 G d) (w332852 G _ d ⊞₂ w100423 D η l (1 : w234091 p j) d) = 0
  rw [w573381.1.symm.w828581 (w573381.2.2.2.1 _ d inf_le_right le_rfl).symm w431140.symm, ← hp, w385731, ← w710765 h hG,
    (w945061 h hG bot_le inf_le_right).1, (w945061 h hG bot_le le_rfl).1, bot_inf_eq, bot_inf_eq]

omit hφ in
theorem w909883 (i : ℕ) : w096572 D η l G (Finsupp.lapply i) =
    G.up (j + 1) (w864189 (v663444 i)) ⊞₂ (w686899 D η l j (w864189 (v663444 i)) ⊞₂ (w636091 w509575 (1 : w234091 p j) i).v480196 W) := by
  have hφ : w736061 p (Finsupp.lapply i : w042895 p) :=
    ⟨fun e => by simpa using LinearMap.congr_fun e (Finsupp.single i 1),
      eventually_atTop.2 ⟨i + 1, fun n hn => by simp [e, show n ≠ i by omega]⟩⟩
  obtain ⟨g, i', t, hi', ht, hoff, hfr, hsupp, w437290⟩ := w297253 (j := j) hφ
  obtain rfl : t = {i} := by
    ext m; rw [ht m, Finset.mem_singleton]; simp [Finsupp.single_apply, eq_comm]
  obtain rfl : i = i' := (Finset.mem_singleton.1 hi').symm
  rw [w602559 h hG hφ (d := i + 1) fun n hn => by simp [show n ≠ i by omega],
    w903403 h hG hi' hsupp hoff w437290
      (Finset.singleton_subset_iff.2 (Finset.self_mem_range_succ i))]
  have hU : w369767 (w864189 (v663444 i : w617383 p j)) := by simpa [v099498] using w142250 (1 : w234091 p j) i
  have w578199 : DependsOn (w864189 (v663444 i : w617383 p j)) (w773382 (p ^ (j + 1)) w509575 {i} : Set v642603) :=
    w896041 w509575 Finsupp.support_single_subset
  rw [show (w636091 w509575 (1 : w234091 p j) i).v480196 W = w457746 W (w773382 (p ^ (j + 1)) w509575 {i}) by
      rw [w036615.v480196, w636091, map_one, one_smul, w773382, Finset.image_singleton],
    w249741 ((hG.w649889 h j.le_succ).1.eqv.v062926 hU |>.w658189 w578199)
      ((w789232 h hG hU).2.w658189 w578199),
    w259721, w068635, w068635, w000785 G (not_not.2 rfl), hfr]
  rfl

end w357961.w534253.w357961.w080701
