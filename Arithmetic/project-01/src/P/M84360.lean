import P.M73061
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace w901613.w546555.U
open MvPolynomial Matrix
open Filter hiding map map_map map_id map_one map_mul map_add map_zero map_injective map_neg map_inv map_div map_smul
open E291425 (w687479 w704041 w042895)
open w901613.w885523 (w231743 w366016 w703009)
open scoped Classical
theorem w344812 : w977477 := fun w073250 w448229 w991681 δ S f hf u => by
  have two := S.two
  have st := v791119 S hf
  have w774495 := w641148 S hf u
  choose e e1 e2 using fun j => w046667 ((st j).mono fun _ h => h.2.1)
  have : ∀ j, ∃ (w230289 : ℕ → Finset w047994) (w664428 : ℕ → w047994 → Finset w047994), ∀ᶠ n in w769829, w433119 (v182749 (v494687 S n j)) (v676901 S n j) (w230289 n) (w664428 n) ∧
      ∀ (G : w704041 w687479 1) d, G.IsHomogeneous d → ∀ a, (w629898 G (v182749 (v494687 S n j) a).rep → w629898 (bind₁ (v494687 S n j).F G) a.rep) ∧
        (a ∉ w230289 n → w629898 (bind₁ (v494687 S n j).F G) a.rep → w629898 G (v182749 (v494687 S n j) a).rep) := fun j =>
    ((st j).mono fun n h => v532100 (v494687 S n j) h.1).choice.imp fun _ h => h.choice
  choose w230289 w664428 ln using this
  have w942729 : ∀ j (T : ℕ → Finset w047994), (∀ᶠ n in w769829, (T n).card ≤ 2 * δ ^ 2) → S.N j {a | ∀ᶠ n in w769829, a.at n ∈ T n} :=
    fun j T h c => ⟨T, (h.and (w774495 j (c * (2 * δ ^ 2)))).mono fun _ a => (Nat.mul_le_mul_left _ a.1).trans a.2, fun _ a => a⟩
  have cr : ∀ j, ∀ᶠ n in w769829, (w230289 j n).card ≤ 2 * δ ^ 2 := fun j => ((ln j).and (st j)).mono fun _ a =>
    a.1.1.cr.trans (Nat.mul_le_mul_left _ a.2.2.1)
  have mono : ∀ j s s', s ⊆ s' → S.N j s' → S.N j s := fun j s s' l h c => (h c).imp fun _ a => ⟨a.1, fun x y => a.2 x (l y)⟩
  have w373349 : ∀ j s, S.N j s → S.N (j + 1) (S.φ j '' s) := fun j s h c => by
    obtain ⟨T, a, b⟩ := h (c * δ)
    refine ⟨fun n => (T n).image (v182749 (v494687 S n j)), (a.and (st j)).mono fun n ⟨x, _, y, z, _⟩ => (Nat.mul_le_mul_left _
      Finset.card_image_le).trans (Nat.le_of_mul_le_mul_left (c := δ ^ 2) ?_ (by positivity)), ?_⟩
    · nlinarith [Nat.mul_le_mul_right (S.m n (j + 1)) y, Nat.mul_le_mul_left δ x]
    · rintro _ ⟨x, y, rfl⟩
      exact ((b x y).and (w062783 S j x)).mono fun n z => z.2 ▸ Finset.mem_image_of_mem _ z.1
  have hom : ∀ {A : w704041 S.v760515 2}, w042895 A → ∀ n j, (bind₁ (S.ι n j) (S.v888293 n A)).IsHomogeneous (S.m n j * A.totalDegree) :=
    fun h n j => (S.w812942 h.2 n).aeval _ (S.v780494 n j).hom.1
  have w271599 : ∀ j A, w042895 A → ∀ᶠ n in w769829, ∀ a, (w629898 (bind₁ (S.ι n (j + 1)) (S.v888293 n A)) (v182749 (v494687 S n j) a).rep →
      w629898 (bind₁ (S.ι n j) (S.v888293 n (f.pull A))) a.rep) ∧ (a ∉ w230289 j n → w629898 (bind₁ (S.ι n j) (S.v888293 n (f.pull A))) a.rep →
        w629898 (bind₁ (S.ι n (j + 1)) (S.v888293 n A)) (v182749 (v494687 S n j) a).rep) := fun j A h => by
    filter_upwards [ln j, w980297 S hf j h.2] with n l ⟨c, c0, k⟩ a
    have := l.2 _ _ (hom h n (j + 1)) a
    rwa [k, w048906 c0] at this
  have w337609 : ∀ j A, w042895 A → ∀ᶠ n in w769829, ∀ a, eval (v749107 (S.ι n (j + 1)) (v182749 (v494687 S n j) a).rep) (S.v888293 n A) = 0 →
      eval (v749107 (S.ι n j) a.rep) (S.v888293 n (f.pull A)) = 0 := fun j A h => by
    filter_upwards [w980297 S hf j h.2] with n ⟨c, c0, k⟩ a z
    obtain ⟨c', c1, y⟩ := w410870 (v494687 S n j) a
    have z := (w979088 _ _ _).trans z
    rw [y, v565175 (hom h n (j + 1)), ← w901613.v838904.w339930, k, map_mul, eval_C] at z
    exact (w979088 _ _ _).symm.trans (by simpa [c0, c1] using z)
  have w357546 : ∀ v {A : w704041 S.v760515 2}, w042895 A → w042895 (f.pull^[v] A) := fun v _ h =>
    Function.Iterate.rec w042895 h (fun _ h => (f.w047498 h).1) v
  have w627172 : ∀ j, Tendsto (fun n => S.m n j) w769829 atTop := fun j => tendsto_atTop.2 (w774495 j)
  refine ⟨e, fun j a z => ?_, fun j a => v698431.2 ?_, ⟨fun j => ⟨((e2 j).and (st j)).exists.elim fun _ a => a.1 ▸ a.2.1,
    (e1 j).trans_eq (by rw [hf.1])⟩, fun i => ?_⟩, mono, fun j s s' h h' c => ?_, fun j s => ⟨fun h c => ?_, fun h => mono _ _ _
      (fun b x => ?_) (w373349 j _ h)⟩, w373349, fun j => mono _ _ _ (fun a x => by_contra fun y => x ?_)
      (w942729 _ (fun n => (w230289 j n).image (v182749 (v494687 S n j))) ((cr j).mono fun _ => Finset.card_image_le.trans)),
    fun j a a' x y z => w649216.2 ?_, fun j A a x => (w044465 S).2 (x.mono fun _ => And.left), fun j A B a _ _ => ?_,
    fun j => ⟨_, w942729 j (w230289 j) (cr j), fun A h a x => eventually_congr ?_⟩, fun j A B a b r => ?_, fun j H h q => ?_⟩
  · obtain ⟨n, x, y⟩ := ((v176317 S j a).and (w208315 (K := w687479))).exists
    rw [z] at x
    exact (a.at n).rep_nonzero ((S.v780494 n j).nz _ fun i => (congrFun x i).symm.trans y)
  · filter_upwards [v176317 S (j + 1) (S.φ j a), w062783 S j a, v176317 S j a, st j,
      eventually_all.2 fun i => S.w819413 (S.p j a) (f.F i)] with n x y z ⟨_, _, _, c, _, k⟩ w
    obtain ⟨c', -, v⟩ := w410870 (v494687 S n j) (a.at n)
    refine ⟨c' ^ S.m n (j + 1) * c, funext fun i => ?_⟩
    rw [x, y, v, Pi.smul_apply, show v821038 n (f.v987712 (S.p j a)) i = _ from w i, z]
    refine (v565175 ((S.v780494 n (j + 1)).hom.1 i) _ _).trans ?_
    rw [← w901613.v838904.w339930, k, map_mul, eval_C, w979088, ← mul_assoc]; rfl
  · have : ∀ᶠ n in w769829, δ ^ i * S.m n 0 = (∏ l ∈ Finset.range i, e l) * S.m n i := by
      induction i with
      | zero => exact .of_forall fun _ => rfl
      | succ i ih =>
        filter_upwards [ih, st i, e2 i] with n a b c
        rw [Finset.prod_range_succ, Nat.cast_succ, mul_assoc, ← c, b.2.2.1, mul_left_comm, ← a]; ring
    obtain ⟨n, a, -, -, b⟩ := (this.and (S.w247121 i)).exists
    rw [hf.1]
    exact Nat.le_of_mul_le_mul_right (a.trans_le ((Nat.mul_le_mul_left _ (show S.m n i ≤ δ * S.m n 0 from b)).trans_eq
      (by ring))) (S.v780494 n 0).v585129
  · obtain ⟨T, a, b⟩ := h (2 * c)
    obtain ⟨T', a', b'⟩ := h' (2 * c)
    exact ⟨fun n => T n ∪ T' n, (a.and a').mono fun n x => (Nat.mul_le_mul_left _ (Finset.card_union_le _ _)).trans
      (by nlinarith [x.1, x.2]), fun x y => y.elim (fun y => (b x y).mono fun _ => Finset.mem_union_left _)
        fun y => (b' x y).mono fun _ => Finset.mem_union_right _⟩
  · obtain ⟨T, a, b⟩ := h (c * δ)
    refine ⟨fun n => (T n).biUnion (w664428 j n), ?_, fun x y => ?_⟩
    · filter_upwards [a, st j, ln j] with n x ⟨_, _, z, _⟩ l
      refine (Nat.mul_le_mul_left _ (Finset.card_biUnion_le_card_mul _ _ _ fun b _ => l.1.le b)).trans
        (Nat.le_of_mul_le_mul_left (c := δ) ?_ (by omega))
      nlinarith [Nat.mul_le_mul_left (v676901 S n j) x]
    · filter_upwards [b _ y, w062783 S j x, ln j] with n p q l
      exact Finset.mem_biUnion.2 ⟨_, p, (l.1.mem _ _).2 q.symm⟩
  · obtain ⟨g, hg⟩ := ((ln j).mono fun n l => (l.1.ne (b.at n)).imp fun _ => (l.1.mem _ _).1).choice
    have : S.φ j (g : Germ w769829 w047994) = b := (w514851 S).2 ((hg.and (w146438 g)).mono fun n y => (congrArg _ y.2).trans y.1)
    exact ⟨_, Set.mem_preimage.2 (this ▸ x), this⟩
  · rw [← w997124 (T := fun n => w664428 j n (a.at n)) (((w709680 y).and ((ln j).and (e2 j))).mono fun n w =>
      (w.2.1.1.eq _ w.1).trans w.2.2)]
    exact congrArg _ (Set.ext fun b => (w514851 S).trans (eventually_congr ((ln j).mono fun n l => (l.1.mem _ _).symm)))
  · filter_upwards [(w514851 S).1 x, w062783 S j a', v698431.1 y, v176317 S j a, v176317 S j a', w709680 (mt S.v754373.2 z), w670930 S f,
      st j, hf.2] with n x1 w838305 ⟨c', y⟩ p p' z w707046 ⟨e0, _, _, c, c0, k⟩ F
    obtain ⟨b, hb⟩ := (Projectivization.mk_eq_mk_iff' _ _ _ _ _).1 (x1.trans w838305).symm
    rw [p, p'] at y
    rw [p, w707046] at z
    simp only [F] at z k
    obtain ⟨w, hw⟩ := (w448229 w687479 _ _ _ (S.v780494 n j)).2.2.2.2 (toD ((S.d n).f.v207258.map (S.d n).σ) (by omega)) (toD (v494687 S n j) e0) _ _ c
      (S.v780494 n (j + 1)).hom.1 c0 k _ _ b c' hb.symm y z
    exact (a.at n).mk_rep.symm.trans (((Projectivization.mk_eq_mk_iff' _ _ _ _ _).2 ⟨w, hw.symm⟩).symm.trans (a'.at n).mk_rep)
  · refine (eventually_congr ((S.w454079 A B).mono fun n x => by rw [x, map_mul, w339601])).trans ?_
    rw [Ultrafilter.eventually_or, Ultrafilter.eventually_or, eventually_and, ← w044465, ← w044465]; rfl
  · filter_upwards [w271599 j A h, w062783 S j a, w709680 x] with n p q w
    rw [q]; exact ⟨(p _).2 w, (p _).1⟩
  · obtain ⟨s, hs⟩ := w938646 S f A B
    obtain ⟨c₀, w991681⟩ := w991681 s
    have w460362 : ∀ v, IsRelPrime (f.pull^[v] A) (f.pull^[v] B) := fun v => by
      induction v with
      | zero => exact r
      | succ v ih => simp only [Function.iterate_succ_apply']; exact (w073250.1 _ _ f).2 _ _ ih
    refine mono _ _ _ (fun x y => (((S.v754373.1 y.1).and (S.v754373.1 y.2)).and (v176317 S j x)).mono fun n w =>
      w.2 ▸ w.1) (w226739 S hf u (fun j => (ln j).mono fun _ => And.left) (fun v j n x => eval (v749107 (S.ι n j) x.rep)
        (S.v888293 n (f.pull^[v] A)) = 0 ∧ eval (v749107 (S.ι n j) x.rep) (S.v888293 n (f.pull^[v] B)) = 0) c₀ (fun v j =>
        ((w991681 _ _ _ (fun n => S.v780494 n j) (w627172 j) _ (w096168 (w357546 v a)) (hs v).1).1 _ (w096168 (w357546 v b)) (hs v).2
          (v472061 (w460362 v))).mono fun n w => w.imp fun T y => ⟨y.1, fun x z => y.2 x z.1 z.2⟩) (fun v j => ?_) j)
    simp only [Function.iterate_succ_apply']
    exact ((w337609 j _ (w357546 v a)).and (w337609 j _ (w357546 v b))).mono fun n w x => And.imp (w.1 x) (w.2 x)
  · obtain ⟨s, hs⟩ := w938646 S f H H
    obtain ⟨c₀, w991681⟩ := w991681 s
    have w857491 : ∀ v (A : w704041 S.v760515 2), (f.pow v).pull A = f.pull^[v] A := fun v => by
      induction v with
      | zero => exact f.w205282
      | succ v ih => exact fun A => (E291425.v838904.w603443 _ _ A).trans (ih _)
    refine w226739 S hf u (fun j => (ln j).mono fun _ => And.left) (fun v j n x => w629898 (bind₁ (S.ι n j)
      (S.v888293 n (f.pull^[v] H))) x.rep) c₀ (fun v j => (w991681 _ _ _ (fun n => S.v780494 n j) (w627172 j) _ (w096168 (w357546 v h)) (hs v).1).2
        (w996471 (w857491 v H ▸ q v))) (fun v j => ?_) j
    simp only [Function.iterate_succ_apply']
    exact (w271599 j _ (w357546 v h)).mono fun n w x => (w x).1

end w901613.w546555.U
