module

public import P.M89238
import P.M36620

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w357961
open w903466 v767560 w081155
set_option warn.classDefReducibility false
set_option linter.unusedSectionVars false
universe u

variable {K : Type} [Field K] {M : w322504.{u} K} {ρ κ : Type} [Fintype ρ] [Fintype κ]

theorem w694990 {N : Type} [w855532 N] [DecidableEq N] (F : w142571 N → M.F) (s : w911996 N ρ κ) :
    w445076 F s = w083718 s.v (fun i => F (s.x i)) s.β := by
  rw [w445076, dite_eq_left (Finite.of_fintype ρ), Subsingleton.elim (Fintype.ofFinite ρ) ‹_›]
  rfl

section
variable [DecidableEq ρ] {v : Matrix ρ κ ℤ} (hm : M.v296260 = 1) (w573381 : w803745 v)
include hm w573381
theorem w356496 (y : κ → M.F) (β : κ → ℝ) : Integrable (w704412 v y β) :=
  w619263 hm w573381 y β ▸ w560912.w038903 _
theorem w754730 (y : κ → M.F) (β : κ → ℝ) : w083718 v y β = w083718 v (fun i => (y i).v933416 (β i)) 0 := by
  rw [w076941 hm w573381, w076941 hm w573381]
  congr 1
  ext1
  funext b
  simp only [w051043, w560912.w328518, Pi.zero_apply, sub_zero]
private theorem w961746 (y y' : κ → M.F) (β : κ → ℝ) : w083718 v y β - w083718 v y' β ≤ ∑ i, dist (y i) (y' i) := by
  have int : ∀ i, Integrable fun b => w919496.rel ((y i).step (b - β i)) ((y' i).step (b - β i)) := fun i =>
    w560912.w685910 ((y i).v933416 (β i)) ((y' i).v933416 (β i))
  calc w083718 v y β - w083718 v y' β = ∫ b, (w704412 v y β b - w704412 v y' β b) :=
        (integral_sub (w356496 hm w573381 y β) (w356496 hm w573381 y' β)).symm
    _ ≤ ∫ b, ∑ i, w919496.rel ((y i).step (b - β i)) ((y' i).step (b - β i)) :=
        integral_mono ((w356496 hm w573381 y β).sub (w356496 hm w573381 y' β))
          (integrable_finsetSum _ fun i _ => int i)
          fun b => (sub_sub_sub_cancel_right _ _ _).trans_le (w665935 v _ _)
    _ ≤ ∑ i, dist (y i) (y' i) := by
        rw [integral_finsetSum _ fun i _ => int i]
        refine Finset.sum_le_sum fun i _ => ?_
        rw [← w560912.w600814 (y i) (y' i) (β i)]
        exact w560912.w756970 (L := M.Sub Unit) hm ((y i).v933416 (β i)) ((y' i).v933416 (β i))
theorem w292165 (y y' : κ → M.F) (β : κ → ℝ) : |w083718 v y β - w083718 v y' β| ≤ ∑ i, dist (y i) (y' i) :=
  abs_sub_le_iff.2 ⟨w961746 hm w573381 y y' β, by simpa only [dist_comm] using w961746 hm w573381 y' y β⟩
theorem w564987 (ξ : ℝ≥0) (y : κ → M.F) (β : κ → ℝ) :
    w083718 v (fun i => ξ • y i) (fun i => ξ * β i) = ξ * w083718 v y β := by
  rw [w076941 hm w573381, w076941 hm w573381, w509397, w560912.w064075]
theorem w671240 (y : κ → M.F) : ConvexOn ℝ Set.univ (w083718 v y) := by
  refine convexOn_iff_forall_pos.2 ⟨convex_univ, fun β _ β' _ s t hs ht hst => ?_⟩
  lift s to ℝ≥0 using hs.le
  lift t to ℝ≥0 using ht.le
  have le := w560912.w661957
    (w337123 w573381 y β β' (NNReal.coe_pos.1 hs).ne' (NNReal.coe_pos.1 ht).ne' hst)
  rwa [w560912.w115079, w560912.w064075, w560912.w064075, ← w076941 hm, ← w076941 hm, ← w076941 hm] at le
end

theorem w636193 (hm : M.v296260 = 1) (y y' : M.F) (ϑ : ℝ) :
    w083718 (fun (_ : Unit) (_ : Bool) => 1) (fun b => if b then y' else y) (fun b => if b then ϑ else 0) =
      ∫ p, max p.1 (p.2 + ϑ) ∂w560912.w663959 y y' := by
  have w573381 : w803745 (fun (_ : Unit) (_ : Bool) => (1 : ℤ)) := fun _ => ⟨true, fun _ => rfl⟩
  have w872269 : ∀ U : M.Sub Unit, v747052.Sub.v345744 (fun _ : Unit => ((1 : ℤ) : K)) U = U := fun U =>
    (congrArg U.map (by ext; simp)).trans (v747052.Sub.v117787 U)
  have w766448 : Measurable fun p : ℝ × ℝ => max p.1 (p.2 + ϑ) := by fun_prop
  rw [w076941 hm w573381, w560912.v463997, w560912.w556583 _ (μ := (w560912.w663959 y y').map fun p => max p.1 (p.2 + ϑ)) fun b => ?_,
    integral_map w766448.aemeasurable (by fun_prop)]
  have step : (w830773 w573381 (fun b => if b then y' else y) fun b => if b then ϑ else 0).step b =
      y'.step (b - ϑ) ⊔ y.step b := by
    refine (w051043 w573381 _ _ b).trans ?_
    simp only [w104239, w872269, iSup_bool_eq, ite_true, Bool.false_eq_true, ite_false, sub_zero]
  have pre : (fun p : ℝ × ℝ => max p.1 (p.2 + ϑ)) ⁻¹' Set.Ici b =
      Set.Ici b ×ˢ Set.univ ∪ Set.univ ×ˢ Set.Ici (b - ϑ) := by
    ext p
    simp
  have union := measureReal_union_add_inter (μ := w560912.w663959 y y') (s := Set.Ici b ×ˢ Set.univ)
    (t := Set.univ ×ˢ Set.Ici (b - ϑ)) (MeasurableSet.univ.prod measurableSet_Ici)
  rw [Set.prod_inter_prod, Set.inter_univ, Set.univ_inter, w560912.w076839, w560912.w229428,
    w560912.w509481] at union
  rw [map_measureReal_apply w766448 measurableSet_Ici, pre, step, sup_comm]
  linarith [w919496.w391512 (y.step b) (y'.step (b - ϑ))]
theorem w933597 [DecidableEq ρ] (hm : M.v296260 = 1) (y : ρ → M.F) (β : ρ → ℝ) :
    w083718 (1 : Matrix ρ ρ ℤ) y β = ∑ j, ((y j).v463997 + β j) := by
  have e : ∀ j, (y j).v463997 + β j = ((y j).v933416 (β j)).v463997 := fun j => by
    rw [w560912.w669734, show v296260 (M.Sub Unit) = 1 from hm, mul_one]
  simp only [e]
  simp only [w560912.w740753]
  rw [← integral_finsetSum _ fun j _ => w560912.w038903 _]
  refine integral_congr_ae (.of_forall fun b => ?_)
  simp only [w704412, w788181, Finset.sum_sub_distrib, show v296260 (M.Sub Unit) = 1 from hm]
  congr 1
  split_ifs <;> simp

theorem w887277 {I : Type*} (l : Filter I) {A : Type} (M : I → w322504.{u} K) (hM : ∀ i, (M i).v296260 = 1)
    (y : ∀ i, A → (M i).F) (N : w322504.{u} K) (hN : N.v296260 = 1) (z : A → N.F) (w173738 : ∀ a b, (z a).v008408 {b} = 0)
    (h : ∀ {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] (v : Matrix ρ κ ℤ) (a : κ → Option A) (β : κ → ℝ),
      w803745 v → Tendsto (fun i => w083718 v (fun k => (a k).elim 0 (y i)) β) l
        (𝓝 (w083718 v (fun k => (a k).elim 0 z) β)))
    (v : Matrix ρ κ ℤ) (a : κ → Option (A × ℝ)) :
    Tendsto (fun i => w322504.w553964 (w104239 v fun k => (a k).elim ⊤ (w137331 (y i)))) l
      (𝓝 (w322504.w553964 (w104239 v fun k => (a k).elim ⊤ (w137331 z)))) := by
  classical
  let β : κ → ℝ := fun k => (a k).elim 1 fun p => -p.2
  let a' : κ ⊕ ρ → Option A := Sum.elim (fun k => (a k).map Prod.fst) fun _ => none
  have read : ∀ {P : w322504.{u} K} (x : A → P.F), w322504.w553964 (w104239 v fun k => (a k).elim ⊤ (w137331 x)) =
      w917990 v (fun k => (a' (.inl k)).elim 0 x) β 0 := fun x => by
    rw [w917990]
    congr 2
    funext k
    rcases hk : a k with _ | p <;> simp [β, a', hk, w137331, w560912.w767154]
  simp only [read]
  refine w041666 (fun i => w168976 _ _ _) (w168976 _ _ _)
    (w143451 _ _ _ fun k => ?_) fun s t => ?_
  · rcases hk : a k with _ | p
    · refine (continuousAt_const (y := val (⊤ : N.Sub Unit))).congr ?_
      filter_upwards [gt_mem_nhds (show 0 - β k < 0 by simp [β, hk])] with c hc
      simp [a', hk, w560912.w767154, hc.le]
    · exact w560912.w844834 _ (by simpa [a', hk] using w173738 _ _)
  · simp only [fun i => w561746 (hM i) v (y := fun k => (a' k).elim 0 (y i)) (fun _ => rfl),
      w561746 hN v (y := fun k => (a' k).elim 0 z) fun _ => rfl]
    exact ((h _ a' _ (w060065 v)).sub (h _ a' _ (w060065 v))).const_sub _

section Laws
variable {N : Type} [w855532 N] [DecidableEq N] {M : w322504.{u} ℚ} (hm : M.v296260 = 1) (Q : w142571 N → Prop)
  (F : w142571 N → M.F)
include hm
omit hm [Fintype κ] [DecidableEq N] in
private theorem w859799 {ρ' κ' : Type} [Fintype ρ'] (t : Matrix (ρ ⊕ ρ') (κ ⊕ κ') ℤ) (s : w911996 N ρ κ)
    (s' : w911996 N ρ' κ') (b : ℝ) : w704412 t (fun i => F (Sum.elim s.x s'.x i)) (Sum.elim s.β s'.β) b =
      w704412 s.v (fun i => F (s.x i)) s.β b + w704412 s'.v (fun i => F (s'.x i)) s'.β b +
        (w322504.w553964 (w104239 t fun i => (F (Sum.elim s.x s'.x i)).step (b - Sum.elim s.β s'.β i)) -
          (w322504.w553964 (w104239 s.v fun i => (F (s.x i)).step (b - s.β i)) +
            w322504.w553964 (w104239 s'.v fun i => (F (s'.x i)).step (b - s'.β i)))) := by
  simp only [w704412, Fintype.card_sum, Nat.cast_add]
  split_ifs <;> ring
theorem w081485 {ρ' κ' : Type} [DecidableEq ρ] [Fintype ρ'] [DecidableEq ρ'] [Fintype κ'] (s : w911996 N ρ κ)
    (s' : w911996 N ρ' κ') (h : s.v225906 Q) (h' : s'.v225906 Q) :
    w445076 F (s.v078602 s') = w445076 F s + w445076 F s' := by
  rw [w694990, w694990, w694990, w083718, w083718, w083718,
    ← integral_add (w356496 hm h.2 _ _) (w356496 hm h'.2 _ _)]
  refine integral_congr_ae (.of_forall fun b => (w859799 F _ s s' b).trans ?_)
  rw [show (s.v078602 s').v = Matrix.fromBlocks s.v 0 0 s'.v from rfl, w486678]
  simp
theorem w476478 {ρ' κ' : Type} [DecidableEq ρ] [Fintype ρ'] [DecidableEq ρ'] [Fintype κ'] (s : w911996 N ρ κ)
    (s' : w911996 N ρ' κ') (p : Matrix ρ' ρ ℤ) (p' : Matrix ρ ρ' ℤ) (q : Matrix κ κ' ℤ) (h : s.v225906 Q)
    (h' : s'.v225906 Q) (e : p * p' = 1) (e' : p' * p = 1) (w573381 : s'.v = p * s.v * q)
    (hq : ∀ i i', q i i' ≠ 0 → s.x i = s'.x i' ∧ s'.β i' ≤ s.β i) : w445076 F s' ≤ w445076 F s := by
  have card : (Fintype.card ρ' : ℝ) = Fintype.card ρ := by
    have := Matrix.trace_mul_comm p p'
    rw [e, e', Matrix.trace_one, Matrix.trace_one] at this
    exact_mod_cast this
  rw [w694990, w694990]
  refine integral_mono (w356496 hm h'.2 _ _) (w356496 hm h.2 _ _) fun b => ?_
  rw [w704412, w704412, card, w573381, Matrix.mul_assoc, ← w859312]
  refine sub_le_sub_right ((w300050 _ _).trans (w168669 (w545366 _ _ fun i i' w713276 => ?_))) _
  rw [(hq i i' w713276).1]
  exact (F (s'.x i')).anti (sub_le_sub_left (hq i i' w713276).2 b)
theorem w290060 {ρ' κ' : Type} [DecidableEq ρ] [Fintype ρ'] [DecidableEq ρ'] [Fintype κ'] (s : w911996 N ρ κ)
    (w : Matrix ρ κ' ℤ) (s' : w911996 N ρ' κ') (h : s.v225906 Q) (h' : s'.v225906 Q) (h'' : (s.v108763 w s').v225906 Q) :
    w445076 F (s.v078602 s') ≤ w445076 F (s.v108763 w s') := by
  rw [w081485 hm Q F s s' h h', w694990, w694990, w694990, w083718, w083718, w083718,
    ← integral_add (w356496 hm h.2 _ _) (w356496 hm h'.2 _ _)]
  refine integral_mono ((w356496 hm h.2 _ _).add (w356496 hm h'.2 _ _))
    (w356496 hm h''.2 _ _) fun b => le_of_le_of_eq ?_ (w859799 F _ s s' b).symm
  exact le_add_of_nonneg_right (sub_nonneg.2 (w651768 s.v w s'.v
    fun i => (F (Sum.elim s.x s'.x i)).step (b - Sum.elim s.β s'.β i)))
theorem w521938 [DecidableEq ρ] (s : w911996 N ρ κ) (c : ℝ) (h : s.v225906 Q) :
    w445076 F (s.w232864 fun i => s.β i + c) = w445076 F s + Fintype.card ρ * c := by
  have w573381 : w803745 s.v := h.2
  rw [w694990, w694990, w076941 hm w573381, mul_comm, ← w414012 hm, ← w560912.w669734, ← w432903]
  exact w076941 hm w573381 _ _
theorem w208576 [DecidableEq κ] (s : w911996 N ρ κ) (i : κ) (q : ℤ) (hq : q ≠ 0) :
    w445076 F (s.w680292 i q 0) = w445076 F s := by
  rw [w694990, w694990]
  refine integral_congr_ae (.of_forall fun b => ?_)
  simp only [w704412, w104239, w911996.w680292, add_zero, ite_self]
  congr 2
  refine iSup_congr fun i' => ?_
  split_ifs
  · simpa only [Int.cast_mul] using w842269 (Int.cast_ne_zero.2 hq) _ _
  · rfl
end Laws

end w357961
