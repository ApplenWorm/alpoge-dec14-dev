import P.M54055

set_option autoImplicit false
set_option maxSynthPendingDepth 3

noncomputable section
namespace w018216.v568754
open Polynomial NumberField Finset Module Height
open Polynomial.Bivariate (swap)
open scoped Classical

private theorem w786106 {L : Type} [Field L] [NumberField L] (w : FinitePlace L) (s : Finset L) (a b : L → L)
    (h : ∀ k ∈ s, w (a k - b k) < w (b k)) : w (∏ k ∈ s, a k - ∏ k ∈ s, b k) < ∏ k ∈ s, w (b k) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert k s hk ih =>
    have ih := ih fun j hj => h j (mem_insert_of_mem hj)
    have hk' := h k (mem_insert_self _ _)
    have p : 0 < ∏ j ∈ s, w (b j) := (apply_nonneg w _).trans_lt ih
    have q : 0 < w (b k) := (apply_nonneg w _).trans_lt hk'
    have r : w (a k) ≤ w (b k) := by
      have := w.add_le (a k - b k) (b k)
      rwa [sub_add_cancel, max_eq_right hk'.le] at this
    rw [prod_insert hk, prod_insert hk, prod_insert hk, show a k * ∏ j ∈ s, a j - b k * ∏ j ∈ s, b j =
      a k * (∏ j ∈ s, a j - ∏ j ∈ s, b j) + (a k - b k) * ∏ j ∈ s, b j by ring]
    refine (w.add_le _ _).trans_lt (max_lt ?_ ?_)
    · rw [map_mul]; exact mul_lt_mul' r ih (apply_nonneg w _) q
    · rw [map_mul, map_prod]; exact mul_lt_mul_of_pos_right hk' p

theorem w547661 : w949068 := by
  intro L _ _ w G T f hd h0 hf
  obtain ⟨x, hx, hmax⟩ := exists_max_image T (fun j => w (G.eval j / ∏ k ∈ T.erase j, (j - k)))
    (card_pos.1 (by omega))
  refine ⟨x, hx, ?_⟩
  have hG := Lagrange.eq_interpolate (s := T) (v := id) (f := G) (Set.injOn_id _)
    (degree_le_natDegree.trans_lt (by exact_mod_cast hd))
  rw [Lagrange.interpolate_eq_sum] at hG
  have ev : ∀ z, G.eval z = ∑ j ∈ T, (G.eval j / ∏ k ∈ T.erase j, (j - k)) * ∏ k ∈ T.erase j, (z - k) := fun z => by
    conv_lhs => rw [hG]
    simp [eval_finsetSum, eval_prod]
  have pos : ∀ k ∈ T.erase x, 0 < w (x - k) := fun k hk =>
    FinitePlace.pos_iff.2 (sub_ne_zero.2 (ne_of_mem_erase hk).symm)
  have P0 : 0 < ∏ k ∈ T.erase x, w (x - k) := prod_pos pos
  have w289551 : 0 < w (G.eval x) := FinitePlace.pos_iff.2 (h0 x hx)
  have cl : ∀ k ∈ T.erase x, w (f x - k - (x - k)) < w (x - k) := fun k hk => by
    rw [sub_sub_sub_cancel_right]; exact hf x hx k (mem_of_mem_erase hk) (ne_of_mem_erase hk).symm
  have e : G.eval (f x) - G.eval x = ∑ j ∈ T, (G.eval j / ∏ k ∈ T.erase j, (j - k)) *
      (∏ k ∈ T.erase j, (f x - k) - ∏ k ∈ T.erase j, (x - k)) := by
    rw [ev (f x), ev x, ← sum_sub_distrib]
    exact sum_congr rfl fun j _ => (mul_sub _ _ _).symm
  rw [e]
  refine sum_induction _ (fun t => w t < w (G.eval x)) (fun a b ha hb => (w.add_le a b).trans_lt (max_lt ha hb))
    (by simpa using w289551) fun j hj => ?_
  have k₁ : w (∏ k ∈ T.erase j, (f x - k) - ∏ k ∈ T.erase j, (x - k)) < ∏ k ∈ T.erase x, w (x - k) := by
    by_cases w537968 : j = x
    · rw [w537968]; exact w786106 w _ _ _ cl
    · have w382937 : x ∈ T.erase j := mem_erase.2 ⟨fun h => w537968 h.symm, hx⟩
      have w353001 : j ∈ T.erase x := mem_erase.2 ⟨w537968, hj⟩
      rw [prod_eq_zero (f := fun k => x - k) w382937 (sub_self x), sub_zero, map_prod, ← mul_prod_erase _ _ w382937,
        ← mul_prod_erase _ _ w353001, erase_right_comm]
      refine mul_lt_mul_of_lt_of_le_of_nonneg_of_pos (hf x hx j hj fun h => w537968 h.symm)
        (prod_le_prod₀ (fun k _ => apply_nonneg w _) fun k hk => ?_) (apply_nonneg w _)
        (prod_pos fun k hk => pos k (mem_of_mem_erase hk))
      have := w.add_le (f x - k - (x - k)) (x - k)
      rwa [sub_add_cancel, max_eq_right (cl k (mem_of_mem_erase hk)).le] at this
  have k₂ := hmax j hj
  have k₃ : w (G.eval x / ∏ k ∈ T.erase x, (x - k)) = w (G.eval x) / ∏ k ∈ T.erase x, w (x - k) := by
    rw [map_div₀, map_prod]
  simp only [k₃] at k₂
  rw [map_mul, ← div_mul_cancel₀ (w (G.eval x)) P0.ne']
  exact mul_lt_mul' k₂ k₁ (apply_nonneg w _) (div_pos w289551 P0)

theorem w539007 : w727407 := by
  intro α Y rel n c hc hn hY h
  set w682678 := (Y ×ˢ Y).filter fun z => z.1 ≠ z.2 ∧ rel z.1 z.2 with w895930
  let d : α → ℕ := fun a => (w682678.filter fun z => z.1 = a).card + (w682678.filter fun z => z.2 = a).card
  have tot : ∑ a ∈ Y, d a = 2 * w682678.card := by
    rw [sum_add_distrib, 
      ← card_eq_sum_card_fiberwise (f := Prod.fst) (s := w682678) (t := Y) fun z hz => (mem_product.1 (mem_filter.1 hz).1).1,
      ← card_eq_sum_card_fiberwise (f := Prod.snd) (s := w682678) (t := Y) fun z hz => (mem_product.1 (mem_filter.1 hz).1).2,
      two_mul]
  set w135607 := Y.filter fun a => 8 * c * d a < n with w285542
  obtain ⟨ind, hi⟩ : ∃ ind : Finset α → Prop, ∀ I, ind I ↔ ∀ x ∈ I, ∀ a ∈ I, ¬ (x ≠ a ∧ rel x a) := ⟨_, fun _ => Iff.rfl⟩
  obtain ⟨I, hI, hmax⟩ := exists_max_image (w135607.powerset.filter ind) card ⟨∅, by simp [hi]⟩
  obtain ⟨w410011, hind⟩ := mem_filter.1 hI
  rw [mem_powerset] at w410011
  rw [hi] at hind
  have hIc : I.card ≤ c := by
    by_contra hc'
    obtain ⟨T, hT, w236722⟩ := exists_subset_card_eq (show c + 1 ≤ I.card by omega)
    obtain ⟨x, hx, a, ha, hr⟩ := h T (hT.trans (w410011.trans (filter_subset _ _))) w236722
    exact hind x (hT hx) a (hT ha) hr
  have cover : w135607 ⊆ I ∪ I.biUnion fun a =>
      (w682678.filter fun z => z.1 = a).image Prod.snd ∪ (w682678.filter fun z => z.2 = a).image Prod.fst := by
    intro y hy
    by_contra hn'
    simp only [mem_union, mem_biUnion, not_or, not_exists, not_and] at hn'
    have w315501 := (mem_filter.1 hy).1
    have := hmax (insert y I) (mem_filter.2 ⟨mem_powerset.2 (insert_subset hy w410011), (hi _).2 fun x hx' a ha' hr => by
      rcases mem_insert.1 hx' with rfl | hx <;> rcases mem_insert.1 ha' with rfl | ha
      · exact hr.1 rfl
      · exact (hn'.2 a ha).2 (mem_image.2 ⟨(x, a), mem_filter.2 ⟨mem_filter.2
          ⟨mem_product.2 ⟨w315501, (mem_filter.1 (w410011 ha)).1⟩, hr⟩, rfl⟩, rfl⟩)
      · exact (hn'.2 x hx).1 (mem_image.2 ⟨(x, a), mem_filter.2 ⟨mem_filter.2
          ⟨mem_product.2 ⟨(mem_filter.1 (w410011 hx)).1, w315501⟩, hr⟩, rfl⟩, rfl⟩)
      · exact hind x hx a ha hr⟩)
    rw [card_insert_of_notMem hn'.1] at this
    omega
  have a₁ : w135607.card ≤ I.card + ∑ a ∈ I, d a :=
    (card_le_card cover).trans ((card_union_le _ _).trans (Nat.add_le_add_left (card_biUnion_le.trans
      (sum_le_sum fun a _ => (card_union_le _ _).trans (Nat.add_le_add card_image_le card_image_le))) _))
  have a₂ : 8 * ∑ a ∈ I, d a ≤ n := by
    refine Nat.le_of_mul_le_mul_left ?_ hc
    calc c * (8 * ∑ a ∈ I, d a) = ∑ a ∈ I, 8 * c * d a := by rw [← mul_sum]; ring
      _ ≤ ∑ _a ∈ I, n := sum_le_sum fun a ha => (mem_filter.1 (w410011 ha)).2.le
      _ ≤ c * n := by rw [sum_const, smul_eq_mul]; exact Nat.mul_le_mul_right _ hIc
  have a₃ := card_filter_add_card_filter_not (s := Y) fun a => 8 * c * d a < n
  rw [← w285542] at a₃
  set w650212 := Y.filter fun a => ¬ 8 * c * d a < n with w534596
  have a₄ : w650212.card * n ≤ 8 * c * (2 * w682678.card) :=
    calc w650212.card * n = ∑ _a ∈ w650212, n := by rw [sum_const, smul_eq_mul]
      _ ≤ ∑ a ∈ w650212, 8 * c * d a := sum_le_sum fun a ha => not_lt.1 (mem_filter.1 ha).2
      _ ≤ ∑ a ∈ Y, 8 * c * d a := sum_le_sum_of_subset (filter_subset _ _)
      _ = _ := by rw [← mul_sum, tot]
  calc n ^ 2 = n * n := sq n
    _ ≤ 4 * w650212.card * n := Nat.mul_le_mul_right _ (by omega)
    _ ≤ 4 * (8 * c * (2 * w682678.card)) := by rw [mul_assoc]; exact Nat.mul_le_mul_left _ a₄
    _ = _ := by ring

theorem w566511 : w047994 → w878839 := by
  intro p1 L ι _ _ w p D M ν I t hp hw hM h0 hD hν
  have wp : 0 < w (p : L) := FinitePlace.pos_iff.2 (Nat.cast_ne_zero.2 hp.ne_zero)
  have hl : 0 < -Real.log (w (p : L)) := neg_pos.2 (Real.log_neg wp hw)
  set l := -Real.log (w (p : L)) with hl'
  have M0 : (0 : ℝ) < M := by exact_mod_cast hM
  let a : ι → ℝ := fun i => D * Real.log (w (t i)) / l
  have wt : ∀ i ∈ I, 0 < w (t i) := fun i hi => FinitePlace.pos_iff.2 (h0 i hi)
  have w938749 : ∀ i ∈ I, ∀ j ∈ I, w (t i) < w (t j) → a i + 1 ≤ a j := by
    intro i hi j hj hlt
    have h := (p1 L w p hp hw).2 D _ (hD i hi j hj) (by rw [map_div₀, div_lt_one (wt j hj)]; exact hlt)
    rw [map_div₀] at h
    have := Real.log_le_log (pow_pos (div_pos (wt i hi) (wt j hj)) _) h
    rw [Real.log_pow, Real.log_div (wt i hi).ne' (wt j hj).ne'] at this
    simp only [a]
    rw [div_add_one hl.ne', div_le_div_iff_of_pos_right hl]
    linarith
  have w305471 : (I.filter fun i => |a i| ≤ M).card ≤ ν * (2 * M + 1) := by
    refine (card_le_mul_card_image_of_maps_to (f := fun i => ⌊a i⌋) (t := Icc (-M : ℤ) M) (fun i hi => ?_) ν
      fun b _ => ?_).trans (le_of_eq ?_)
    · obtain ⟨h₁, h₂⟩ := abs_le.1 (mem_filter.1 hi).2
      exact mem_Icc.2 ⟨Int.le_floor.2 (by push_cast; exact h₁), by exact_mod_cast (Int.floor_le _).trans h₂⟩
    · rcases ((I.filter fun i => |a i| ≤ M).filter fun i => ⌊a i⌋ = b).eq_empty_or_nonempty with e | ⟨i, hi⟩
      · rw [e]; simp
      · have hi' := (mem_filter.1 (mem_filter.1 hi).1).1
        refine le_trans (card_le_card fun j hj => ?_) (hν i hi')
        have hj' := (mem_filter.1 (mem_filter.1 hj).1).1
        have := abs_lt.1 (Int.abs_sub_lt_one_of_floor_eq_floor ((mem_filter.1 hj).2.trans (mem_filter.1 hi).2.symm))
        refine mem_filter.2 ⟨hj', le_antisymm (not_lt.1 fun h => ?_) (not_lt.1 fun h => ?_)⟩
        · linarith [w938749 i hi' j hj' h]
        · linarith [w938749 j hj' i hi' h]
    · rw [Int.card_Icc]; congr 1; omega
  have w278090 : ((I.filter fun i => ¬ |a i| ≤ M).card : ℝ) * l ≤ D / M * ∑ i ∈ I, |Real.log (w (t i))| := by
    rw [mul_sum, ← nsmul_eq_mul, ← sum_const]
    refine (sum_le_sum fun i hi => ?_).trans
      (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => by positivity)
    have := not_le.1 (mem_filter.1 hi).2
    simp only [a] at this
    rw [abs_div, abs_mul, abs_of_pos hl, Nat.abs_cast, lt_div_iff₀ hl] at this
    rw [div_mul_eq_mul_div, le_div_iff₀ M0]
    linarith
  have sp : (I.card : ℝ) = (I.filter fun i => |a i| ≤ M).card + (I.filter fun i => ¬ |a i| ≤ M).card := by
    exact_mod_cast (card_filter_add_card_filter_not (s := I) fun i => |a i| ≤ M).symm
  have w040689 : ((I.filter fun i => |a i| ≤ M).card : ℝ) ≤ ν * (2 * M + 1) := by exact_mod_cast w305471
  rw [sp]
  nlinarith

theorem w924752 : w308220 := by
  intro L _ _ S t
  have w755921 : ∀ t : L, t ≠ 0 → ∑ w ∈ S, Real.posLog (w t) ≤ logHeight₁ t := by
    intro t ht
    have fin := FinitePlace.hasFiniteMulSupport (K := L) ht
    rw [NumberField.logHeight₁_eq, finsum_eq_sum_of_support_subset (s := S ∪ fin.toFinset)]
    · exact le_add_of_nonneg_of_le (sum_nonneg fun v _ => mul_nonneg (Nat.cast_nonneg _) Real.posLog_nonneg)
        (sum_le_sum_of_subset_of_nonneg subset_union_left fun _ _ _ => Real.posLog_nonneg)
    · intro w hw
      refine mem_coe.2 (mem_union_right _ (fin.mem_toFinset.2 fun h => hw ?_))
      simp only at h ⊢
      rw [h, Real.posLog_one]
  by_cases ht : t = 0
  · simp [ht]
  have a := w755921 t ht
  have b := w755921 t⁻¹ (inv_ne_zero ht)
  rw [logHeight₁_inv] at b
  have : ∑ w ∈ S, |Real.log (w t)| ≤ ∑ w ∈ S, (Real.posLog (w t) + Real.posLog (w t⁻¹)) := sum_le_sum fun w _ => by
    rw [map_inv₀, ← Real.posLog_sub_posLog_inv (x := w t)]
    exact abs_le.2 ⟨by linarith [Real.posLog_nonneg (x := w t)], by linarith [Real.posLog_nonneg (x := (w t)⁻¹)]⟩
  rw [sum_add_distrib] at this
  linarith

end w018216.v568754
