import P.M36082

noncomputable section

open w439130.V NumberField Height Function
open scoped Real

namespace w439130.w733592.w244784

theorem w913780 {F : Type} [Field F] [NumberField F] (w : FinitePlace F) {x : F}
    (hx : x ≠ 0) : ∃ k : ℤ, w x = (Ideal.absNorm w.maximalIdeal.asIdeal : ℝ) ^ k := by
  have h0 : (w.maximalIdeal.valuation F) x ≠ 0 := by simpa using hx
  refine ⟨(WithZero.unzero h0).toAdd, ?_⟩
  rw [← FinitePlace.norm_embedding_eq, FinitePlace.norm_embedding',
    WithZeroMulInt.toNNReal_neg_apply _ h0]
  push_cast
  rfl

theorem w174214 {α F : Type} [Finite α] [Field F] [NumberField F]
    (x : α → F) (hx : ∀ a, x a ≠ 0) : {w : FinitePlace F | ∃ a, w (x a) ≠ 1}.Finite := by
  have : {w : FinitePlace F | ∃ a, w (x a) ≠ 1} =
      ⋃ a, mulSupport fun w : FinitePlace F => w (x a) := by
    ext; simp [mulSupport]
  rw [this]
  exact Set.finite_iUnion fun a => FinitePlace.hasFiniteMulSupport (hx a)

theorem w054495 {F : Type} [Field F] [NumberField F] (w : FinitePlace F)
    {x : F} (hx : x ≠ 0) :
    Real.log (w x) + (if w x ≠ 1 then Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) else 0) ≤
      2 * log⁺ (w x) := by
  obtain ⟨k, hk⟩ := w913780 w hx
  have hN : (1 : ℝ) < Ideal.absNorm w.maximalIdeal.asIdeal := by
    exact_mod_cast HeightOneSpectrum.one_lt_absNorm w.maximalIdeal
  have hL : 0 < Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) := Real.log_pos hN
  have w463900 : Real.log (w x) = k * Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) := by
    rw [hk, Real.log_zpow]
  have hle : Real.log (w x) ≤ log⁺ (w x) := by rw [Real.posLog_apply]; exact le_max_right _ _
  have hpos : 0 ≤ log⁺ (w x) := Real.posLog_nonneg
  split_ifs with h
  · have w532320 : k ≠ 0 := by rintro rfl; simp [hk] at h
    rcases lt_or_gt_of_ne w532320 with hneg | w842435
    · have : (k : ℝ) ≤ -1 :=    by exact_mod_cast Int.le_sub_one_of_lt hneg
      nlinarith
    · have : (1 : ℝ) ≤ k :=     by exact_mod_cast w842435
      nlinarith
  · linarith

open Classical in
theorem w472071 {F ι ι' κ : Type} [Field F] [NumberField F] [Fintype κ]
    (w : FinitePlace F) (u : ι → F) (u' : ι' → F) (s : κ → F) (c : ℝ) (hc : 0 ≤ c)
    (h : ∀ i', (∃ i, u i = u' i') ∨ ∃ l, s l = u' i') :
    (if ∃ i', w (u' i') ≠ 1 then c else 0) ≤
      (if ∃ i, w (u i) ≠ 1 then c else 0) + ∑ l, if w (s l) ≠ 1 then c else 0 := by
  have hnn : ∀ l, 0 ≤ if w (s l) ≠ 1 then c else 0 := fun l => by split_ifs <;> simp [hc]
  have hsum : 0 ≤ ∑ l, (if w (s l) ≠ 1 then c else 0) := Finset.sum_nonneg fun l _ => hnn l
  by_cases h1 : ∃ i', w (u' i') ≠ 1
  · rw [ite_eq_left h1]
    obtain ⟨i', hi'⟩ := h1
    rcases h i' with ⟨i, hi⟩ | ⟨l, hl⟩
    · rw [ite_eq_left ⟨i, hi ▸ hi'⟩]; linarith
    · have := Finset.single_le_sum (fun l _ => hnn l) (Finset.mem_univ l)
      rw [ite_eq_left (hl ▸ hi')] at this
      split_ifs <;> linarith
  · rw [ite_eq_right h1]; split_ifs <;> linarith

open Classical in
theorem w302212 {F ι ι' κ : Type} [Field F] [NumberField F] [Fintype κ]
    (w : FinitePlace F) (x x' : F) (y : ι → F) (y' : ι' → F) (s : κ → F) (hs : ∀ l, s l ≠ 0)
    (hx : x = x' * ∏ l, s l) (hx0 : x ≠ 0) (h : ∀ i', (∃ i, y i = y' i') ∨ ∃ l, s l = y' i') :
    Real.log (w x) -
        (if ∃ i, w (y i) ≠ 1 then Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) else 0) ≤
      Real.log (w x') -
          (if ∃ i', w (y' i') ≠ 1 then Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) else 0) +
        ∑ l, 2 * log⁺ (w (s l)) := by
  have hx' : x' ≠ 0 := left_ne_zero_of_mul (hx ▸ hx0)
  have w463900 : Real.log (w x) = Real.log (w x') + ∑ l, Real.log (w (s l)) := by
    rw [hx, map_mul, map_prod, Real.log_mul (FinitePlace.pos_iff.mpr hx').ne',
      Real.log_prod fun l _ => (FinitePlace.pos_iff.mpr (hs l)).ne']
    exact Finset.prod_ne_zero_iff.mpr fun l _ => (FinitePlace.pos_iff.mpr (hs l)).ne'
  have hL : 0 ≤ Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) := Real.log_natCast_nonneg _
  have h4 := w472071 w y y' s _ hL h
  have h3 : ∑ l, (Real.log (w (s l)) +
      (if w (s l) ≠ 1 then Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) else 0)) ≤
      ∑ l, 2 * log⁺ (w (s l)) :=
    Finset.sum_le_sum fun l _ => w054495 w (hs l)
  rw [Finset.sum_add_distrib] at h3
  linarith

theorem w907334 {F κ : Type} [Field F] [Fintype κ] (v : InfinitePlace F)
    (x x' : F) (s : κ → F) (hs : ∀ l, s l ≠ 0) (hx : x = x' * ∏ l, s l) (hx0 : x ≠ 0) :
    (v.mult : ℝ) * Real.log (v x) ≤
      v.mult * Real.log (v x') + ∑ l, (v.mult : ℝ) * log⁺ (v (s l)) := by
  have hx' : x' ≠ 0 := left_ne_zero_of_mul (hx ▸ hx0)
  have w463900 : Real.log (v x) = Real.log (v x') + ∑ l, Real.log (v (s l)) := by
    rw [hx, map_mul, map_prod, Real.log_mul (v.pos_iff.mpr hx').ne',
      Real.log_prod fun l _ => (v.pos_iff.mpr (hs l)).ne']
    exact Finset.prod_ne_zero_iff.mpr fun l _ => (v.pos_iff.mpr (hs l)).ne'
  have h : ∑ l, Real.log (v (s l)) ≤ ∑ l, log⁺ (v (s l)) := Finset.sum_le_sum fun l _ => by
    rw [Real.posLog_apply]; exact le_max_right _ _
  rw [w463900, ← Finset.mul_sum]
  have : (0 : ℝ) ≤ v.mult := Nat.cast_nonneg _
  nlinarith

open Classical in
theorem w328724 {F B ι ι' κ : Type} [Field F] [NumberField F] [Finite B] [Finite ι]
    [Finite ι'] [Fintype κ] (j j' : B → F) (u : B → ι → F) (u' : B → ι' → F) (s : κ → F)
    (hs : ∀ l, s l ≠ 0) (hj : ∀ β, j β ≠ 0) (hu : ∀ β i, u β i ≠ 0)
    (hj' : ∀ β, j β = j' β * ∏ l, s l)
    (hsub : ∀ β i', (∃ i, u β i = u' β i') ∨ ∃ l, s l = u' β i') (a : InfinitePlace F → B)
    (b : FinitePlace F → B) :
    w449595 j u a b ≤ w449595 j' u' a b + 2 * ∑ l, logHeight₁ (s l) := by
  have hj'0 : ∀ β, j' β ≠ 0 := fun β => left_ne_zero_of_mul (hj' β ▸ hj β)
  have hu' : ∀ β i', u' β i' ≠ 0 := fun β i' => by
    rcases hsub β i' with ⟨i, hi⟩ | ⟨l, hl⟩
    · exact hi ▸ hu β i
    · exact hl ▸ hs l
  have hT := ((((w174214 j hj).union (w174214 j' hj'0)).union
    (w174214 (fun p : B × ι => u p.1 p.2) fun p => hu _ _)).union
    (w174214 (fun p : B × ι' => u' p.1 p.2) fun p => hu' _ _)).union
    (w174214 s hs)
  set S := hT.toFinset with hS
  have hout : ∀ w ∉ S, (∀ β, w (j β) = 1) ∧ (∀ β, w (j' β) = 1) ∧ (∀ β i, w (u β i) = 1) ∧
      (∀ β i', w (u' β i') = 1) ∧ ∀ l, w (s l) = 1 := by
    intro w hw
    simp only [hS, Set.Finite.mem_toFinset, Set.mem_union, Set.mem_ofPred_eq, not_or, not_exists,
      not_not, Prod.forall] at hw
    exact ⟨hw.1.1.1.1, hw.1.1.1.2, hw.1.1.2, hw.1.2, hw.2⟩
  have hf : support (fun w : FinitePlace F => Real.log (w (j (b w))) -
      if ∃ i, w (u (b w) i) ≠ 1 then Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) else 0) ⊆
      S := fun w hw => by_contra fun w945463 => mem_support.mp hw (by
    obtain ⟨h1, -, h3, -, -⟩ := hout w w945463
    simp [h1, h3])
  have hg : support (fun w : FinitePlace F => Real.log (w (j' (b w))) -
      if ∃ i', w (u' (b w) i') ≠ 1 then Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) else 0) ⊆
      S := fun w hw => by_contra fun w945463 => mem_support.mp hw (by
    obtain ⟨-, h2, -, h4, -⟩ := hout w w945463
    simp [h2, h4])
  have hh : ∀ l, support (fun w : FinitePlace F => log⁺ (w (s l))) ⊆ S :=
    fun l w hw => by_contra fun w945463 => mem_support.mp hw (by simp [(hout w w945463).2.2.2.2 l])
  have hH : ∀ l, logHeight₁ (s l) = ∑ v : InfinitePlace F, (v.mult : ℝ) * log⁺ (v (s l)) +
      ∑ w ∈ S, log⁺ (w (s l)) := fun l => by
    rw [NumberField.logHeight₁_eq, finsum_eq_sum_of_support_subset _ (hh l)]
  unfold w449595
  rw [finsum_eq_sum_of_support_subset _ hf, finsum_eq_sum_of_support_subset _ hg,
    Finset.sum_congr rfl fun l _ => hH l]
  have hinf := Finset.sum_le_sum fun v (_ : v ∈ Finset.univ) =>
    w907334 v (j (a v)) (j' (a v)) s hs (hj' _) (hj _)
  have hfin := Finset.sum_le_sum fun w (_ : w ∈ S) =>
    w302212 w (j (b w)) (j' (b w)) (u (b w)) (u' (b w)) s hs (hj' _) (hj _) (hsub _)
  rw [Finset.sum_add_distrib, Finset.sum_comm] at hinf hfin
  simp_rw [← Finset.mul_sum] at hfin
  have hnn : 0 ≤ ∑ l, ∑ v : InfinitePlace F, (v.mult : ℝ) * log⁺ (v (s l)) :=
    Finset.sum_nonneg fun l _ => Finset.sum_nonneg fun v _ =>
      mul_nonneg (Nat.cast_nonneg _) Real.posLog_nonneg
  rw [Finset.sum_add_distrib, mul_add]
  linarith

end w439130.w733592.w244784
