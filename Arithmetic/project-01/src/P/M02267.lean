import P.M76620

namespace w823596.w454763

open w686899 Polynomial

theorem w622797 {M : Type} [AddCommMonoid M] (g : ℕ → M) (n : ℕ) :
    ((List.range n).map g).sum = ∑ i ∈ Finset.range n, g i := by
  induction n with
  | zero => simp
  | succ n ih => rw [List.range_succ, Finset.sum_range_succ, ← ih]; simp

noncomputable def ev (f : List w340002) (z : w340002) : w340002 :=
  ((List.range f.length).map fun i => f.getD i 0 * z ^ i).sum

noncomputable def w455305 {R : Type} [Semiring R] (f : List R) : R[X] :=
  ∑ i ∈ Finset.range f.length, monomial i (f.getD i 0)

theorem w754443 {R : Type} [Semiring R] (f : List R) (i : ℕ) : (w455305 f).coeff i = f.getD i 0 := by
  simp only [w455305, finsetSum_coeff, coeff_monomial, Finset.sum_ite_eq', Finset.mem_range]
  split_ifs with h
  · rfl
  · rw [List.getD_eq_default _ _ (not_lt.1 h)]

theorem w801219 {R : Type} [Semiring R] (f : List R) : (w455305 f).natDegree ≤ f.length - 1 :=
  natDegree_le_iff_coeff_eq_zero.2 fun i hi => by
    rw [w754443, List.getD_eq_default _ _ (by omega)]

theorem w696953 {R : Type} [Semiring R] {f : List R} : w455305 f ≠ 0 ↔ ∃ a ∈ f, a ≠ 0 := by
  rw [← not_iff_not, not_not]
  push Not
  constructor
  · intro h a ha
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ha
    rw [← List.getD_eq_getElem _ 0 hi, ← w754443, h, coeff_zero]
  · intro h
    ext i
    rw [w754443, coeff_zero]
    by_cases hi : i < f.length
    · rw [List.getD_eq_getElem _ _ hi]
      exact h _ (List.getElem_mem hi)
    · rw [List.getD_eq_default _ _ (not_lt.1 hi)]

theorem w934367 (f : List w340002) (z : w340002) : (w455305 f).eval z = ev f z := by
  simp only [w455305, ev, eval_finsetSum, eval_monomial, w622797]

theorem v187811 (c : w340002) (L : List w340002) (z : w340002) :
    (C c * (L.map fun w => X - C w).prod).eval z = c * (L.map fun w => z - w).prod := by
  simp [eval_list_prod, Function.comp_def]

theorem w506139 {f L : List w340002} {c : w340002} (hc : c ≠ 0) (hL : L.length ≤ f.length)
    (h : ∀ i ∈ List.range (f.length + 1), ev f i = c * (L.map fun w => (i : w340002) - w).prod)
    (z : w340002) : z ∈ L ↔ ev f z = 0 := by
  have hd : (C c * (L.map fun w => X - C w).prod).natDegree ≤ f.length := by
    refine (natDegree_C_mul_le _ _).trans ((natDegree_list_prod_le _).trans (le_trans ?_ hL))
    simp [Function.comp_def]
  have : w455305 f = C c * (L.map fun w => X - C w).prod := by
    refine eq_of_degree_sub_lt_of_eval_index_eq (Finset.range (f.length + 1))
      (v := fun i : ℕ => (i : w340002)) Nat.cast_injective.injOn ?_ fun i hi => ?_
    · refine lt_of_le_of_lt degree_le_natDegree ?_
      have := natDegree_sub_le (w455305 f) (C c * (L.map fun w => X - C w).prod)
      have := w801219 f
      rw [Finset.card_range, Nat.cast_lt]
      omega
    · rw [w934367, v187811]
      exact h i (by simpa using hi)
  rw [← w934367, this, v187811]
  simp only [mul_eq_zero, hc, false_or, List.prod_eq_zero_iff, List.mem_map, sub_eq_zero]
  simp

theorem w626513 {f : List w340002} (hf : ∃ a ∈ f, a ≠ 0) : ∃ x : w340002 × List w340002, x.1 ≠ 0 ∧
    x.2.length ≤ f.length ∧
    ∀ i ∈ List.range (f.length + 1), ev f i = x.1 * (x.2.map fun w => (i : w340002) - w).prod := by
  have h0 := w696953.2 hf
  refine ⟨((w455305 f).leadingCoeff, (w455305 f).roots.toList), leadingCoeff_ne_zero.2 h0, ?_, fun i _ => ?_⟩
  · have := card_roots' (w455305 f)
    have := w801219 f
    simp only [Multiset.length_toList]
    omega
  · rw [← w934367, (IsAlgClosed.splits (w455305 f)).eval_eq_prod_roots]
    simp

variable [Primcodable w340002]

@[fun_prop] theorem w888505 [w064767] {A : Type} [Primcodable A] {f : A → List w340002} {z : A → w340002}
    (hf : Computable f) (hz : Computable z) : Computable fun a => ev (f a) (z a) := by
  unfold ev
  fun_prop

theorem w469537 [w064767] : ∃ R : List w340002 → List w340002, Computable R ∧
    ∀ f, (∃ a ∈ f, a ≠ 0) → ∀ z, z ∈ R f ↔ ev f z = 0 := by
  obtain ⟨F, h1, h2⟩ := w196189 (r := fun (f : List w340002) (x : w340002 × List w340002) =>
      (∃ a ∈ f, a ≠ 0) → x.1 ≠ 0 ∧ x.2.length ≤ f.length ∧
      ∀ i ∈ List.range (f.length + 1), ev f i = x.1 * (x.2.map fun w => (i : w340002) - w).prod)
    (w377136 (w288997 (r := fun _ (a : w340002) => a ≠ 0) (w432057 (by fun_prop) (by fun_prop)).not (by fun_prop))
      (w912576 (w432057 (by fun_prop) (by fun_prop)).not (w912576 (w487574 (by fun_prop) (by fun_prop))
        (w409585 (r := fun (y : List w340002 × w340002 × List w340002) (i : ℕ) =>
            ev y.1 i = y.2.1 * (y.2.2.map fun w => (i : w340002) - w).prod)
          (w432057 (by fun_prop) (by fun_prop)) (v377363 (f := fun y : List w340002 × w340002 × List w340002 => y.1.length + 1) (by fun_prop))))))
    fun f => by
      by_cases hf : ∃ a ∈ f, a ≠ 0
      · obtain ⟨x, hx⟩ := w626513 hf
        exact ⟨x, fun _ => hx⟩
      · exact ⟨(0, []), fun h => (hf h).elim⟩
  exact ⟨fun f => (F f).2, by fun_prop, fun f hf =>
    w506139 (h2 f hf).1 (h2 f hf).2.1 (h2 f hf).2.2⟩

omit [Primcodable w340002] in
theorem w534121 (f : List ℤ) (z : w340002) : aeval z (w455305 f) = ev (f.map fun a : ℤ => (a : w340002)) z := by
  simp only [w455305, ev, map_sum, aeval_monomial, w622797, List.length_map]
  refine Finset.sum_congr rfl fun i hi => ?_
  have := Finset.mem_range.1 hi
  simp [this]

omit [Primcodable w340002] in
theorem w728140 {b : ℕ} {z : w340002} : z ∈ w199237 b ↔ ∃ f ∈ w592268 (w682678.w399788 b) (b + 1),
    (∃ a ∈ f, a ≠ 0) ∧ ev (f.map fun a : ℤ => (a : w340002)) z = 0 := by
  constructor
  · rintro ⟨g, h0, h1, h2, h3⟩
    have hg : w455305 ((List.range (b + 1)).map g.coeff) = g := by
      ext i
      rw [w754443]
      by_cases hi : i < b + 1
      · simp [hi]
      · rw [List.getD_eq_default _ _ (by simpa using hi), coeff_eq_zero_of_natDegree_lt (by omega)]
    refine ⟨(List.range (b + 1)).map g.coeff, w922530.2 ⟨by simp, ?_⟩,
      w696953.1 (by rwa [hg]), by rw [← w534121, hg, h3]⟩
    intro a ha
    obtain ⟨i, -, rfl⟩ := List.mem_map.1 ha
    exact w682678.w267813.2 (h2 i)
  · rintro ⟨f, hf, h0, h3⟩
    obtain ⟨h1, h2⟩ := w922530.1 hf
    refine ⟨w455305 f, w696953.2 h0, (w801219 f).trans (by omega), fun i => ?_,
      by rw [w534121, h3]⟩
    rw [w754443]
    by_cases hi : i < f.length
    · rw [List.getD_eq_getElem _ _ hi]
      exact w682678.w267813.1 (h2 _ (List.getElem_mem hi))
    · rw [List.getD_eq_default _ _ (not_lt.1 hi)]
      simp

omit [Primcodable w340002] in
theorem w124169 (z : w340002) : ∃ b, z ∈ w199237 b := by
  have h : IsAlgebraic ℤ z :=
    (IsFractionRing.isAlgebraic_iff ℤ ℚ w340002).2 ((AlgebraicClosure.isAlgebraic ℚ).isAlgebraic z)
  obtain ⟨g, h0, h1⟩ := h
  refine ⟨g.natDegree + ∑ i ∈ g.support, (g.coeff i).natAbs, g, h0, by omega, fun i => ?_, h1⟩
  by_cases hi : i ∈ g.support
  · exact (Finset.single_le_sum (f := fun i => (g.coeff i).natAbs) (fun _ _ => Nat.zero_le _)
      hi).trans (Nat.le_add_left _ _)
  · simp [notMem_support_iff.1 hi]

omit [Primcodable w340002] in
theorem w938724 (xs : List w340002) : ∃ b, ∀ z ∈ xs, z ∈ w199237 b := by
  induction xs with
  | nil => exact ⟨0, by simp⟩
  | cons x xs ih =>
    obtain ⟨b, hb⟩ := ih
    obtain ⟨b', hb'⟩ := w124169 x
    refine ⟨max b b', fun z hz => ?_⟩
    rcases List.mem_cons.1 hz with rfl | hz
    · exact w797310 (le_max_right _ _) hb'
    · exact w797310 (le_max_left _ _) (hb z hz)

omit [Primcodable w340002] in
theorem w934436 (g : w340002 → w340002) (fixed xs w660904 : List w340002) :
    (fixed ++ xs).map g = fixed ++ w660904 ↔ (∀ z ∈ fixed, g z = z) ∧ xs.map g = w660904 := by
  rw [List.map_append]
  constructor
  · intro h
    obtain ⟨h1, h2⟩ := List.append_inj h (by simp)
    exact ⟨by simpa using (List.map_inj_left (g := id)).1 (by simpa using h1), h2⟩
  · rintro ⟨h1, rfl⟩
    rw [(List.map_inj_left (g := id)).2 h1, List.map_id]

omit [Primcodable w340002] in
theorem w516886 {α z : w340002} : z ∈ gen α ↔ ∀ g : RingAut w340002, g α = α → g z = z := by
  refine ⟨fun h g hg => w712455.2 hg z h, fun h => ?_⟩
  have : IsAlgClosure ℚ w340002 := ⟨inferInstance, AlgebraicClosure.isAlgebraic ℚ⟩
  have : IsGalois ℚ w340002 := IsAlgClosure.isGalois ℚ w340002
  rw [← InfiniteGalois.fixedField_fixingSubgroup (gen α), IntermediateField.mem_fixedField_iff]
  intro g hg
  exact h g.toRingEquiv ((IntermediateField.mem_fixingSubgroup_iff _ _).1 hg α
    (IntermediateField.mem_adjoin_simple_self ℚ α))

end w823596.w454763
