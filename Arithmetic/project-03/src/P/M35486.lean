module
public import P.M87127
public import P.M67747

@[expose] public section

noncomputable section
namespace w387988.w610544
open Finset NumberField IsDedekindDomain Height Module MvPolynomial w439130.V.w618655 w439130.V.w214750

variable {K : Type} [Field K] {k : ℕ}

private def w955828 (s a : K) (t : Fin k → K) : Option (Fin k) ⊕ Option (Fin k ⊕ Fin k) → K
  | .inl o => o.elim s t
  | .inr none => a
  | .inr (some (.inl j)) => t j - 1
  | .inr (some (.inr j)) => a * t j - 1

private def w456161 (k : ℕ) : Fin 2 → Option (Fin k) ⊕ Option (Fin k ⊕ Fin k) := ![.inl none, .inr none]

private def w106999 (f : MvPolynomial (Fin 2) ℤ) :
    Option (Fin k ⊕ Fin k) → MvPolynomial (Option (Fin k) ⊕ Option (Fin k ⊕ Fin k)) ℤ
  | none => rename (w456161 k) f
  | some (.inl j) => X (.inr (some (.inl j))) - X (.inl (some j)) + 1
  | some (.inr j) => X (.inr (some (.inr j))) - X (.inr none) * X (.inl (some j)) + 1

private def v739766 (f : MvPolynomial (Fin 2) ℤ) (s a : K) : K :=
  -aeval ![s, a] (pderiv 0 f) / aeval ![s, a] (pderiv 1 f)

private def w299468 (f : MvPolynomial (Fin 2) ℤ) (s a : K) (t : Fin k → K) :
    Option (Fin k) → Option (Fin k) ⊕ Option (Fin k ⊕ Fin k) → K
  | i, .inl o => if i = o then 1 else 0
  | i, .inr none => if i = none then v739766 f s a else 0
  | i, .inr (some (.inl j)) => if i = some j then 1 else 0
  | i, .inr (some (.inr j)) => t j * (if i = none then v739766 f s a else 0) + a * if i = some j then 1 else 0

private def w012146 (I : Option (Fin k) → Option (Fin k) ⊕ Option (Fin k ⊕ Fin k)) : Prop :=
  I none = .inl none ∧ ∀ j, I (some j) = .inl (some j) ∨ I (some j) = .inr (some (.inl j)) ∨
    I (some j) = .inr (some (.inr j))

open Classical in
private def w930586 [NumberField K] (Q : Finset (HeightOneSpectrum (𝓞 K))) (a : K) (t : Fin k → K)
    (p : HeightOneSpectrum (𝓞 K)) : Option (Fin k) → Option (Fin k) ⊕ Option (Fin k ⊕ Fin k)
  | none => .inl none
  | some j =>
    if p ∈ Q ∧ 0 < v121985 (p.valuation K) (t j - 1) ∧ v121985 (p.valuation K) (a * t j - 1) ≤ v121985 (p.valuation K) (t j - 1)
    then .inr (some (.inl j))
    else if p ∈ Q ∧ 0 < v121985 (p.valuation K) (a * t j - 1) then .inr (some (.inr j)) else .inl (some j)

private theorem w078545 : Function.Injective (w456161 k) := by
  intro i j h
  fin_cases i <;> fin_cases j <;> simp_all [w456161]

private theorem w418813 (s a : K) (t : Fin k → K) : w955828 s a t ∘ w456161 k = ![s, a] := by
  funext i
  fin_cases i <;> rfl

private theorem w017577 (f : MvPolynomial (Fin 2) ℤ) (s a : K) (t : Fin k → K)
    (l : Option (Fin k) ⊕ Option (Fin k ⊕ Fin k)) :
    aeval (w955828 s a t) (pderiv l (rename (w456161 k) f)) =
      if l = .inl none then aeval ![s, a] (pderiv 0 f) else
        if l = .inr none then aeval ![s, a] (pderiv 1 f) else 0 := by
  by_cases h0 : l = .inl none
  · subst h0
    simp only [↓reduceIte]
    rw [show (Sum.inl none : Option (Fin k) ⊕ Option (Fin k ⊕ Fin k)) = w456161 k 0 from rfl,
      pderiv_rename w078545, aeval_rename, w418813]
  by_cases h1 : l = .inr none
  · subst h1
    simp only [reduceCtorEq, ↓reduceIte]
    rw [show (Sum.inr none : Option (Fin k) ⊕ Option (Fin k ⊕ Fin k)) = w456161 k 1 from rfl,
      pderiv_rename w078545, aeval_rename, w418813]
  simp only [h0, h1, ↓reduceIte]
  rw [pderiv_eq_zero_of_notMem_vars, map_zero]
  intro hl
  obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 (vars_rename _ f hl)
  fin_cases i
  · exact h0 rfl
  · exact h1 rfl

private theorem w972293 {f : MvPolynomial (Fin 2) ℤ} {s a : K} {t : Fin k → K} (hf : aeval ![s, a] f = 0)
    (hf' : aeval ![s, a] (pderiv 1 f) ≠ 0) :
    v732650 (w106999 f) (w955828 s a t) (w299468 f s a t) := by
  refine ⟨?_, ?_, fun _ _ => rfl, ?_⟩
  · rintro (_ | _ | _)
    · simp only [w106999]
      rw [aeval_rename, w418813, hf]
    all_goals simp [w106999, w955828]
  · let e := Equiv.optionEquivSumPUnit.{0} (Fin k ⊕ Fin k)
    let M := Matrix.of fun i j : Option (Fin k ⊕ Fin k) =>
      aeval (w955828 s a t) (pderiv (.inr j) (w106999 f i))
    have hM : Matrix.reindex e e M = Matrix.fromBlocks 1 (Matrix.of fun i (_ : PUnit) => M (some i) none) 0
        (Matrix.of fun _ _ => aeval ![s, a] (pderiv 1 f)) := by
      ext (i | i) (j | j)
      · rcases i with i | i <;> rcases j with j | j <;>
          simp [e, M, w106999, Matrix.one_apply, Pi.single_apply]
      · simp [e, M]
      · simp [e, M, w106999, w017577]
      · simp [e, M, w106999, w017577]
    change M.det ≠ 0
    rw [← Matrix.det_reindex_self e, hM, Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, one_mul, Matrix.det_unique]
    exact hf'
  · rintro i (_ | j | j)
    · simp only [w106999, w017577]
      simp [Fintype.sum_sum_type, w299468]
      split_ifs
      · rw [v739766, div_mul_cancel₀ _ hf', add_neg_cancel]
      · simp
    · simp [w106999, w299468, Fintype.sum_sum_type, Pi.single_apply]
    · simp [w106999, w299468, Fintype.sum_sum_type, Pi.single_apply]
      rcases i with _ | i
      · simp [w955828, mul_comm]
      · by_cases h : j = i
        · subst h
          simp [w955828]
        · simp [h, Ne.symm h]

private theorem w691625 (sizes : w450958) {g : ℕ} {f : MvPolynomial (Fin 2) ℤ} (hf : v992012 g f)
    (hg : 3 * k + 2 ≤ g) (i : Option (Fin k ⊕ Fin k)) : v992012 g (w106999 (k := k) f i) := by
  let V := Option (Fin k) ⊕ Option (Fin k ⊕ Fin k)
  have mono : ∀ {m n : ℕ} {P : MvPolynomial V ℤ}, m ≤ n → v992012 m P → v992012 n P :=
    fun h => (sizes V V _ _ _ 0).1 h
  have hX : ∀ l : V, v992012 1 (X l : MvPolynomial V ℤ) := (sizes V V 0 0 0 0).2.2.1
  have w313712 : ∀ m, v992012 m (1 : MvPolynomial V ℤ) := fun m => by
    simpa using (sizes V V m 0 0 0).2.2.2.1 1 (by simpa using Nat.one_le_two_pow)
  have hneg : ∀ {m} {P : MvPolynomial V ℤ}, v992012 m P → v992012 m (-P) := fun h => (sizes V V _ 0 _ 0).2.2.2.2.1 h
  have w081924 : ∀ {m} {P Q : MvPolynomial V ℤ}, v992012 m P → v992012 m Q → v992012 (m + 1) (P + Q) :=
    fun h h' => (sizes V V _ 0 _ _).2.2.2.2.2.1 h h'
  have hmul : ∀ {m n} {P Q : MvPolynomial V ℤ}, v992012 m P → v992012 n Q → v992012 (m + n) (P * Q) :=
    fun h h' => (sizes V V _ _ _ _).2.2.2.2.2.2.1 h h'
  rcases i with _ | j | j
  · exact (sizes (Fin 2) V g g f f).2.2.2.2.2.2.2.2.2.1 hf _
  · have hk : 0 < k := j.pos
    simp only [w106999, sub_eq_add_neg]
    exact mono (by omega) (w081924 (w081924 (hX _) (hneg (hX _))) (w313712 2))
  · have hk : 0 < k := j.pos
    simp only [w106999, sub_eq_add_neg]
    exact mono (by omega) (w081924 (w081924 (mono (by norm_num) (hX _)) (hneg (hmul (hX _) (hX _)))) (w313712 3))

private theorem w462552 {R : Type} [CommRing R] (M : Matrix (Option (Fin k)) (Option (Fin k)) R)
    (h0 : ∀ i, M (some i) none = 0) (h1 : ∀ i j, i ≠ j → M (some i) (some j) = 0) :
    M.det = M none none * ∏ j, M (some j) (some j) := by
  rw [← Matrix.det_submatrix_equiv_self (finSuccEquiv k) M, Matrix.det_succ_column_zero, Fin.sum_univ_succ]
  simp only [Fin.val_zero, pow_zero, one_mul, Matrix.submatrix_apply, finSuccEquiv_zero, finSuccEquiv_succ, h0,
    mul_zero, zero_mul, Finset.sum_const_zero, add_zero, Fin.succAbove_zero]
  rw [← Matrix.det_diagonal]
  congr 2
  ext i j
  by_cases hij : i = j
  · subst hij
    simp
  · simp [Matrix.diagonal_apply_ne _ hij, h1 i j hij]

private theorem w353196 (f : MvPolynomial (Fin 2) ℤ) (s a : K) (t : Fin k → K)
    {I : Option (Fin k) → Option (Fin k) ⊕ Option (Fin k ⊕ Fin k)} (hI : w012146 I) :
    w015344 (w955828 s a t) (w299468 f s a t) I =
      s⁻¹ * ∏ j, w299468 f s a t (some j) (I (some j)) / w955828 s a t (I (some j)) := by
  obtain ⟨hI0, hI⟩ := hI
  rw [w015344, w462552]
  · simp [hI0, w299468, w955828]
  · intro i
    simp [hI0, w299468]
  · intro i j hij
    have hij' : (some i : Option (Fin k)) ≠ some j := by simpa using hij
    rcases hI j with h | h | h <;> simp [h, w299468, hij']

private theorem w077598 (f : MvPolynomial (Fin 2) ℤ) {s a : K} {t : Fin k → K} (ha : a ≠ 0)
    (ht : ∀ j, t j ≠ 0 ∧ t j ≠ 1 ∧ a * t j ≠ 1) {I : Option (Fin k) → Option (Fin k) ⊕ Option (Fin k ⊕ Fin k)}
    (hI : w012146 I) (j : Fin k) : w299468 f s a t (some j) (I (some j)) / w955828 s a t (I (some j)) ≠ 0 := by
  obtain ⟨h0, h1, h2⟩ := ht j
  rcases hI.2 j with h | h | h <;> simp [h, w299468, w955828, ha, h0, sub_ne_zero.2 h1, sub_ne_zero.2 h2]

private theorem w979769 [NumberField K] (w : FinitePlace K) {y : K} (hy : y ≠ 0) :
    Real.log (w y) = -(v121985 (w.maximalIdeal.valuation K) y : ℝ) * w370835 w.maximalIdeal := by
  have w573381 : w.maximalIdeal.valuation K y ≠ 0 := (Valuation.ne_zero_iff _).2 hy
  rw [← FinitePlace.norm_embedding_eq, FinitePlace.norm_embedding', WithZeroMulInt.toNNReal_neg_apply _ w573381,
    NNReal.coe_zpow, Real.log_zpow, NNReal.coe_natCast, v121985, Int.cast_neg, neg_neg, w370835, WithZero.toAdd_unzero_eq_log w573381]

private theorem w401094 [NumberField K] {x : K} (hx : x ≠ 0) :
    ∑ v : InfinitePlace K, v.mult * Real.log (v x) + ∑ᶠ w : FinitePlace K, Real.log (w x) = 0 := by
  have h := prod_abs_eq_one hx
  have w463900 := congrArg Real.log h
  rw [Real.log_mul (left_ne_zero_of_mul_eq_one h) (right_ne_zero_of_mul_eq_one h), Real.log_one,
    Real.log_prod fun v _ => pow_ne_zero _ (InfinitePlace.pos_iff.2 hx).ne',
    Real.log_finprod fun w => FinitePlace.pos_iff.2 hx] at w463900
  simpa [Real.log_pow] using w463900

private theorem w971428 [NumberField K] (w : FinitePlace K) {y : K} (hy : y ≠ 0)
    (h : w.maximalIdeal.valuation K y = 1) : w y = 1 := by
  have w463900 := w979769 w hy
  rw [(w638470 _ hy).2 h] at w463900
  simp only [Int.cast_zero, neg_zero, zero_mul] at w463900
  exact Real.eq_one_of_pos_of_log_eq_zero (FinitePlace.pos_iff.2 hy) w463900

private theorem w192462 [NumberField K] (f : MvPolynomial (Fin 2) ℤ) {s a : K} {t : Fin k → K}
    (ha : a ≠ 0) (ht : ∀ j, t j ≠ 0 ∧ t j ≠ 1 ∧ a * t j ≠ 1) (Q : Finset (HeightOneSpectrum (𝓞 K)))
    (w : FinitePlace K) (hw : w.maximalIdeal ∈ Q) (j : Fin k) :
    Real.log (w (t j * (w299468 f s a t (some j) (w930586 Q a t w.maximalIdeal (some j)) /
        w955828 s a t (w930586 Q a t w.maximalIdeal (some j))))) =
      (w161648 (w.maximalIdeal.valuation K) (t j) (a * t j) : ℝ) * w370835 w.maximalIdeal := by
  obtain ⟨w846707, w038255, w285868⟩ := ht j
  have w833424 : t j - 1 ≠ 0 := sub_ne_zero.2 w038255
  have w667490 : a * t j - 1 ≠ 0 := sub_ne_zero.2 w285868
  have w613392 : a * t j ≠ 0 := mul_ne_zero ha w846707
  simp only [w930586]
  split_ifs with h1 h2 <;> set v := w.maximalIdeal.valuation K with w573381 <;>
    have w065186 : v121985 v 1 = 0 := (w638470 v one_ne_zero).2 (map_one v)
  · have hz : t j * (w299468 f s a t (some j) (.inr (some (.inl j))) /
        w955828 s a t (.inr (some (.inl j)))) = t j * (t j - 1)⁻¹ := by
      simp [w299468, w955828]
    have w472461 : v121985 v (t j) = 0 := by
      have := (w762136 v one_ne_zero w833424 (w065186 ▸ h1.2.1)).2
      rwa [add_sub_cancel, w065186] at this
    rw [hz, w979769 w (mul_ne_zero w846707 (inv_ne_zero w833424)),
      v232594 v w846707 (inv_ne_zero w833424), w926864, w472461]
    have hc : w161648 v (t j) (a * t j) = v121985 v (t j - 1) := by
      simp only [w161648, max_def]; split_ifs <;> omega
    rw [hc]; push_cast; ring
  · have hz : t j * (w299468 f s a t (some j) (.inr (some (.inr j))) /
        w955828 s a t (.inr (some (.inr j)))) = (a * t j) * (a * t j - 1)⁻¹ := by
      simp [w299468, w955828]; ring
    have w472461 : v121985 v (a * t j) = 0 := by
      have := (w762136 v one_ne_zero w667490 (w065186 ▸ h2.2)).2
      rwa [add_sub_cancel, w065186] at this
    rw [hz, w979769 w (mul_ne_zero w613392 (inv_ne_zero w667490)),
      v232594 v w613392 (inv_ne_zero w667490), w926864, w472461]
    have hc : w161648 v (t j) (a * t j) = v121985 v (a * t j - 1) := by
      have := h2.2
      simp only [hw, true_and, not_and, not_le] at h1
      simp only [w161648, max_def]; split_ifs <;> omega
    rw [hc]; push_cast; ring
  · have hz : t j * (w299468 f s a t (some j) (.inl (some j)) / w955828 s a t (.inl (some j))) = 1 := by
      simp [w299468, w955828, w846707]
    have hc : w161648 v (t j) (a * t j) = 0 := by
      simp only [hw, true_and, not_and, not_le, not_lt] at h1 h2
      simp only [w161648, max_def]; split_ifs <;> omega
    rw [hz, hc, map_one, Real.log_one]; simp

open Classical in
private theorem w475790 [NumberField K] (f : MvPolynomial (Fin 2) ℤ) {s a : K} {t : Fin k → K}
    (hs : s ≠ 0) (ha : a ≠ 0) (ht : ∀ j, t j ≠ 0 ∧ t j ≠ 1 ∧ a * t j ≠ 1) (Q : Finset (HeightOneSpectrum (𝓞 K)))
    (w : FinitePlace K) (hw : w.maximalIdeal ∈ Q) :
    (((∑ j, w161648 (w.maximalIdeal.valuation K) (t j) (a * t j)) -
      if w.maximalIdeal.valuation K s ≠ 1 ∨ ∃ j, w.maximalIdeal.valuation K (t j) ≠ 1 ∨
        w161648 (w.maximalIdeal.valuation K) (t j) (a * t j) ≠ 0 then 1 else 0 : ℤ) : ℝ) * w370835 w.maximalIdeal ≤
      ∑ j, Real.log (w (t j * (w299468 f s a t (some j) (w930586 Q a t w.maximalIdeal (some j)) /
        w955828 s a t (w930586 Q a t w.maximalIdeal (some j))))) -
      if ∃ i, w (w955828 s a t (w930586 Q a t w.maximalIdeal i)) ≠ 1 then
        Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) else 0 := by
  rw [Finset.sum_congr rfl fun j _ => w192462 f ha ht Q w hw j, ← Finset.sum_mul]
  have hL : 0 ≤ w370835 w.maximalIdeal := Real.log_natCast_nonneg _
  have hind : (if ∃ i, w (w955828 s a t (w930586 Q a t w.maximalIdeal i)) ≠ 1 then
      Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) else 0) ≤
      ((if w.maximalIdeal.valuation K s ≠ 1 ∨ ∃ j, w.maximalIdeal.valuation K (t j) ≠ 1 ∨
        w161648 (w.maximalIdeal.valuation K) (t j) (a * t j) ≠ 0 then 1 else 0 : ℤ) : ℝ) *
        w370835 w.maximalIdeal := by
    split_ifs with hex hδ
    · simp [w370835]
    · exfalso
      refine hδ ?_
      obtain ⟨i, hi⟩ := hex
      rcases i with _ | j
      · exact Or.inl fun h => hi (w971428 w hs h)
      · refine Or.inr ⟨j, ?_⟩
        simp only [w930586] at hi
        split_ifs at hi with h1 h2
        · exact Or.inr (ne_of_gt (lt_of_lt_of_le h1.2.1 (le_max_of_le_right (le_max_left _ _))))
        · exact Or.inr (ne_of_gt (lt_of_lt_of_le h2.2 (le_max_of_le_right (le_max_right _ _))))
        · exact Or.inl fun h => hi (w971428 w (ht j).1 h)
    · simp only [Int.cast_one, one_mul]; exact hL
    · simp
  push_cast at hind ⊢
  rw [sub_mul]
  linarith

open Classical in
private theorem w693446 [NumberField K] (f : MvPolynomial (Fin 2) ℤ) {s a : K} {t : Fin k → K}
    (hs : s ≠ 0) (ht : ∀ j, t j ≠ 0) (Q : Finset (HeightOneSpectrum (𝓞 K))) (w : FinitePlace K)
    (hw : w.maximalIdeal ∉ Q) (hs1 : w.maximalIdeal.valuation K s = 1)
    (w038255 : ∀ j, w.maximalIdeal.valuation K (t j) = 1) :
    ∑ j, Real.log (w (t j * (w299468 f s a t (some j) (w930586 Q a t w.maximalIdeal (some j)) /
        w955828 s a t (w930586 Q a t w.maximalIdeal (some j))))) -
      (if ∃ i, w (w955828 s a t (w930586 Q a t w.maximalIdeal i)) ≠ 1 then
        Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) else 0) = 0 := by
  have hI : ∀ j, w930586 Q a t w.maximalIdeal (some j) = .inl (some j) := fun j => by simp [w930586, hw]
  have hex : ¬ ∃ i, w (w955828 s a t (w930586 Q a t w.maximalIdeal i)) ≠ 1 := by
    rintro ⟨i, hi⟩
    rcases i with _ | j
    · exact hi (w971428 w hs hs1)
    · rw [hI j] at hi
      exact hi (w971428 w (ht j) (w038255 j))
  simp only [hex, ↓reduceIte, sub_zero]
  refine Finset.sum_eq_zero fun j _ => ?_
  rw [hI j]
  simp [w299468, w955828, ht j]

private theorem w662778 [NumberField K] (Q : Finset (HeightOneSpectrum (𝓞 K))) (a : K) (t : Fin k → K)
    (p : HeightOneSpectrum (𝓞 K)) : w012146 (w930586 Q a t p) := by
  refine ⟨rfl, fun j => ?_⟩
  simp only [w930586]
  split_ifs <;> simp

private theorem w198984 : w012146 (k := k) Sum.inl := ⟨rfl, fun _ => .inl rfl⟩

theorem w140088 : w662846 := by
  intro sizes G frames g k f hg hf K _ _ hK s a t w029106 hf1 hs ha ht
  classical
  have hcard : Fintype.card (Option (Fin k) ⊕ Option (Fin k ⊕ Fin k)) ≤ g := by
    simp only [Fintype.card_sum, Fintype.card_option, Fintype.card_fin]
    omega
  obtain h | h := frames g (Option (Fin k)) (Option (Fin k ⊕ Fin k)) (w106999 f) hcard
    (w691625 sizes hf hg) K hK (w955828 s a t) (w299468 f s a t) (w972293 w029106 hf1)
  · exact .inl h
  right
  intro Q hQ
  set x := w955828 s a t
  set v := w299468 f s a t
  have htne : ∀ j, t j ≠ 0 := fun j => (ht j).1
  have w728137 : ∏ j, t j ≠ 0 := prod_ne_zero_iff.2 fun j _ => htne j
  set P : K := (s * ∏ j, t j)⁻¹ with w799076
  have hP : P ≠ 0 := inv_ne_zero (mul_ne_zero hs w728137)
  set z : (Option (Fin k) → Option (Fin k) ⊕ Option (Fin k ⊕ Fin k)) → Fin k → K :=
    fun I j => t j * (v (some j) (I (some j)) / x (I (some j)))
  have w083319 : ∀ I, w012146 I → w015344 x v I = P * ∏ j, z I j := by
    intro I hI
    rw [w353196 f s a t hI, w799076, prod_mul_distrib]
    field_simp
    rfl
  have hz : ∀ I, w012146 I → ∀ j, z I j ≠ 0 := fun I hI j =>
    mul_ne_zero (htne j) (w077598 f ha ht hI j)
  have w751416 : ∀ I, w012146 I → w015344 x v I ≠ 0 := fun I hI => by
    rw [w083319 I hI]
    exact mul_ne_zero hP (prod_ne_zero_iff.2 fun j _ => hz I hI j)
  have key := h (fun _ => Sum.inl) (fun w => w930586 Q a t w.maximalIdeal) (fun _ => w751416 _ w198984)
    (fun w => w751416 _ (w662778 Q a t w.maximalIdeal))
  have hsum : ∑ l, logHeight₁ (x l) = w006382 s a t := by
    simp only [x, Fintype.sum_sum_type, Fintype.sum_option, w955828, Option.elim, w006382, sum_add_distrib]
    ring
  rw [hsum] at key
  refine le_trans ?_ (key.trans_eq (by ring))
  have hinf : w015344 x v Sum.inl = P := by
    rw [w083319 _ w198984]
    refine (mul_eq_left₀ hP).2 (prod_eq_one fun j _ => ?_)
    simp only [z, v, x, w299468, w955828, Option.elim, ite_true]
    field_simp [htne j]
  set Y : FinitePlace K → ℝ := fun w =>
    (∑ j, Real.log (w (z (w930586 Q a t w.maximalIdeal) j))) -
      @ite ℝ (∃ i, w (x (w930586 Q a t w.maximalIdeal i)) ≠ 1) (Classical.propDecidable _)
        (Real.log (Ideal.absNorm w.maximalIdeal.asIdeal)) 0 with hY
  have hfin : ∀ w : FinitePlace K, Real.log (w (w015344 x v (w930586 Q a t w.maximalIdeal))) -
      @ite ℝ (∃ i, w (x (w930586 Q a t w.maximalIdeal i)) ≠ 1) (Classical.propDecidable _)
        (Real.log (Ideal.absNorm w.maximalIdeal.asIdeal)) 0 = Real.log (w P) + Y w := by
    intro w
    have hI := w662778 Q a t w.maximalIdeal
    rw [w083319 _ hI, map_mul, map_prod, Real.log_mul ((FinitePlace.pos_iff).2 hP).ne'
      (prod_ne_zero_iff.2 fun j _ => ((FinitePlace.pos_iff).2 (hz _ hI j)).ne'),
      Real.log_prod fun j _ => ((FinitePlace.pos_iff).2 (hz _ hI j)).ne', hY]
    ring
  have w747223 : Function.support Y ⊆ (Q.image FinitePlace.mk : Set (FinitePlace K)) := by
    intro w hw
    by_contra hn
    have w823039 : w.maximalIdeal ∉ Q := fun hm => hn (by
      rw [coe_image]; exact ⟨_, hm, FinitePlace.mk_maximalIdeal w⟩)
    obtain ⟨hs1, w038255⟩ := hQ _ w823039
    exact hw ((congrArg₂ _ rfl (by split_ifs <;> rfl)).trans (w693446 f hs htne Q w w823039 hs1 w038255))
  have w549620 : (Function.support fun w : FinitePlace K => Real.log (w P)).Finite := by
    refine (FinitePlace.hasFiniteMulSupport hP).subset fun w hw => ?_
    intro h1
    exact hw (by simp only [h1, Real.log_one])
  unfold w439130.V.w449595
  beta_reduce
  rw [hinf, finsum_congr hfin, finsum_add_distrib w549620 ((Q.image FinitePlace.mk).finite_toSet.subset w747223),
    ← add_assoc, w401094 hP, zero_add, finsum_eq_sum_of_support_subset Y w747223,
    sum_image fun p _ q _ h => FinitePlace.mk_eq_iff.1 h]
  refine sum_le_sum fun p hp => ?_
  have := w475790 f hs ha ht Q (FinitePlace.mk p) (by rwa [FinitePlace.maximalIdeal_mk])
  simp only [FinitePlace.maximalIdeal_mk] at this
  refine this.trans_eq ?_
  simp only [hY, FinitePlace.maximalIdeal_mk]
  exact congrArg₂ _ rfl (by split_ifs <;> rfl)

end w387988.w610544
