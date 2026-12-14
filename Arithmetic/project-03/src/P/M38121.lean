module

public import P.M03602

@[expose] public section

noncomputable section

namespace w439130.w611278

open MvPolynomial

namespace w310290

private def w488886 (n : ℕ) (e : List ℕ) : Fin n →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun i => e.getD i 0

private lemma w486314 (n : ℕ) (e : List ℕ) (i : Fin n) : w488886 n e i = e.getD i 0 := rfl

private lemma w504280 (n : ℕ) (t : List ℕ × ℤ) :
    C t.2 * ∏ i : Fin n, X i ^ t.1.getD i 0 = monomial (w488886 n t.1) t.2 := by
  rw [monomial_eq, Finsupp.prod_fintype _ _ (by simp)]
  rfl

private lemma w375693 (n : ℕ) : v324270 n [] = 0 := by simp [v324270]

private lemma w857221 (n : ℕ) (t : List ℕ × ℤ) (c : w310290) :
    v324270 n (t :: c) = C t.2 * ∏ i : Fin n, X i ^ t.1.getD i 0 + v324270 n c := by
  simp only [v324270, List.map_cons, List.sum_cons]

private lemma w624118 (n : ℕ) (t : List ℕ × ℤ) (c : w310290) :
    v324270 n (t :: c) = monomial (w488886 n t.1) t.2 + v324270 n c := by
  rw [w857221, w504280]

private lemma w173899 (n : ℕ) (p q : w310290) :
    v324270 n (p ++ q) = v324270 n p + v324270 n q := by
  simp [v324270]

private lemma w661312 (m i : ℕ) (f : ℕ → ℕ) :
    ((List.range m).map f).getD i 0 = if i < m then f i else 0 := by
  by_cases h : i < m <;> simp [List.getD_eq_getElem?_getD, h]

private lemma w645189 (i j : ℕ) :
    (List.replicate i 0 ++ [1]).getD j 0 = if j = i then 1 else 0 := by
  rcases lt_trichotomy j i with h | rfl | h
  · rw [List.getD_append _ _ _ _ (by simpa using h), List.getD_replicate (x := 0) h]
    simp [h.ne]
  · rw [List.getD_append_right _ _ _ _ (by simp)]
    simp
  · rw [List.getD_append_right _ _ _ _ (by simp; omega),
      List.getD_eq_default _ _ (by simp; omega)]
    simp [h.ne']

private lemma w424955 (e : List ℕ) (n j : ℕ) :
    (e.take n).getD j 0 = if j < n then e.getD j 0 else 0 := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_take]
  split_ifs <;> simp

private lemma w556052 (e f : List ℕ) (i : ℕ) :
    (w411129 e f).getD i 0 = e.getD i 0 + f.getD i 0 := by
  unfold w411129
  rw [w661312]
  split_ifs with h
  · rfl
  · simp only [lt_max_iff, not_or, not_lt] at h
    rw [List.getD_eq_default _ _ h.1, List.getD_eq_default _ _ h.2]

private lemma w028050 (n : ℕ) (e f : List ℕ) :
    w488886 n (w411129 e f) = w488886 n e + w488886 n f := by
  ext i
  rw [Finsupp.add_apply, w486314, w486314, w486314, w556052]

private lemma w274442 (n i : ℕ) (hi : i < n) :
    w488886 n (List.replicate i 0 ++ [1]) = Finsupp.single ⟨i, hi⟩ 1 := by
  ext j
  rw [w486314, w645189, Finsupp.single_apply]
  simp [Fin.ext_iff, eq_comm]

private lemma w445292 (n : ℕ) (p q : w310290) :
    (add p q).v324270 n = p.v324270 n + q.v324270 n :=
  w173899 n p q

private lemma w902511 (n : ℕ) (p : w310290) : (v480196 p).v324270 n = -p.v324270 n := by
  induction p with
  | nil => simp [v480196, w375693]
  | cons t p ih =>
    have : v480196 (t :: p) = (t.1, -t.2) :: v480196 p := rfl
    rw [this, w624118, ih, w624118, neg_add, map_neg]

private lemma w144835 (n : ℕ) (p q : w310290) :
    (v121055 p q).v324270 n = p.v324270 n - q.v324270 n := by
  rw [v121055, w445292, w902511, sub_eq_add_neg]

private lemma w530120 (n : ℕ) (s : List ℕ × ℤ) (q : w310290) :
    v324270 n (q.map fun t => (w411129 s.1 t.1, s.2 * t.2)) =
      monomial (w488886 n s.1) s.2 * v324270 n q := by
  induction q with
  | nil => simp [w375693]
  | cons t q ih =>
    rw [List.map_cons, w624118, w624118, ih, mul_add, monomial_mul_monomial, w028050]

private lemma w996143 (n : ℕ) (p q : w310290) :
    (mul p q).v324270 n = p.v324270 n * q.v324270 n := by
  induction p with
  | nil => simp [mul, w375693]
  | cons s p ih =>
    rw [mul, List.flatMap_cons, w173899, ← mul, ih, w530120, w624118, add_mul]

private lemma w477024 (n : ℕ) (a : ℤ) : (const a).v324270 n = C a := by
  simp [const, v324270]

private lemma w457235 (n : ℕ) (p : w310290) (k : ℕ) : (pow p k).v324270 n = p.v324270 n ^ k := by
  induction k with
  | zero => simp [pow, w477024]
  | succ k ih => rw [pow, w996143, ih, pow_succ']

private lemma w117859 (n i : ℕ) (hi : i < n) : (v910903 i).v324270 n = X ⟨i, hi⟩ := by
  rw [v910903, w624118, w375693, add_zero, w274442 n i hi]
  rfl


private lemma w798382 (n i : ℕ) (hi : i < n) (e : List ℕ) :
    w488886 n ((List.range (max e.length (i + 1))).map
      (fun j => if j = i then e.getD j 0 - 1 else e.getD j 0)) =
      w488886 n e - Finsupp.single ⟨i, hi⟩ 1 := by
  ext j
  rw [w486314, w661312, Finsupp.tsub_apply, w486314, Finsupp.single_apply]
  have key : (⟨i, hi⟩ : Fin n) = j ↔ (j : ℕ) = i := by rw [Fin.ext_iff, eq_comm]
  simp only [key]
  by_cases hj : (j : ℕ) = i
  · simp [hj]
  · split_ifs with hl
    · simp
    · simp only [lt_max_iff, not_or, not_lt] at hl
      rw [List.getD_eq_default _ _ hl.1]
      simp

private lemma w876529 (n i : ℕ) (hi : i < n) (p : w310290) :
    (w310290.v282541 i p).v324270 n = MvPolynomial.pderiv ⟨i, hi⟩ (p.v324270 n) := by
  induction p with
  | nil => simp [w310290.v282541, w375693]
  | cons t p ih =>
    rw [w310290.v282541, List.map_cons, ← w310290.v282541, w624118, w624118, map_add, ih,
      MvPolynomial.pderiv_monomial, w798382 n i hi]
    rfl

private lemma w292094 (n : ℕ) (p : w310290) :
    (trunc n p).v324270 (n + 1) = rename Fin.castSucc (p.v324270 n) := by
  induction p with
  | nil => simp [trunc, w375693]
  | cons t p ih =>
    rw [trunc, List.map_cons, ← trunc, w857221, w857221, ih, map_add]
    congr 1
    rw [Fin.prod_univ_castSucc]
    simp only [w424955, Fin.val_castSucc, Fin.is_lt, ite_true, Fin.val_last, lt_irrefl,
      ite_false, pow_zero, mul_one, map_mul, rename_C, map_prod, map_pow, rename_X]

private lemma w266208 (n i : ℕ) (hi : i < n) (a : ℤ) :
    C a * ∏ j : Fin n, X j ^ (List.replicate i 0 ++ [1]).getD j 0 = C a * X ⟨i, hi⟩ := by
  have h := w504280 n (List.replicate i 0 ++ [1], a)
  simp only at h
  rw [h, w274442 n i hi, C_mul_X_eq_monomial]

private lemma w545446 (n : ℕ) (lam : List ℤ) (h : lam.length = n) :
    (v423472 lam).v324270 n = ∑ l : Fin n, C (lam.getD l 0) * X l := by
  subst h
  rw [v423472, ← List.map_coe_finRange_eq_range, List.map_map, Fin.sum_univ_def]
  unfold v324270
  rw [List.map_map]
  apply congrArg
  apply List.map_congr_left
  intro l _
  exact w266208 _ _ l.2 _

private lemma w713459 (n : ℕ) (lam : List ℤ) (p : w310290) (h : lam.length = n) :
    (w352812 n lam p).v324270 n =
      aeval (Fin.lastCases (∑ l : Fin n, C (lam.getD l 0) * X l) X) (p.v324270 (n + 1)) := by
  induction p with
  | nil => simp [w352812, w375693]
  | cons t p ih =>
    rw [w352812, List.flatMap_cons, w173899, ← w352812, ih, w996143, w457235,
      w545446 n lam h, w857221, w375693, add_zero, w857221, map_add]
    congr 1
    rw [Fin.prod_univ_castSucc]
    simp only [w424955, Fin.is_lt, ite_true, Fin.val_castSucc, Fin.val_last, map_mul, aeval_C,
      map_prod, map_pow, aeval_X, Fin.lastCases_castSucc, Fin.lastCases_last, algebraMap_eq]
    rw [mul_assoc]

private lemma w400674 (n : ℕ) (l : List (w310290 × w310290)) :
    (w004896 l).v324270 n = (l.map fun x => x.1.v324270 n * x.2.v324270 n).sum := by
  induction l with
  | nil => simp [w004896, w375693]
  | cons x l ih =>
    have : w004896 (x :: l) = add (mul x.1 x.2) (w004896 l) := rfl
    rw [this, w445292, w996143, ih, List.map_cons, List.sum_cons]


private lemma w759622 (n : ℕ) (t : List ℕ × ℤ) (c : w310290) (m : Fin n →₀ ℕ) :
    (v324270 n (t :: c)).coeff m = (if w488886 n t.1 = m then t.2 else 0) + (v324270 n c).coeff m := by
  rw [w624118]
  simp [coeff_monomial]

private lemma w619273 (n : ℕ) (e f : List ℕ) :
    ((List.range n).all fun i => e.getD i 0 == f.getD i 0) = true ↔
      w488886 n e = w488886 n f := by
  simp only [List.all_eq_true, List.mem_range, beq_iff_eq, Finsupp.ext_iff, w486314]
  exact ⟨fun h i => h i i.2, fun h i hi => h ⟨i, hi⟩⟩

private lemma w003343 (n : ℕ) (c : w310290) (e : List ℕ) :
    w112503 n c e = (v324270 n c).coeff (w488886 n e) := by
  induction c with
  | nil => simp [w112503, w375693]
  | cons t c ih =>
    rw [w759622, ← ih]
    unfold w112503
    rw [List.filter_cons]
    by_cases h : w488886 n t.1 = w488886 n e
    · simp only [w619273, h, ↓reduceIte, List.map_cons, List.sum_cons]
    · simp only [w619273, h, ↓reduceIte, zero_add]

private lemma w347038 (n : ℕ) (c : w310290) (m : Fin n →₀ ℕ)
    (h : (v324270 n c).coeff m ≠ 0) : ∃ t ∈ c, w488886 n t.1 = m := by
  induction c with
  | nil => simp [w375693] at h
  | cons t c ih =>
    rw [w759622] at h
    by_cases ht : w488886 n t.1 = m
    · exact ⟨t, List.mem_cons_self, ht⟩
    · simp only [ht, ↓reduceIte, zero_add] at h
      obtain ⟨s, hs, e⟩ := ih h
      exact ⟨s, List.mem_cons_of_mem _ hs, e⟩

private lemma w821458 (n : ℕ) (p q : w310290) : w437927 n p q = true ↔ p.v324270 n = q.v324270 n := by
  unfold w437927
  rw [List.all_eq_true]
  simp only [beq_iff_eq, w003343]
  constructor
  · intro h
    ext m
    by_contra w713276
    have w574403 : (v324270 n p).coeff m ≠ 0 ∨ (v324270 n q).coeff m ≠ 0 := by
      by_contra h'
      push Not at h'
      exact w713276 (h'.1.trans h'.2.symm)
    obtain ⟨t, ht, rfl⟩ : ∃ t ∈ p ++ q, w488886 n t.1 = m := by
      rcases w574403 with h1 | h1
      · obtain ⟨t, ht, e⟩ := w347038 n p m h1
        exact ⟨t, List.mem_append_left _ ht, e⟩
      · obtain ⟨t, ht, e⟩ := w347038 n q m h1
        exact ⟨t, List.mem_append_right _ ht, e⟩
    exact w713276 (h t ht)
  · intro h t _
    rw [h]

private lemma w032448 (n : ℕ) (ok : ℕ → Bool) (p : w310290) (h : w045376 n ok p = true) :
    ∀ v ∈ (p.v324270 n).vars, ok v = true := by
  intro v w573381
  rw [mem_vars_iff_mem_support] at w573381
  obtain ⟨d, hd, w624778⟩ := w573381
  obtain ⟨t, ht, rfl⟩ := w347038 n p d (mem_support_iff.1 hd)
  unfold w045376 at h
  rw [List.all_eq_true] at h
  have h1 := h t ht
  rw [List.all_eq_true] at h1
  have h2 := h1 v (List.mem_range.2 v.2)
  rw [Finsupp.mem_support_iff, w486314] at w624778
  rw [Bool.or_eq_true, beq_iff_eq] at h2
  exact h2.resolve_right w624778

private lemma w807972 (n : ℕ) (i : Fin n) (d : ℕ) (p : w310290) (hd : 0 < d)
    (h : ∀ t ∈ p, t.1.getD i 0 < d) : (p.v324270 n).degreeOf i < d := by
  rw [degreeOf_lt_iff hd]
  intro m hm
  obtain ⟨t, ht, rfl⟩ := w347038 n p m (mem_support_iff.1 hm)
  exact h t ht

private lemma w281917 (e : List ℕ) (n : ℕ) : (e.take n).sum = ∑ i : Fin n, e.getD i 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.take_add_one, List.sum_append, ih, Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last, List.getD_eq_getElem?_getD]
    cases e[n]? <;> simp

private lemma w690311 (n : ℕ) (p : w310290) :
    (p.v324270 n).totalDegree ≤ size n p := by
  unfold totalDegree
  apply Finset.sup_le
  intro m hm
  obtain ⟨t, ht, rfl⟩ := w347038 n p m (mem_support_iff.1 hm)
  rw [Finsupp.sum_fintype _ _ (by simp)]
  simp only [w486314]
  rw [← w281917]
  unfold size
  exact le_trans (Nat.le_add_right _ _) (List.le_sum_of_mem (List.mem_map_of_mem ht))

private lemma w821056 (n : ℕ) (p : w310290) (a : Fin n →₀ ℕ) :
    |(p.v324270 n).coeff a| ≤ size n p := by
  induction p with
  | nil => simp [w375693, size]
  | cons t p ih =>
    have hs : size n (t :: p) = (t.1.take n).sum + t.2.natAbs + size n p := by
      simp only [size, List.map_cons, List.sum_cons]
    rw [w759622, hs, Nat.cast_add, Nat.cast_add]
    have h1 : |(if w488886 n t.1 = a then t.2 else 0)| ≤ (t.2.natAbs : ℤ) := by
      split_ifs
      · exact (Int.abs_eq_natAbs _).le
      · simp
    have h2 : (0 : ℤ) ≤ ((t.1.take n).sum : ℕ) := Nat.cast_nonneg _
    have h3 := abs_add_le (if w488886 n t.1 = a then t.2 else 0) ((v324270 n p).coeff a)
    linarith

end w310290

open w310290 in
theorem w062430 : w868571 :=
  ⟨w445292, w144835, w996143, w457235, w477024, w117859, w876529,
    fun n lam p h => w713459 n lam p h, w292094, w400674, w821458,
    w032448, fun n p => ⟨w690311 n p, w821056 n p⟩,
    fun n i d p hd h => w807972 n i d p hd h⟩

end w439130.w611278
