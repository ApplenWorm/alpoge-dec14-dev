import P.M83199

noncomputable section

open MvPolynomial
open scoped LaurentSeries

namespace w439130.w705092.w151119.w482357
open w541206 w541206.v476208

section Regular

variable {R : Type} [CommRing R]

private def w192970 (l : Fin 3 → R) : w042895 R := ∑ i, C (l i) * MvPolynomial.X i

private lemma w465771 (l : Fin 3 → R) (m : ℕ) : (w192970 l ^ m).IsHomogeneous m := by
  have h : (w192970 l).IsHomogeneous 1 :=
    IsHomogeneous.sum _ _ _ fun i _ => isHomogeneous_C_mul_X (l i) i
  simpa using h.pow m

private lemma w247304 (l : Fin 3 → R) (X : Fin 3 → R⸨X⸩) :
    aeval X (w192970 l) = ∑ i, l i • X i := by
  simp only [w192970, map_sum, map_mul, aeval_C, aeval_X]
  exact Finset.sum_congr rfl fun i _ => (w075639 _ _).symm

private lemma w351036 {X : Fin 3 → R⸨X⸩} {y z : R⸨X⸩} (hy : v024771 X y) (hz : v024771 X z) :
    v024771 X (y + z) := by
  intro l hl
  obtain ⟨n, H, hH, w157985⟩ := hy l hl
  obtain ⟨m, K, hK, w769612⟩ := hz l hl
  refine ⟨n + m, H * w192970 l ^ m + K * w192970 l ^ n, ?_, ?_⟩
  · refine (hH.mul (w465771 l m)).add ?_
    rw [add_comm]
    exact hK.mul (w465771 l n)
  · rw [map_add, map_mul, map_mul, map_pow, map_pow, w247304, ← w157985, ← w769612]
    ring

private lemma w962337 {X : Fin 3 → R⸨X⸩} {y z : R⸨X⸩} (hy : v024771 X y) (hz : v024771 X z) :
    v024771 X (y * z) := by
  intro l hl
  obtain ⟨n, H, hH, w157985⟩ := hy l hl
  obtain ⟨m, K, hK, w769612⟩ := hz l hl
  refine ⟨n + m, H * K, hH.mul hK, ?_⟩
  rw [map_mul, ← w157985, ← w769612]
  ring

private lemma w863335 (X : Fin 3 → R⸨X⸩) (r : R) : v024771 X (algebraMap R R⸨X⸩ r) := by
  intro l _
  exact ⟨0, C r, isHomogeneous_C _ r, by simp⟩

private def w787058 (X : Fin 3 → R⸨X⸩) : Subalgebra R R⸨X⸩ where
  carrier := {y | v024771 X y}
  mul_mem' := w962337
  add_mem' := w351036
  algebraMap_mem' := w863335 X

private lemma w755030 {X : Fin 3 → R⸨X⸩} {y : R⸨X⸩} (h : y ∈ v110816 X) : v024771 X y :=
  Algebra.adjoin_le (S := w787058 X) (fun _ h => h) h

end Regular


section w930170

variable {E : Type} [Field E]

private def w293334 (o : ℤ) (a : E) (y : E⸨X⸩) : Prop := y.coeff o = a ∧ ∀ n < o, y.coeff n = 0

private lemma w293334.eq {o : ℤ} {a : E} {y : E⸨X⸩} (h : w293334 o a y) (ha : a ≠ 0) :
    y ≠ 0 ∧ y.order = o ∧ y.leadingCoeff = a := by
  have hy : y ≠ 0 := HahnSeries.ne_zero_of_coeff_ne_zero (h.1.symm ▸ ha)
  have hle : y.order ≤ o := HahnSeries.order_le_of_coeff_ne_zero (h.1.symm ▸ ha)
  have w112245 : o ≤ y.order := by
    by_contra hlt
    exact hy (HahnSeries.coeff_order_eq_zero.1 (h.2 _ (lt_of_not_ge hlt)))
  have ho : y.order = o := le_antisymm hle w112245
  exact ⟨hy, ho, by rw [HahnSeries.leadingCoeff_eq, ho, h.1]⟩

private lemma w428197 (y : E⸨X⸩) : w293334 y.order y.leadingCoeff y :=
  ⟨HahnSeries.leadingCoeff_eq.symm, fun _ hn => HahnSeries.coeff_eq_zero_of_lt_order hn⟩

private lemma w293334.mul {o o' : ℤ} {a b : E} {y z : E⸨X⸩} (hy : w293334 o a y) (hz : w293334 o' b z) (ha : a ≠ 0)
    (hb : b ≠ 0) : w293334 (o + o') (a * b) (y * z) := by
  obtain ⟨hy0, hyo, w352298⟩ := hy.eq ha
  obtain ⟨w333658, w884877, w147078⟩ := hz.eq hb
  have h := w428197 (y * z)
  rwa [HahnSeries.order_mul hy0 w333658, HahnSeries.leadingCoeff_mul, hyo, w884877, w352298, w147078] at h

private lemma w293334.pow {k : ℕ} {y : E⸨X⸩} (hy : w293334 (-(k : ℤ)) 1 y) (j : ℕ) :
    w293334 (-((k * j : ℕ) : ℤ)) 1 (y ^ j) := by
  induction j with
  | zero => exact ⟨by simp, fun n hn => by simp only [Nat.mul_zero, Nat.cast_zero, neg_zero] at hn; simp [HahnSeries.coeff_one, hn.ne]⟩
  | succ j ih =>
    have h := ih.mul hy one_ne_zero one_ne_zero
    have e : (-((k * (j + 1) : ℕ) : ℤ)) = -((k * j : ℕ) : ℤ) + -(k : ℤ) := by push_cast; ring
    rw [mul_one] at h
    rw [pow_succ, e]
    exact h

private lemma w293334.v815015 {o : ℤ} {a : E} {y w : E⸨X⸩} (h : w293334 o a y) (hw : ∀ n ≤ o, w.coeff n = 0) :
    w293334 o a (y + w) :=
  ⟨by rw [HahnSeries.coeff_add, h.1, hw o le_rfl, add_zero], fun n hn => by
    rw [HahnSeries.coeff_add, h.2 n hn, hw n hn.le, add_zero]⟩

private lemma w308443 {k : ℕ} {y : E⸨X⸩} (hy : w371391 k y) : w293334 (-(k : ℤ)) 1 y := hy

private lemma w821372 {k : ℕ} (hk : 0 < k) {y : E⸨X⸩} (hy : w371391 k y) (P : Polynomial E) :
    w293334 (-((k * P.natDegree : ℕ) : ℤ)) P.leadingCoeff (Polynomial.aeval y P) := by
  rw [Polynomial.aeval_def, Polynomial.eval₂_eq_sum_range, Finset.sum_range_succ, add_comm]
  simp only [← w075639]
  have htop : w293334 (-((k * P.natDegree : ℕ) : ℤ)) P.leadingCoeff (P.coeff P.natDegree • y ^ P.natDegree) := by
    have h := (w308443 hy).pow P.natDegree
    refine ⟨?_, fun n hn => ?_⟩
    · rw [HahnSeries.coeff_smul, h.1, smul_eq_mul, mul_one, Polynomial.coeff_natDegree]
    · rw [HahnSeries.coeff_smul, h.2 n hn, smul_zero]
  refine htop.v815015 fun n hn => ?_
  rw [HahnSeries.coeff_sum]
  refine Finset.sum_eq_zero fun j hj => ?_
  have hj' : k * j < k * P.natDegree := Nat.mul_lt_mul_of_pos_left (Finset.mem_range.1 hj) hk
  have : ((k * j : ℕ) : ℤ) < ((k * P.natDegree : ℕ) : ℤ) := by exact_mod_cast hj'
  rw [HahnSeries.coeff_smul, ((w308443 hy).pow j).2 n (by linarith), smul_zero]

private lemma w005638 {K : ℕ} (hK : 0 < K) {i j : Fin K} {d d' : ℕ}
    (h : -((K * d : ℕ) : ℤ) + -(((K + 1) * (i : ℕ) : ℕ) : ℤ) = -((K * d' : ℕ) : ℤ) + -(((K + 1) * (j : ℕ) : ℕ) : ℤ)) :
    i = j := by
  push_cast at h
  have hij : ((i : ℕ) : ℤ) - (j : ℕ) = K * ((d' : ℤ) - d - (i : ℕ) + (j : ℕ)) := by linear_combination (-1 : ℤ) * h
  have hi : ((i : ℕ) : ℤ) < K := by exact_mod_cast i.2
  have hj : ((j : ℕ) : ℤ) < K := by exact_mod_cast j.2
  have hK' : (0 : ℤ) < K := by exact_mod_cast hK
  have hm : (d' : ℤ) - d - (i : ℕ) + (j : ℕ) = 0 := by
    rcases lt_trichotomy ((d' : ℤ) - d - (i : ℕ) + (j : ℕ)) 0 with hlt | heq | hgt
    · nlinarith
    · exact heq
    · nlinarith
  rw [hm, mul_zero] at hij
  exact Fin.ext (by omega)

private lemma w388242 {g : ℕ} (hg : 0 < g) {y z : E⸨X⸩} (hy : w371391 (2 * g) y)
    (hz : w371391 (2 * g + 1) z) (P : Fin (2 * g) → Polynomial E) (hP : ∃ i, P i ≠ 0) :
    ∑ i, Polynomial.aeval y (P i) * z ^ (i : ℕ) ≠ 0 := by
  classical
  set o : Fin (2 * g) → ℤ := fun i =>
    -((2 * g * (P i).natDegree : ℕ) : ℤ) + -(((2 * g + 1) * (i : ℕ) : ℕ) : ℤ) with ho
  have hlead : ∀ i, P i ≠ 0 → w293334 (o i) ((P i).leadingCoeff * 1) (Polynomial.aeval y (P i) * z ^ (i : ℕ)) :=
    fun i hi => (w821372 (by omega) hy (P i)).mul ((w308443 hz).pow i)
      (Polynomial.leadingCoeff_ne_zero.2 hi) one_ne_zero
  set s := Finset.univ.filter fun i => P i ≠ 0
  have hs : s.Nonempty := by
    obtain ⟨i, hi⟩ := hP
    exact ⟨i, by simp [s, hi]⟩
  obtain ⟨i₀, w646152, w159613⟩ := s.exists_min_image o hs
  have hi₀ : P i₀ ≠ 0 := (Finset.mem_filter.1 w646152).2
  intro hsum
  have hc := congrArg (fun w : E⸨X⸩ => w.coeff (o i₀)) hsum
  simp only [HahnSeries.coeff_sum, HahnSeries.coeff_zero] at hc
  rw [Finset.sum_eq_single i₀] at hc
  · rw [(hlead i₀ hi₀).1, mul_one] at hc
    exact Polynomial.leadingCoeff_ne_zero.2 hi₀ hc
  · intro i _ w713276
    by_cases hi : P i = 0
    · simp [hi]
    · refine (hlead i hi).2 _ (lt_of_le_of_ne (w159613 i (by simp [s, hi])) fun heq => w713276 ?_)
      exact (w005638 (by omega) heq).symm
  · intro h
    exact absurd (Finset.mem_univ i₀) h

end w930170

section Generators

variable {E : Type} [Field E]

private lemma w214625 (cells : v174840) {g : ℕ} (hg : 0 < g) (C : w569116 E g) (hC : C.v225906)
    {A : Subalgebra E E⸨X⸩} (w050874 : C.ring = A) {y z : E⸨X⸩} (hy : y ∈ A) (hz : z ∈ A) (w895458 : w371391 (2 * g) y)
    (w172296 : w371391 (2 * g + 1) z) {a : E⸨X⸩} (ha : a ∈ A) :
    ∃ r ∈ Algebra.adjoin E {y}, r ≠ 0 ∧ r * a ∈ Algebra.adjoin E {y, z} := by
  classical
  set y' : A := ⟨y, hy⟩
  set z' : A := ⟨z, hz⟩
  obtain ⟨hfin, hrank⟩ := ((cells.w930249.w811665 E g A).2 C hC w050874).2.2 (2 * g) y' w895458 (by omega)
  set S := Algebra.adjoin E {y'}
  let v : Fin (2 * g + 1) → A := Fin.cons ⟨a, ha⟩ (fun i : Fin (2 * g) => z' ^ (i : ℕ))
  have w573381 : ¬ LinearIndependent S v := by
    intro h
    have := h.fintype_card_le_finrank
    rw [hrank, Fintype.card_fin] at this
    omega
  obtain ⟨c, hc, i, hi⟩ := Fintype.not_linearIndependent_iff.1 w573381
  rw [Fin.sum_univ_succ] at hc
  have w107972 : ∀ (s : S) (w : A), ((s • w : A) : E⸨X⸩) = ((s : A) : E⸨X⸩) * w := fun s w => rfl
  have hc' := congrArg (fun w : A => (w : E⸨X⸩)) hc
  simp only [Subalgebra.coe_add, AddSubmonoidClass.coe_finsetSum, Subalgebra.coe_zero, w107972] at hc'
  have hmem : ∀ s : S, ((s : A) : E⸨X⸩) ∈ Algebra.adjoin E {y} := by
    intro s
    have w428092 : S.map A.val = Algebra.adjoin E {y} := by
      rw [AlgHom.map_adjoin, Set.image_singleton]
      rfl
    rw [← w428092]
    exact ⟨s, s.2, rfl⟩
  have w713276 : ∀ s : S, s ≠ 0 → ((s : A) : E⸨X⸩) ≠ 0 := fun s hs h =>
    hs (Subtype.ext (Subtype.ext h))
  have hsub : Algebra.adjoin E {y} ≤ Algebra.adjoin E {y, z} :=
    Algebra.adjoin_mono (Set.singleton_subset_iff.2 (Set.mem_insert _ _))
  have hz' : z ∈ Algebra.adjoin E {y, z} := Algebra.subset_adjoin (Set.mem_insert_of_mem _ rfl)
  have h0 : c 0 ≠ 0 := by
    intro h0
    rw [h0] at hc'
    simp only [ZeroMemClass.coe_zero, zero_mul, zero_add] at hc'
    have hP : ∀ j : Fin (2 * g), ∃ P : Polynomial E, Polynomial.aeval y P = ((c j.succ : A) : E⸨X⸩) := by
      intro j
      have := hmem (c j.succ)
      rw [Algebra.adjoin_singleton_eq_range_aeval] at this
      exact this
    choose P hP using hP
    refine w388242 hg w895458 w172296 P ?_ ?_
    · induction i using Fin.cases with
      | zero => exact absurd h0 hi
      | succ j =>
        refine ⟨j, fun w855329 => w713276 _ hi ?_⟩
        rw [← hP j, w855329, map_zero]
    · rw [← hc']
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [hP j]
      simp [v, z']
  refine ⟨((c 0 : A) : E⸨X⸩), hmem _, w713276 _ h0, ?_⟩
  have hra : ((c 0 : A) : E⸨X⸩) * a = -∑ j : Fin (2 * g), ((c j.succ : A) : E⸨X⸩) * z ^ (j : ℕ) := by
    rw [eq_neg_iff_add_eq_zero, ← hc']
    simp [v, z']
  rw [hra]
  exact neg_mem (Subalgebra.sum_mem _ fun j _ => mul_mem (hsub (hmem _)) (pow_mem hz' _))

theorem w795648 (cells : v174840) {g : ℕ} (hg : 0 < g) {G : w042895 E} {x : Fin 3 → E}
    {X : Fin 3 → E⸨X⸩} {ρ : E⸨X⸩} (hX : w863326 G x X ρ) (C : w569116 E g) (hC : C.v225906) (w050874 : C.ring = v110816 X)
    (l : Fin 3 → E) (hl : ∑ i, l i * x i = 0) (w764872 : ∑ i, l i • X i ≠ 0) (c : E⸨X⸩) (hc : c ≠ 0)
    (w562137 : ∀ j, c * X j ∈ v110816 X) (y z : E⸨X⸩) (hy : y ∈ v110816 X) (hz : z ∈ v110816 X)
    (w895458 : w371391 (2 * g) y) (w172296 : w371391 (2 * g + 1) z) :
    ∃ (c' : E⸨X⸩) (n : ℕ) (H H' : w042895 E), c' ≠ 0 ∧ (∀ j, c' * X j ∈ Algebra.adjoin E {y, z}) ∧
      H.IsHomogeneous n ∧ H'.IsHomogeneous n ∧ aeval X H' ≠ 0 ∧ y * aeval X H' = z * aeval X H := by
  classical
  have w333658 : z ≠ 0 := fun h => by simp [h, w371391] at w172296
  have hl' : ∑ i, l i * (X i).coeff 0 = 0 := by simpa [fun i => (hX.2.1 i).1] using hl
  obtain ⟨n, w947202, w471291, w157985⟩ := w755030 hy l hl'
  obtain ⟨m, w134706, w387121, w787437⟩ := w755030 hz l hl'
  choose r hr hr0 hra using fun j => w214625 cells hg C hC w050874 hy hz w895458 w172296 (w562137 j)
  have hsub : Algebra.adjoin E {y} ≤ Algebra.adjoin E {y, z} :=
    Algebra.adjoin_mono (Set.singleton_subset_iff.2 (Set.mem_insert _ _))
  refine ⟨(∏ k, r k) * c, n + m, w947202 * w192970 l ^ m, w134706 * w192970 l ^ n,
    mul_ne_zero (Finset.prod_ne_zero_iff.2 fun k _ => hr0 k) hc, fun j => ?_,
    w471291.mul (w465771 l m), ?_, ?_, ?_⟩
  · rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j)]
    have e : r j * (∏ k ∈ Finset.univ.erase j, r k) * c * X j =
        (∏ k ∈ Finset.univ.erase j, r k) * (r j * (c * X j)) := by ring
    rw [e]
    exact mul_mem (Subalgebra.prod_mem _ fun k _ => hsub (hr k)) (hra j)
  · rw [add_comm]
    exact w387121.mul (w465771 l n)
  · rw [map_mul, map_pow, w247304, ← w787437]
    exact mul_ne_zero (mul_ne_zero w333658 (pow_ne_zero _ w764872)) (pow_ne_zero _ w764872)
  · rw [map_mul, map_pow, map_mul, map_pow, w247304, ← w157985, ← w787437]
    ring

end Generators

end w439130.w705092.w151119.w482357
