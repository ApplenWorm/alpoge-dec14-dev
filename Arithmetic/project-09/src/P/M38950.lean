import P.M55803

noncomputable section

namespace w439130.w824234.w000834

open MvPolynomial V.w052580

theorem w820787 {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S) (x : ℕ → R) (p : v107705) :
    p.val (φ ∘ x) = φ (p.val x) := by
  induction p with
  | nil => simp [v107705.val]
  | cons m p ih =>
    simp only [v107705.val, List.map_cons, List.sum_cons] at ih ⊢
    rw [map_add, ih, map_mul, map_list_prod, List.map_map]
    split_ifs <;> simp

theorem v281767 (h : w173926) (f : MvPolynomial ℕ ℤ) :
    ∃ r : v107705, ∀ (R : Type) [CommRing R] (x : ℕ → R), r.val x = aeval x f := by
  obtain ⟨r, hr, -⟩ := (h [] []).2.2.2.2.2.2 f
  exact ⟨r, fun R _ x => by rw [(h r []).2.2.2.2.2.1 R x, hr]⟩

theorem w572598 (h : w173926) (p : v107705) (l : ℕ) {R : Type} [CommRing R] (x : ℕ → R) :
    (p.v187407 l).val x = aeval x (pderiv l (p.val (X : ℕ → MvPolynomial ℕ ℤ))) := by
  rw [(h _ []).2.2.2.2.2.1 R x, (h p []).2.2.2.1 l]

theorem w936188 {R B : Type} [CommRing R] [CommRing B] [Algebra R B] [Algebra ℤ B] (δ : Derivation R B B) (x : ℕ → B)
    (S : Finset ℕ) (hS : ∀ k ∉ S, δ (x k) = 0) (P : MvPolynomial ℕ ℤ) :
    δ (aeval x P) = ∑ k ∈ S, aeval x (pderiv k P) * δ (x k) := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    rw [aeval_C, show algebraMap ℤ B a = algebraMap R B a by simp, Derivation.map_algebraMap]
    simp
  | add p q hp hq => simp [hp, hq, add_mul, Finset.sum_add_distrib]
  | mul_X p i hp =>
    rw [map_mul, aeval_X, Derivation.leibniz, hp]
    simp only [Derivation.leibniz, pderiv_X, map_add, map_mul, smul_eq_mul, aeval_X, add_mul,
      Finset.sum_add_distrib, Pi.single_apply]
    by_cases hi : i ∈ S
    · simp [hi, Finset.mul_sum, mul_comm, mul_left_comm]
    · simp [hi, hS i hi, Finset.mul_sum, mul_comm, mul_left_comm]

theorem w532409 {K ι : Type} [Field K] [CharZero K] (x : ι → K) {y : K}
    (hy : y ∈ Algebra.adjoin ℚ (Set.range x)) :
    ∃ (P : MvPolynomial ι ℤ) (d : ℕ), 0 < d ∧ (d : K) * y = aeval x P := by
  induction hy using Algebra.adjoin_induction with
  | mem y hy =>
    obtain ⟨i, rfl⟩ := hy
    exact ⟨X i, 1, one_pos, by simp⟩
  | algebraMap q =>
    refine ⟨C q.num, q.den, q.den_pos, ?_⟩
    rw [aeval_C, algebraMap_int_eq, eq_intCast, eq_ratCast, Rat.cast_def]
    have : (q.den : K) ≠ 0 := Nat.cast_ne_zero.mpr q.den_nz
    field_simp
  | add y z _ _ hy hz =>
    obtain ⟨P, d, hd, h1⟩ := hy
    obtain ⟨Q, e, he, h2⟩ := hz
    refine ⟨C (e : ℤ) * P + C (d : ℤ) * Q, d * e, Nat.mul_pos hd he, ?_⟩
    simp [← h1, ← h2, map_natCast]
    ring
  | mul y z _ _ hy hz =>
    obtain ⟨P, d, hd, h1⟩ := hy
    obtain ⟨Q, e, he, h2⟩ := hz
    refine ⟨P * Q, d * e, Nat.mul_pos hd he, ?_⟩
    rw [map_mul, ← h1, ← h2]
    push_cast
    ring

@[simp] theorem v176007 {R : Type} (a : R) (x : ℕ → R) : v189870 a x 0 = a := rfl

@[simp] theorem v260245 {R : Type} (a : R) (x : ℕ → R) (i : ℕ) : v189870 a x (i + 1) = x i := rfl

theorem w874790 {R : Type} [Zero R] (T : List ℕ) (x : ℕ → R) {l : ℕ} (h : l < T.length) :
    v918387 T x l = x T[l] := by
  simp [v918387, List.getD_eq_getElem?_getD, h]

theorem w216624 {R : Type} [Zero R] (T : List ℕ) (x : ℕ → R) {l : ℕ} (h : T.length ≤ l) :
    v918387 T x l = 0 := by
  simp [v918387, List.getD_eq_getElem?_getD, List.getElem?_eq_none (by simpa using h)]

theorem w757863 {R : Type} [Zero R] (N : ℕ) (x : ℕ → R) {i : ℕ} (h : i < N) : v918387 (List.range N) x i = x i := by
  rw [w874790 _ _ (by simpa using h), List.getElem_range]

end w439130.w824234.w000834
