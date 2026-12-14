import P.M21499

namespace w277889

open MvPolynomial

variable {K : Type} [CommRing K] {m n : ℕ} {z w : K}

theorem w624957.mono (h : w624957 m z) (hmn : m ≤ n) : w624957 n z := by
  obtain ⟨l, h1, h2, h3⟩ := h
  exact ⟨l, h1.trans hmn, h2, h3⟩

theorem w624957.v665726 : w624957 n (0 : K) := by
  exact ⟨0, by simp, by simp, by simp⟩

theorem w624957.w251297 (h : IsOfFinOrder z) : w624957 1 z := by
  exact ⟨{z}, by simp, by simpa using h, by simp⟩

theorem w624957.v456241 (k : ℤ) : w624957 k.natAbs (k : K) := by
  have hneg : IsOfFinOrder (-1 : K) := isOfFinOrder_iff_pow_eq_one.2 ⟨2, two_pos, by ring⟩
  obtain ⟨a, rfl | rfl⟩ := k.eq_nat_or_neg
  · exact ⟨Multiset.replicate a 1, by simp,
      fun ζ hζ => Multiset.eq_of_mem_replicate hζ ▸ IsOfFinOrder.one, by simp⟩
  · exact ⟨Multiset.replicate a (-1), by simp,
      fun ζ hζ => Multiset.eq_of_mem_replicate hζ ▸ hneg, by simp⟩

theorem w624957.add (hz : w624957 m z) (hw : w624957 n w) : w624957 (m + n) (z + w) := by
  obtain ⟨l, h1, h2, h3⟩ := hz
  obtain ⟨l', w860464, h2', w977972⟩ := hw
  refine ⟨l + l', by simpa using Nat.add_le_add h1 w860464, fun ζ hζ => ?_, by simp [h3, w977972]⟩
  rcases Multiset.mem_add.1 hζ with h | h
  exacts [h2 ζ h, h2' ζ h]

theorem w624957.mul (hz : w624957 m z) (hw : w624957 n w) : w624957 (m * n) (z * w) := by
  obtain ⟨l, h1, h2, rfl⟩ := hz
  obtain ⟨l', w860464, h2', rfl⟩ := hw
  refine ⟨l.bind fun x => l'.map fun y => x * y, ?_, fun ζ hζ => ?_, ?_⟩
  · simpa [Multiset.card_bind] using Nat.mul_le_mul h1 w860464
  · obtain ⟨x, hx, hζ⟩ := Multiset.mem_bind.1 hζ
    obtain ⟨y, hy, rfl⟩ := Multiset.mem_map.1 hζ
    exact (h2 x hx).mul (h2' y hy)
  · rw [Multiset.sum_bind]
    simp only [Multiset.sum_map_mul_left (f := fun y : K => y), Multiset.map_id']
    rw [Multiset.sum_map_mul_right (f := fun y : K => y), Multiset.map_id']

theorem w624957.v480196 (hz : w624957 m z) : w624957 m (-z) := by
  have hneg : IsOfFinOrder (-1 : K) := isOfFinOrder_iff_pow_eq_one.2 ⟨2, two_pos, by ring⟩
  simpa using (w624957.w251297 hneg).mul hz

theorem w624957.v078602 {ι : Type} {s : Finset ι} {z : ι → K} (h : ∀ i ∈ s, w624957 n (z i)) :
    w624957 (s.card * n) (∑ i ∈ s, z i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using w624957.v665726
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.card_insert_of_notMem hi, add_mul, one_mul, add_comm _ n]
    exact (h i (Finset.mem_insert_self i s)).add (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem w624957.w958405 {K : Type} [Field K] {z : K} (h : w624957 n z) (v : AbsoluteValue K ℝ) :
    v z ≤ n ∧ (IsNonarchimedean v → v z ≤ 1) := by
  obtain ⟨l, h1, h2, rfl⟩ := h
  have w313712 : ∀ ζ ∈ l, v ζ = 1 := fun ζ hζ => by
    obtain ⟨k, hk, w827547⟩ := isOfFinOrder_iff_pow_eq_one.1 (h2 ζ hζ)
    have : v ζ ^ k = 1 := by rw [← map_pow, w827547, map_one]
    exact (pow_eq_one_iff_of_nonneg (v.nonneg ζ) hk.ne').1 this
  have key : v l.sum ≤ l.card ∧ (IsNonarchimedean v → v l.sum ≤ 1) := by
    clear h1 h2
    induction l using Multiset.induction_on with
    | empty => simp
    | cons x l ih =>
      obtain ⟨ih1, ih2⟩ := ih fun ζ hζ => w313712 ζ (Multiset.mem_cons_of_mem hζ)
      have hx := w313712 x (Multiset.mem_cons_self x l)
      rw [Multiset.sum_cons, Multiset.card_cons]
      refine ⟨?_, fun w573381 => (w573381 x l.sum).trans (max_le hx.le (ih2 w573381))⟩
      have := v.add_le x l.sum
      push_cast
      linarith
  exact ⟨key.1.trans (by exact_mod_cast h1), key.2⟩

variable {σ : Type} [Fintype σ] {A B : ℕ}

private theorem w031565 [DecidableEq σ] (d : σ →₀ ℕ) :
    (Finset.HasAntidiagonal.antidiagonal d).card ≤ (d.degree + 2) ^ Fintype.card σ := by
  have h : (Finset.HasAntidiagonal.antidiagonal d).card ≤
      (Fintype.piFinset fun _ : σ => Finset.range (d.degree + 2)).card := by
    refine Finset.card_le_card_of_injOn (fun p => ⇑p.1) (fun p hp => ?_) fun p hp q hq hpq => ?_
    · have hp' : p.1 + p.2 = d := Finset.HasAntidiagonal.mem_antidiagonal.1 hp
      refine Finset.mem_coe.2 (Fintype.mem_piFinset.2 fun j => Finset.mem_range.2 ?_)
      have h1 : p.1 j + p.2 j = d j := by rw [← hp', Finsupp.add_apply]
      have h2 : d j ≤ d.degree := Finsupp.le_degree j d
      show p.1 j < d.degree + 2
      omega
    · have hp' : p.1 + p.2 = d := Finset.HasAntidiagonal.mem_antidiagonal.1 hp
      have hq' : q.1 + q.2 = d := Finset.HasAntidiagonal.mem_antidiagonal.1 hq
      have h1 : p.1 = q.1 := DFunLike.coe_injective hpq
      exact Prod.ext h1 (add_left_cancel (a := q.1) (by rw [hq', ← h1, hp']))
  simpa using h

theorem w844975 {a b : MvPowerSeries σ ℂ}
    (ha : ∀ d, w624957 ((d.degree + 2) ^ A) (MvPowerSeries.coeff d a))
    (hb : ∀ d, w624957 ((d.degree + 2) ^ B) (MvPowerSeries.coeff d b)) (d : σ →₀ ℕ) :
    w624957 ((d.degree + 2) ^ (A + B + Fintype.card σ)) (MvPowerSeries.coeff d (a * b)) := by
  classical
  rw [MvPowerSeries.coeff_mul]
  have w220495 : ∀ p ∈ Finset.HasAntidiagonal.antidiagonal d, w624957 ((d.degree + 2) ^ (A + B))
      (MvPowerSeries.coeff p.1 a * MvPowerSeries.coeff p.2 b) := fun p hp => by
    have hd : p.1.degree + p.2.degree = d.degree := by
      rw [← map_add, Finset.HasAntidiagonal.mem_antidiagonal.1 hp]
    refine ((ha p.1).mul (hb p.2)).mono ?_
    rw [pow_add]
    exact Nat.mul_le_mul (Nat.pow_le_pow_left (by omega) _) (Nat.pow_le_pow_left (by omega) _)
  refine (w624957.v078602 w220495).mono ?_
  rw [pow_add _ (A + B), mul_comm]
  exact Nat.mul_le_mul_left _ (w031565 d)

theorem w572801 {ι : Type} {a : ι → MvPowerSeries σ ℂ}
    (ha : ∀ i d, w624957 ((d.degree + 2) ^ B) (MvPowerSeries.coeff d (a i))) (e : ι →₀ ℕ) (d : σ →₀ ℕ) :
    w624957 ((d.degree + 2) ^ (e.degree * (B + Fintype.card σ)))
      (MvPowerSeries.coeff d (aeval a (monomial e (1 : ℂ)))) := by
  classical
  induction hk : e.degree generalizing e d with
  | zero =>
    obtain rfl : e = 0 := (Finsupp.degree_eq_zero_iff e).1 hk
    have h1 : aeval a (monomial (0 : ι →₀ ℕ) (1 : ℂ)) = 1 := map_one _
    rw [h1, MvPowerSeries.coeff_one, zero_mul, pow_zero]
    split_ifs
    exacts [w624957.w251297 IsOfFinOrder.one, w624957.v665726]
  | succ k ih =>
    have he : e ≠ 0 := by
      rintro rfl
      simp at hk
    obtain ⟨i, hi⟩ := Finsupp.support_nonempty_iff.2 he
    have hle : Finsupp.single i 1 ≤ e :=
      Finsupp.single_le_iff.2 (Nat.one_le_iff_ne_zero.2 (Finsupp.mem_support_iff.1 hi))
    obtain ⟨e', rfl⟩ := exists_add_of_le hle
    have hk' : e'.degree = k := by
      rw [map_add, Finsupp.degree_single] at hk
      omega
    have h1 : aeval a (monomial (Finsupp.single i 1 + e') (1 : ℂ)) = a i * aeval a (monomial e' (1 : ℂ)) := by
      rw [monomial_single_add, map_mul, pow_one, aeval_X]
    rw [h1]
    refine (w844975 (ha i) (fun d => ih e' d hk') d).mono (le_of_eq ?_)
    congr 1
    ring

end w277889
