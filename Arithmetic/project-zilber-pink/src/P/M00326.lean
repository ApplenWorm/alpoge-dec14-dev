import Mathlib
import P.M81519

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace w733392.V.w067687

open Polynomial

noncomputable section

variable {K : Type*} [Field K]

def w005941 (p : K[X]) (d : ℕ) (c : K) : Prop := p.natDegree ≤ d ∧ p.coeff d = c

theorem v603401 {p q : K[X]} {a b : ℕ} {α β : K} (hp : w005941 p a α) (hq : w005941 q b β) :
    w005941 (p * q) (a + b) (α * β) :=
  ⟨natDegree_mul_le_of_le hp.1 hq.1, by rw [coeff_mul_add_eq_of_natDegree_le hp.1 hq.1, hp.2, hq.2]⟩

theorem v669099 {p q : K[X]} {d : ℕ} {α β : K} (hp : w005941 p d α) (hq : w005941 q d β) :
    w005941 (p + q) d (α + β) :=
  ⟨(natDegree_add_le p q).trans (max_le hp.1 hq.1), by rw [coeff_add, hp.2, hq.2]⟩

theorem w623899 {p q : K[X]} {d : ℕ} {α β : K} (hp : w005941 p d α) (hq : w005941 q d β) :
    w005941 (p - q) d (α - β) :=
  ⟨(natDegree_sub_le p q).trans (max_le hp.1 hq.1), by rw [coeff_sub, hp.2, hq.2]⟩

theorem w221784 {p : K[X]} {d : ℕ} (h : p.natDegree < d) : w005941 p d 0 :=
  ⟨h.le, coeff_eq_zero_of_natDegree_lt h⟩

theorem w670285 {p : K[X]} {d : ℕ} {α : K} (h : w005941 p d α) : w005941 p (d + 1) 0 :=
  w221784 (Nat.lt_succ_of_le h.1)

theorem w362391 {p : K[X]} {d d' : ℕ} {α α' : K} (h : w005941 p d α) (hd : d = d') (ha : α = α') :
    w005941 p d' α' := hd ▸ ha ▸ h

theorem w577716 (a : K) : w005941 (C a) 0 a := ⟨(natDegree_C a).le, coeff_C_zero⟩

theorem w940508 : w005941 (X : K[X]) 1 1 := ⟨natDegree_X_le, coeff_X_one⟩

theorem w497185 {p : K[X]} (h : p.Monic) : w005941 p p.natDegree 1 := ⟨le_rfl, h⟩

theorem w265645 {d : ℕ} {α : K} (h : w005941 (0 : K[X]) d α) : α = 0 := by
  rw [← h.2, coeff_zero]

theorem w448994 {p q : K[X]} {a b D : ℕ} {α β : K} (hp : w005941 p a α) (hq : w005941 q b β)
    (hD : D + 1 = a + b) : w005941 (derivative p * q) D ((a : K) * α * β) := by
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · have : derivative p = 0 := derivative_of_natDegree_zero (Nat.le_zero.1 hp.1)
    rw [this, zero_mul]; simp only [Nat.cast_zero, zero_mul]
    exact ⟨by simp, by simp⟩
  · have hd : w005941 (derivative p) (a - 1) ((a : K) * α) := by
      refine ⟨(natDegree_derivative_le p).trans (Nat.sub_le_sub_right hp.1 1), ?_⟩
      rw [coeff_derivative, Nat.sub_add_cancel ha, hp.2]
      rw [show ((a - 1 : ℕ) : K) + 1 = a by rw [Nat.cast_sub ha]; simp]
      ring
    exact w362391 (v603401 hd hq) (by omega) (by ring)

theorem w928119 {p q : K[X]} {a b D : ℕ} {α β : K} (hp : w005941 p a α) (hq : w005941 q b β)
    (hD : D + 1 = a + b) :
    w005941 (derivative p * q - p * derivative q) D (((a : K) - b) * α * β) := by
  have h1 := w448994 hp hq hD
  have h2 := w448994 hq hp (D := D) (by omega)
  rw [show p * derivative q = derivative q * p by ring]
  exact w362391 (w623899 h1 h2) rfl (by ring)

theorem w093820 (p q : K[X]) (hq : q ≠ 0) :
    w053562 (algebraMap K[X] (RatFunc K) p / algebraMap K[X] (RatFunc K) q) =
      algebraMap K[X] (RatFunc K) (derivative p * q - p * derivative q) /
        (algebraMap K[X] (RatFunc K) q) ^ 2 := by
  set z := algebraMap K[X] (RatFunc K) p / algebraMap K[X] (RatFunc K) q with w080598
  have w573381 : z.denom ≠ 0 := RatFunc.denom_ne_zero z
  have hq' := RatFunc.algebraMap_ne_zero hq
  have hv' := RatFunc.algebraMap_ne_zero w573381
  have key : z.num * q = p * z.denom := by
    apply RatFunc.algebraMap_injective K
    have hz := RatFunc.num_div_denom z
    rw [w080598, div_eq_div_iff hv' hq'] at hz
    rw [map_mul, map_mul]; exact hz
  have w415429 := congrArg derivative key
  simp only [derivative_mul] at w415429
  unfold w053562
  rw [div_eq_div_iff (pow_ne_zero 2 hv') (pow_ne_zero 2 hq'), ← map_pow, ← map_pow, ← map_mul,
    ← map_mul]
  congr 1
  linear_combination (z.denom * q) * w415429 - (derivative z.denom * q + derivative q * z.denom) * key

theorem w304195 (z w : RatFunc K) : w053562 (z - w) = w053562 z - w053562 w := by
  obtain ⟨u, v, w573381, rfl⟩ : ∃ u v : K[X], v ≠ 0 ∧
      z = algebraMap K[X] (RatFunc K) u / algebraMap K[X] (RatFunc K) v :=
    ⟨_, _, RatFunc.denom_ne_zero z, (RatFunc.num_div_denom z).symm⟩
  obtain ⟨u', v', w291978, rfl⟩ : ∃ u v : K[X], v ≠ 0 ∧
      w = algebraMap K[X] (RatFunc K) u / algebraMap K[X] (RatFunc K) v :=
    ⟨_, _, RatFunc.denom_ne_zero w, (RatFunc.num_div_denom w).symm⟩
  have h1 := RatFunc.algebraMap_ne_zero w573381
  have h2 := RatFunc.algebraMap_ne_zero w291978
  have e : algebraMap K[X] (RatFunc K) u / algebraMap K[X] (RatFunc K) v -
      algebraMap K[X] (RatFunc K) u' / algebraMap K[X] (RatFunc K) v' =
      algebraMap K[X] (RatFunc K) (u * v' - v * u') / algebraMap K[X] (RatFunc K) (v * v') := by
    rw [div_sub_div _ _ h1 h2]; simp only [map_mul, map_sub]
  rw [e, w093820 _ _ (mul_ne_zero w573381 w291978), w093820 _ _ w573381, w093820 _ _ w291978]
  simp only [derivative_mul, map_sub, map_mul, map_add]
  field_simp
  ring

theorem w869629 {ι : Type*} (s : Finset ι) (h : ι → RatFunc K)
    (hh : ∀ i ∈ s, ∃ u v : K[X], v.Monic ∧ u.degree < v.degree ∧
      h i = algebraMap K[X] (RatFunc K) u / algebraMap K[X] (RatFunc K) v) :
    ∃ U B : K[X], B.Monic ∧ U.degree < B.degree ∧
      ∑ i ∈ s, h i = algebraMap K[X] (RatFunc K) U / algebraMap K[X] (RatFunc K) B := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, 1, monic_one, by simp, by simp⟩
  | insert a s ha ih =>
    obtain ⟨U, B, hB, w109544, hs⟩ := ih (fun i hi => hh i (Finset.mem_insert_of_mem hi))
    obtain ⟨u, v, w573381, huv, hi⟩ := hh a (Finset.mem_insert_self a s)
    refine ⟨u * B + U * v, v * B, w573381.mul hB, ?_, ?_⟩
    · have hB0 : B.degree ≠ ⊥ := degree_ne_bot.2 hB.ne_zero
      have w961853 : v.degree ≠ ⊥ := degree_ne_bot.2 w573381.ne_zero
      refine (degree_add_le _ _).trans_lt (max_lt ?_ ?_)
      · rw [degree_mul, degree_mul]; exact WithBot.add_lt_add_right hB0 huv
      · rw [degree_mul, degree_mul, add_comm v.degree]; exact WithBot.add_lt_add_right w961853 w109544
    · rw [Finset.sum_insert ha, hs, hi, div_add_div _ _ (RatFunc.algebraMap_ne_zero w573381.ne_zero)
        (RatFunc.algebraMap_ne_zero hB.ne_zero)]
      simp only [map_mul, map_add]
      ring

theorem w404109 {P Q : K[X]} [CharZero K] (hP : P.Monic) (hQ : Q.Monic)
    (h : derivative P * Q = P * derivative Q) : P = Q := by
  have w795580 : P.natDegree = Q.natDegree := by
    rcases Nat.eq_zero_or_pos (P.natDegree + Q.natDegree) with h0 | h0
    · omega
    · have t := w928119 (w497185 hP) (w497185 hQ) (D := P.natDegree + Q.natDegree - 1) (by omega)
      rw [h, sub_self] at t
      have := w265645 t
      simp only [mul_one, sub_eq_zero, Nat.cast_inj] at this
      exact this
  by_contra w713276
  have hW : P - Q ≠ 0 := sub_ne_zero.2 w713276
  have hlt : (P - Q).degree < P.degree :=
    degree_sub_lt_left (by rw [degree_eq_natDegree hP.ne_zero, degree_eq_natDegree hQ.ne_zero, w795580])
      hP.ne_zero (by rw [hP.leadingCoeff, hQ.leadingCoeff])
  have hj : (P - Q).natDegree < Q.natDegree := by
    rw [← w795580]; exact natDegree_lt_natDegree hW hlt
  have w714283 : w005941 (P - Q) (P - Q).natDegree (P - Q).leadingCoeff := ⟨le_rfl, rfl⟩
  have t := w928119 w714283 (w497185 hQ) (D := (P - Q).natDegree + Q.natDegree - 1)
    (by omega)
  have e : derivative (P - Q) * Q - (P - Q) * derivative Q = 0 := by
    rw [derivative_sub]; linear_combination h
  rw [e] at t
  have := w265645 t
  rw [mul_one, mul_eq_zero, sub_eq_zero, Nat.cast_inj] at this
  rcases this with h1 | h1
  · omega
  · exact hW (leadingCoeff_eq_zero.1 h1)


section w569116

variable {w131897 : Type} [Field w131897] [CharZero w131897] [DecidableEq w131897]

theorem w713356 (l : w131897) (C : AddSubgroup (w651222 l).toAffine.Point) [Finite C] :
    (w571884 l C).Finite :=
  Set.Finite.subset (@Set.toFinite _ (C : Set (w651222 l).toAffine.Point) (inferInstanceAs (Finite C)))
    Set.sdiff_subset

theorem w596340 (a b c : w131897) : ∃ u v : w131897[X], v.Monic ∧ u.degree < v.degree ∧
    algebraMap w131897 (RatFunc w131897) a / (RatFunc.X - algebraMap w131897 (RatFunc w131897) b) +
      2 * algebraMap w131897 (RatFunc w131897) c / (RatFunc.X - algebraMap w131897 (RatFunc w131897) b) ^ 2 =
    algebraMap w131897[X] (RatFunc w131897) u / algebraMap w131897[X] (RatFunc w131897) v := by
  refine ⟨C a * (X - C b) + C (2 * c), (X - C b) ^ 2, (monic_X_sub_C b).pow 2, ?_, ?_⟩
  · have h1 : (C a * (X - C b) + C (2 * c)).degree ≤ 1 := by compute_degree
    refine h1.trans_lt ?_
    rw [degree_pow, degree_X_sub_C]
    decide
  · have w713276 : (RatFunc.X - algebraMap w131897 (RatFunc w131897) b) ≠ 0 := by
      rw [← RatFunc.algebraMap_X, RatFunc.algebraMap_eq_C, ← RatFunc.algebraMap_C, ← map_sub]
      exact RatFunc.algebraMap_ne_zero (X_sub_C_ne_zero b)
    simp only [map_add, map_mul, map_sub, map_pow, RatFunc.algebraMap_X, RatFunc.algebraMap_C,
      ← RatFunc.algebraMap_eq_C, map_ofNat]
    field_simp

theorem w742883 (l : w131897) (C : AddSubgroup (w651222 l).toAffine.Point) [Finite C] :
    ∃ U B : w131897[X], B.Monic ∧ U.degree < B.degree ∧
      w248530 l C = algebraMap w131897[X] (RatFunc w131897) (X * B + U) / algebraMap w131897[X] (RatFunc w131897) B := by
  obtain ⟨U, B, hB, w109544, hs⟩ := w869629 (w713356 l C).toFinset
    (fun T => algebraMap w131897 (RatFunc w131897) ((derivative (f l)).eval (w972207 T)) /
        (RatFunc.X - algebraMap w131897 (RatFunc w131897) (w972207 T)) +
      2 * algebraMap w131897 (RatFunc w131897) ((f l).eval (w972207 T)) /
        (RatFunc.X - algebraMap w131897 (RatFunc w131897) (w972207 T)) ^ 2) (fun T _ => w596340 _ _ _)
  refine ⟨U, B, hB, w109544, ?_⟩
  rw [w248530, finsum_mem_eq_finite_toFinset_sum _ (w713356 l C), hs, map_add, map_mul,
    RatFunc.algebraMap_X, add_div, mul_div_cancel_right₀ _ (RatFunc.algebraMap_ne_zero hB.ne_zero)]

theorem w307718 (l : w131897) (C : AddSubgroup (w651222 l).toAffine.Point) [Finite C] : (w962158 l C).Monic := by
  rw [w962158, finprod_mem_eq_finite_toFinset_prod _ (w713356 l C)]
  exact monic_prod_of_monic _ _ (fun T _ => monic_X_sub_C _)

theorem w002513 (l : w131897) (C : AddSubgroup (w651222 l).toAffine.Point) [Finite C] (t : w131897) :
    (w962158 l C).eval t = 0 ↔ ∃ T ∈ w571884 l C, t = w972207 T := by
  rw [w962158, finprod_mem_eq_finite_toFinset_prod _ (w713356 l C), eval_prod,
    Finset.prod_eq_zero_iff]
  simp [sub_eq_zero]

theorem w377766 (l : w131897) : w005941 (f l) 3 1 := by
  have h1 : w005941 (X - 1 : w131897[X]) 1 1 :=
    w362391 (w623899 w940508 (w221784 (p := (1 : w131897[X])) (by simp))) rfl (by ring)
  have h2 : w005941 (X - C l) 1 1 := w362391 (w623899 w940508 (w221784 (by simp))) rfl (by ring)
  exact w362391 (v603401 (v603401 w940508 h1) h2) rfl (by ring)

theorem w370432 {l : w131897} (w308160 : l ≠ 0) (w239942 : l ≠ 1) : Squarefree (f l) := by
  have e : f l = (X - C 0) * (X - C 1) * (X - C l) := by simp [f]
  rw [e]
  refine Separable.squarefree ((separable_X_sub_C.mul separable_X_sub_C ?_).mul separable_X_sub_C ?_)
  · exact isCoprime_X_sub_C_of_isUnit_sub (by norm_num : (0 : w131897) - 1 ≠ 0).isUnit
  · exact IsCoprime.mul_left
      (isCoprime_X_sub_C_of_isUnit_sub (sub_ne_zero.2 (Ne.symm w308160)).isUnit)
      (isCoprime_X_sub_C_of_isUnit_sub (sub_ne_zero.2 (Ne.symm w239942)).isUnit)

theorem w985309 (l : w131897) (C : AddSubgroup (w651222 l).toAffine.Point) [Finite C] :
    (v121985 l C : w131897) ≠ 0 :=
  Nat.cast_ne_zero.2 (Nat.card_pos (α := C)).ne'

end w569116

theorem w954404 [CharZero K] {f A B : K[X]} (c : K) (hf : Squarefree f) (hcop : IsCoprime A B)
    (hA : 0 < A.natDegree)
    (h : f * (derivative A * B - A * derivative B) ^ 2 = A ^ 2 * (A + C c * B) * B) : False := by
  have w671926 : A ≠ 0 := by rintro rfl; simp at hA
  have w020695 : ¬ IsUnit A := fun hu => by
    rw [natDegree_eq_zero_of_isUnit hu] at hA; exact lt_irrefl 0 hA
  obtain ⟨π, hπ, w793743⟩ := WfDvdMonoid.exists_irreducible_factor w020695 w671926
  obtain ⟨k, u, hu, w093010⟩ := WfDvdMonoid.max_power_factor w671926 hπ
  have w429795 : ¬ π ∣ B := fun hB => hπ.not_isUnit (hcop.isUnit_of_dvd' w793743 hB)
  have hp : Prime π := hπ.prime
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := by
    rcases k with _ | j
    · exfalso; rw [pow_zero, one_mul] at w093010; exact hu (w093010 ▸ w793743)
    · exact ⟨j, rfl⟩
  set w := C ((j : K) + 1) * derivative π * u * B + π * (derivative u * B - u * derivative B)
    with hw
  have hW : derivative A * B - A * derivative B = π ^ j * w := by
    rw [w093010, hw]
    simp only [derivative_mul, derivative_pow, Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
    ring
  have w760032 : ¬ π ∣ w := by
    intro hd
    have h1 : π ∣ C ((j : K) + 1) * derivative π * u * B := by
      have := dvd_sub hd (dvd_mul_right π (derivative u * B - u * derivative B))
      rwa [hw, add_sub_cancel_right] at this
    have w452736 : 0 < π.natDegree := natDegree_pos_iff_degree_pos.2 (degree_pos_of_irreducible hπ)
    rcases hp.dvd_or_dvd h1 with h1 | h1
    · rcases hp.dvd_or_dvd h1 with h1 | h1
      · rcases hp.dvd_or_dvd h1 with h1 | h1
        · have hu1 : IsUnit (C ((j : K) + 1)) := isUnit_C.2 (Ne.isUnit (Nat.cast_add_one_ne_zero j))
          exact hπ.not_isUnit (isUnit_of_dvd_unit h1 hu1)
        · have w579870 : derivative π ≠ 0 := fun h0 => by
            rw [derivative_eq_zero.1 h0] at w452736; exact lt_irrefl 0 w452736
          have := natDegree_le_of_dvd h1 w579870
          have := natDegree_derivative_le π
          omega
      · exact hu h1
    · exact w429795 h1
  rw [hW] at h
  have h' : π ^ (2 * j) * (f * w ^ 2) = π ^ (2 * j) * (π ^ 2 * (u ^ 2 * (A + C c * B) * B)) := by
    linear_combination h + (A + π ^ (j + 1) * u) * (A + C c * B) * B * w093010
  have h2 := mul_left_cancel₀ (pow_ne_zero _ hp.ne_zero) h'
  have w947363 : IsCoprime (π ^ 2) (w ^ 2) := ((hπ.coprime_iff_not_dvd).2 w760032).pow
  have hf2 : π ^ 2 ∣ f := w947363.dvd_of_dvd_mul_right ⟨_, h2⟩
  exact hπ.not_isUnit (hf π (by rw [← sq]; exact hf2))

theorem w075783 (w883255 : w628310) : w248617 := by
  intro w131897 _ _ _ l w308160 w239942 C _ hD
  have hQR : Q l C ^ 3 = R l C ^ 2 := by
    simp [v601280, w987438, w891027, w219778] at hD
    linear_combination hD
  have hn := w985309 l C
  obtain ⟨r, hQ, hR⟩ : ∃ r : w131897, Q l C = r ^ 2 ∧ R l C = r ^ 3 := by
    by_cases hq : Q l C = 0
    · refine ⟨0, by simp [hq], ?_⟩
      have : R l C ^ 2 = 0 := by rw [← hQR, hq]; ring
      simpa using this
    · refine ⟨R l C / Q l C, ?_, ?_⟩
      · field_simp
        linear_combination hQR
      · field_simp
        linear_combination R l C * hQR
  obtain ⟨e, he⟩ : ∃ e : w131897, e = (v121985 l C : w131897) * r - v150566 l / 3 := ⟨_, rfl⟩
  obtain ⟨e2, w441559⟩ : ∃ e2 : w131897, e2 = -(v150566 l / 3) - 2 * (v121985 l C : w131897) * r := ⟨_, rfl⟩
  have w308868 : 9 * (v121985 l C : w131897) ^ 2 * Q l C = v150566 l ^ 2 - 3 * (l - 5 * v379739 l C) := by
    unfold Q; field_simp
  have w528665 : 2 * (v121985 l C : w131897) ^ 3 * R l C =
      2 * v150566 l ^ 3 / 27 - v150566 l * (l - 5 * v379739 l C) / 3 + (-4 * v150566 l * v379739 l C - 7 * v405800 l C) := by
    unfold R; field_simp
  have c1 : l - 5 * v379739 l C = e ^ 2 + 2 * e * e2 := by
    rw [he, w441559]; linear_combination (1 / 3 : w131897) * w308868 - 3 * (v121985 l C : w131897) ^ 2 * hQ
  have c0 : -4 * v150566 l * v379739 l C - 7 * v405800 l C = -(e ^ 2 * e2) := by
    have := c1
    rw [he, w441559] at this ⊢
    linear_combination -w528665 + 2 * (v121985 l C : w131897) ^ 3 * hR + (v150566 l / 3) * this
  have c2 : v150566 l = -(2 * e + e2) := by rw [he, w441559]; ring
  have hg : g l C = (X - Polynomial.C e) ^ 2 * (X - Polynomial.C e2) := by
    rw [g, c0, c1, c2]
    simp only [map_neg, map_add, map_mul, map_pow, map_ofNat]
    ring
  obtain ⟨U, B, hB, w109544, hX⟩ := w742883 l C
  have h2 := w883255 w131897 l w308160 w239942 C
  rw [hg] at h2
  simp only [map_mul, map_pow, map_sub, aeval_X, aeval_C] at h2
  set A := X * B + U - Polynomial.C e * B with hA
  have hB0 := hB.ne_zero
  have w200117 : A.natDegree = B.natDegree + 1 := by
    have hXB : (X * B).natDegree = B.natDegree + 1 := by
      exact natDegree_X_mul hB0
    have w800715 : (U - Polynomial.C e * B).natDegree < (X * B).natDegree := by
      rw [hXB]
      have := natDegree_le_natDegree w109544.le
      have := natDegree_C_mul_le e B
      have := natDegree_sub_le U (Polynomial.C e * B)
      omega
    rw [show A = X * B + (U - Polynomial.C e * B) by rw [hA]; ring,
      natDegree_add_eq_left_of_natDegree_lt w800715, hXB]
  have w671926 : A ≠ 0 := by intro h0; rw [h0] at w200117; simp at w200117
  obtain ⟨A1, hA1⟩ := gcd_dvd_left A B
  obtain ⟨w971503, hB1⟩ := gcd_dvd_right A B
  have w512719 := isCoprime_div_gcd_div_gcd (p := A) hB0
  have w736210 : gcd A B ≠ 0 := gcd_ne_zero_of_right hB0
  generalize gcd A B = G at hA1 hB1 w512719 w736210
  have hcop : IsCoprime A1 w971503 := by
    rw [hA1, hB1, mul_div_cancel_left₀ _ w736210, mul_div_cancel_left₀ _ w736210] at w512719
    exact w512719
  have w075993 : A1 ≠ 0 := by rintro rfl; rw [mul_zero] at hA1; exact w671926 hA1
  have w127249 : w971503 ≠ 0 := by rintro rfl; rw [mul_zero] at hB1; exact hB0 hB1
  have w717103 : A1.natDegree = w971503.natDegree + 1 := by
    rw [hA1, natDegree_mul w736210 w075993] at w200117
    rw [hB1, natDegree_mul w736210 w127249] at w200117
    omega
  have w978978 : w248530 l C = algebraMap w131897[X] (RatFunc w131897) (A1 + Polynomial.C e * w971503) /
      algebraMap w131897[X] (RatFunc w131897) w971503 := by
    rw [hX, show X * B + U = G * (A1 + Polynomial.C e * w971503) by
        linear_combination hA1 - hA + Polynomial.C e * hB1,
      hB1, map_mul, map_mul, mul_div_mul_left _ _ (RatFunc.algebraMap_ne_zero w736210)]
  rw [w978978, w093820 _ _ w127249] at h2
  have w820070 := RatFunc.algebraMap_ne_zero w127249
  refine w954404 (e - e2) (w370432 w308160 w239942) hcop (by omega) ?_
  apply RatFunc.algebraMap_injective w131897
  simp only [derivative_add, derivative_mul, derivative_C, zero_mul, zero_add] at h2
  simp only [map_mul, map_pow, map_add, map_sub, RatFunc.algebraMap_C,
    ← RatFunc.algebraMap_eq_C] at h2 ⊢
  field_simp at h2
  linear_combination h2

theorem w992062 {p : K[X]} {a : ℕ} {α : K} (h : w005941 p a α) : w005941 (p ^ 2) (a + a) (α * α) := by
  rw [sq]; exact v603401 h h

theorem w772815 (f N B N' B' : K[X]) (a c1 c0 : K)
    (w926895 : f * (derivative N * B - N * derivative B) ^ 2 =
      (N ^ 3 + C a * N ^ 2 * B + C c1 * N * B ^ 2 + C c0 * B ^ 3) * B)
    (E2 : f * (derivative N' * B' - N' * derivative B') ^ 2 =
      (N' ^ 3 + C a * N' ^ 2 * B' + C c1 * N' * B' ^ 2 + C c0 * B' ^ 3) * B') :
    f * (derivative (N * B' - N' * B) * (B * B') - (N * B' - N' * B) * derivative (B * B')) *
        ((derivative N * B - N * derivative B) * B' ^ 2 +
          (derivative N' * B' - N' * derivative B') * B ^ 2) =
      (N * B' - N' * B) * (N ^ 2 * B' ^ 2 + N * N' * (B * B') + N' ^ 2 * B ^ 2 +
        C a * (N * B' + N' * B) * (B * B') + C c1 * (B * B') ^ 2) * (B * B') := by
  simp only [derivative_mul, derivative_sub]
  linear_combination B' ^ 4 * w926895 - B ^ 4 * E2

section w740591

variable {w131897 : Type} [Field w131897] [CharZero w131897] [DecidableEq w131897]

theorem w384741 (w883255 : w628310) (l : w131897) (w308160 : l ≠ 0) (w239942 : l ≠ 1)
    (C : AddSubgroup (w651222 l).toAffine.Point) [Finite C] {U B : w131897[X]} (hB : B.Monic)
    (hX : w248530 l C = algebraMap w131897[X] (RatFunc w131897) (X * B + U) / algebraMap w131897[X] (RatFunc w131897) B) :
    f l * (derivative (X * B + U) * B - (X * B + U) * derivative B) ^ 2 =
      ((X * B + U) ^ 3 + Polynomial.C (v150566 l) * (X * B + U) ^ 2 * B +
        Polynomial.C (l - 5 * v379739 l C) * (X * B + U) * B ^ 2 +
        Polynomial.C (-4 * v150566 l * v379739 l C - 7 * v405800 l C) * B ^ 3) * B := by
  have h := w883255 w131897 l w308160 w239942 C
  rw [hX, w093820 _ _ hB.ne_zero, g] at h
  have hB' := RatFunc.algebraMap_ne_zero hB.ne_zero
  apply RatFunc.algebraMap_injective w131897
  simp only [map_add, map_mul, map_pow, map_sub, aeval_X, aeval_C] at h
  simp only [map_mul, map_pow, map_add, map_sub, RatFunc.algebraMap_C,
    ← RatFunc.algebraMap_eq_C] at h ⊢
  field_simp at h
  linear_combination h

theorem w893403 {l : w131897} (C C' : AddSubgroup (w651222 l).toAffine.Point) [Finite C] [Finite C']
    (h : w962158 l C = w962158 l C') : C ≤ C' := by
  intro T hT
  by_cases h0 : T = 0
  · rw [h0]; exact C'.zero_mem
  obtain ⟨T', ⟨w236145, w388132⟩, hx⟩ := (w002513 l C' (w972207 T)).1
    (by rw [← h]; exact (w002513 l C (w972207 T)).2 ⟨T, ⟨hT, h0⟩, rfl⟩)
  cases T with
  | zero => exact absurd rfl h0
  | some x y hxy =>
    cases T' with
    | zero => exact absurd (Set.mem_singleton_iff.2 rfl) w388132
    | some x' y' hxy' =>
      simp only [w972207] at hx
      subst hx
      rcases WeierstrassCurve.Affine.Y_eq_of_X_eq hxy.1 hxy'.1 rfl with hy | hy
      · subst hy; exact w236145
      · subst hy
        have := C'.neg_mem w236145
        rwa [WeierstrassCurve.Affine.Point.neg_some] at this

theorem w618611 (w248488 : w531274) (w883255 : w628310) (w190322 : w663787) : w740591 := by
  intro w131897 _ _ _ l w308160 w239942 C C' _ _ hn w573381
  have hP : P l C = P l C' := by simpa [w219778] using congrFun w573381 2
  have hQ : Q l C = Q l C' := by simpa [w219778] using congrFun w573381 3
  have hR : R l C = R l C' := by simpa [w219778] using congrFun w573381 4
  have w143865 := w985309 l C
  have w160907 := w985309 l C'
  have w038255 : v379739 l C = v379739 l C' := by
    unfold Q at hQ; rw [hn] at hQ
    have := (div_left_inj' (mul_ne_zero (by norm_num) (pow_ne_zero _ w160907))).1 hQ
    linear_combination this / 15
  have w342257 : v405800 l C = v405800 l C' := by
    unfold R at hR; rw [hn, w038255] at hR
    have := (div_left_inj' (mul_ne_zero (by norm_num) (pow_ne_zero _ w160907))).1 hR
    linear_combination -this / 7
  have hp : p l C = p l C' := by unfold P at hP; linear_combination hP
  obtain ⟨U, B, hB, w109544, hX⟩ := w742883 l C
  obtain ⟨U', B', hB', w191172, hX'⟩ := w742883 l C'
  have w926895 := w384741 w883255 l w308160 w239942 C hB hX
  have E2 := w384741 w883255 l w308160 w239942 C' hB' hX'
  rw [← w038255, ← w342257] at E2
  have w759487 := w772815 _ _ _ _ _ _ _ _ w926895 E2
  have w477127 : w248530 l C = w248530 l C' := by
    by_contra w713276
    set W := (X * B + U) * B' - (X * B' + U') * B with w591657
    have w547309 : W ≠ 0 := by
      intro h0; apply w713276
      rw [hX, hX', div_eq_div_iff (RatFunc.algebraMap_ne_zero hB.ne_zero)
        (RatFunc.algebraMap_ne_zero hB'.ne_zero), ← map_mul, ← map_mul]
      congr 1; linear_combination h0
    have w808111 : (B * B').natDegree = B.natDegree + B'.natDegree := hB.natDegree_mul hB'
    have hj : W.natDegree < B.natDegree + B'.natDegree := by
      rw [← w808111]
      refine natDegree_lt_natDegree w547309 ?_
      have hW : W = U * B' - U' * B := by rw [w591657]; ring
      rw [hW]
      have hB0 : B.degree ≠ ⊥ := degree_ne_bot.2 hB.ne_zero
      have w632791 : B'.degree ≠ ⊥ := degree_ne_bot.2 hB'.ne_zero
      refine (degree_sub_le _ _).trans_lt (max_lt ?_ ?_)
      · rw [degree_mul, degree_mul]; exact WithBot.add_lt_add_right w632791 w109544
      · rw [degree_mul, degree_mul, add_comm B.degree]; exact WithBot.add_lt_add_right hB0 w191172
    have hN : w005941 (X * B + U) (B.natDegree + 1) 1 := by
      have := natDegree_le_natDegree w109544.le
      exact w362391 (v669099 (v603401 w940508 (w497185 hB)) (w221784 (by omega))) (by omega)
        (by ring)
    have hN' : w005941 (X * B' + U') (B'.natDegree + 1) 1 := by
      have := natDegree_le_natDegree w191172.le
      exact w362391 (v669099 (v603401 w940508 (w497185 hB')) (w221784 (by omega))) (by omega)
        (by ring)
    have w057948 := w928119 hN (w497185 hB) (D := B.natDegree + B.natDegree) (by omega)
    have w482377 := w928119 hN' (w497185 hB') (D := B'.natDegree + B'.natDegree) (by omega)
    have hS := v669099 (v603401 w057948 (w992062 (w497185 hB')))
      (w362391 (v603401 w482377 (w992062 (w497185 hB))) (add_comm _ _) rfl)
    have w717890 := v603401 (w497185 hB) (w497185 hB')
    have w448513 : w005941 W W.natDegree W.leadingCoeff := ⟨le_rfl, rfl⟩
    have w040182 := w928119 w448513 w717890 (D := W.natDegree + (B.natDegree + B'.natDegree) - 1) (by omega)
    have hL := v603401 (v603401 (w377766 l) w040182) hS
    have hS1 := v603401 (w992062 hN) (w992062 (w497185 hB'))
    have hS2 := v603401 (v603401 hN hN') w717890
    have w578794 := v603401 (w992062 hN') (w992062 (w497185 hB))
    have w224482 := w670285 (v603401 (v603401 (w577716 (v150566 l))
      (v669099 (v603401 hN (w497185 hB')) (w362391 (v603401 hN' (w497185 hB)) (by omega) rfl)))
      w717890)
    have w383785 := w670285 (w670285 (v603401 (w577716 (l - 5 * v379739 l C)) (w992062 w717890)))
    have hSig := v669099 (v669099 (v669099 (v669099 hS1 (w362391 hS2 (by omega) rfl))
      (w362391 w578794 (by omega) rfl)) (w362391 w224482 (by omega) rfl)) (w362391 w383785 (by omega) rfl)
    have w307251 := v603401 (v603401 w448513 hSig) w717890
    rw [← w759487] at w307251
    have hc := w307251.2.symm.trans (w362391 hL (by omega) rfl).2
    have hlc : W.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.2 w547309
    have hcast : ((2 * W.natDegree : ℕ) : w131897) = ((2 * (B.natDegree + B'.natDegree) + 3 : ℕ) : w131897) := by
      push_cast at hc ⊢
      apply mul_left_cancel₀ hlc
      linear_combination -hc
    have := Nat.cast_injective hcast
    omega
  have hM : M l (w156585 l C - w156585 l C') = 0 := by
    have h1 := w248488 w131897 l C
    have h2 := w248488 w131897 l C'
    have w393951 : w136728 l C = w136728 l C' := by unfold w136728; rw [w477127, hn]
    rw [w393951, h2, hp] at h1
    unfold M at h1 ⊢
    rw [w304195]
    linear_combination h1
  have hL := (w190322 w131897 l w308160 w239942 (w156585 l C - w156585 l C') 0 0 (by simp [hM])).1
  rw [sub_eq_zero] at hL
  have hnR : ((v121985 l C' : ℕ) : RatFunc w131897) ≠ 0 := by
    rw [← map_natCast (algebraMap w131897 (RatFunc w131897))]
    exact (_root_.map_ne_zero _).2 w160907
  have hD0 := RatFunc.algebraMap_ne_zero (w307718 l C).ne_zero
  have w289050 := RatFunc.algebraMap_ne_zero (w307718 l C').ne_zero
  unfold w156585 at hL
  rw [hn, div_eq_div_iff (mul_ne_zero hnR hD0) (mul_ne_zero hnR w289050)] at hL
  have w721472 : derivative (w962158 l C) * w962158 l C' = w962158 l C * derivative (w962158 l C') := by
    apply RatFunc.algebraMap_injective w131897
    rw [map_mul, map_mul]
    apply mul_left_cancel₀ hnR
    linear_combination hL
  have w065424 := w404109 (w307718 l C) (w307718 l C') w721472
  exact le_antisymm (w893403 C C' w065424) (w893403 C' C w065424.symm)

end w740591

theorem w038920 (w883255 : w628310) : w163084 := by
  intro w131897 _ _ _ l w308160 w239942 C _
  refine ⟨?_, w075783 w883255 w131897 l w308160 w239942 C⟩
  have h1 : l - 1 ≠ 0 := sub_ne_zero.2 w239942
  simp [w575353, w545725, w192082, w219778, a]
  field_simp
  ring

end

end w733392.V.w067687
