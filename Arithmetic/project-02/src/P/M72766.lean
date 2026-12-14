import P.M60493
import P.M64094
import P.M17095

noncomputable section

open MvPolynomial
open scoped LaurentSeries

namespace w439130.w705092.w151119.w438592.v100749.w992890

open w439130.w705092.w151119 w439130.w705092.w151119.w438592.v100749.w148073

variable {R : Type} [CommRing R]

private lemma w752861 (c : R) : algebraMap R R⸨X⸩ c = HahnSeries.single 0 c := by
  rw [HahnSeries.algebraMap_apply']
  simp [HahnSeries.ofPowerSeries_C, HahnSeries.C_apply]

private lemma w059388 {x : R⸨X⸩} {a : ℤ} (h : (a : WithTop ℤ) ≤ x.orderTop) (n : ℕ) :
    ((n * a : ℤ) : WithTop ℤ) ≤ (x ^ n).orderTop := by
  induction n with
  | zero =>
    rw [pow_zero, ← HahnSeries.single_zero_one]
    simpa using HahnSeries.orderTop_single_le (a := (0 : ℤ)) (r := (1 : R))
  | succ n ih =>
    rw [pow_succ]
    refine le_trans ?_ HahnSeries.orderTop_add_le_mul
    have := add_le_add ih h
    rw [← WithTop.coe_add] at this
    simpa [add_mul] using this

private lemma w709771 {X : Fin 3 → R⸨X⸩} (hX : ∀ i, ((0 : ℤ) : WithTop ℤ) ≤ (X i).orderTop)
    (F : MvPolynomial (Fin 3) R) : ((0 : ℤ) : WithTop ℤ) ≤ (aeval X F).orderTop := by
  induction F using MvPolynomial.induction_on with
  | C c =>
    rw [aeval_C, w752861]
    exact HahnSeries.orderTop_single_le
  | add p q hp hq => rw [map_add]; exact le_trans (le_min hp hq) HahnSeries.min_orderTop_le_orderTop_add
  | mul_X p i hp =>
    rw [map_mul, aeval_X]
    refine le_trans ?_ HahnSeries.orderTop_add_le_mul
    simpa using add_le_add hp (hX i)


def w754557 : w042895 R →ₐ[R] w042895 R := aeval ![MvPolynomial.X 0, 1, MvPolynomial.X 2]

lemma w377135 (m : Fin 3 →₀ ℕ) (c : R) :
    w754557 (monomial m c) = monomial (Finsupp.single 0 (m 0) + Finsupp.single 2 (m 2)) c := by
  rw [w754557, aeval_monomial, Finsupp.prod_pow, Fin.prod_univ_three]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons, one_pow, mul_one, algebraMap_eq]
  rw [monomial_eq, Finsupp.prod_add_index' (by simp) (by intros; rw [pow_add])]
  simp [Finsupp.prod_single_index, mul_comm, mul_left_comm, mul_assoc]

lemma w299100 (F : w042895 R) (i k : ℕ) :
    w570966 F i k = (w754557 F).coeff (Finsupp.single 0 i + Finsupp.single 2 k) := by
  conv_rhs => rw [F.as_sum]
  simp only [map_sum, w377135, coeff_sum, coeff_monomial, w570966]
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun m _ => ?_
  congr 1
  apply propext
  constructor
  · rintro ⟨h0, h2⟩
    rw [h0, h2]
  · intro h
    have h0 := DFunLike.congr_fun h 0
    have h2 := DFunLike.congr_fun h 2
    simp at h0 h2
    exact ⟨h0, h2⟩

lemma w472457 (F F' : w042895 R) (i k : ℕ) : w570966 (F + F') i k = w570966 F i k + w570966 F' i k := by
  simp [w299100]

lemma w963459 (F F' : w042895 R) (i k : ℕ) : w570966 (F - F') i k = w570966 F i k - w570966 F' i k := by
  simp [w299100]

lemma w680697 (a : R) (F : w042895 R) (i k : ℕ) : w570966 (C a * F) i k = a * w570966 F i k := by
  simp [w299100]

lemma w338187 {ι : Type} (s : Finset ι) (F : ι → w042895 R) (i k : ℕ) :
    w570966 (∑ x ∈ s, F x) i k = ∑ x ∈ s, w570966 (F x) i k := by
  simp [w299100, coeff_sum]

lemma w717074 (p : ℕ) (F : w042895 R) (i k : ℕ) :
    w570966 (MvPolynomial.X 0 ^ p * F) i k = if p ≤ i then w570966 F (i - p) k else 0 := by
  rw [w299100, map_mul, map_pow, w754557, aeval_X]
  simp only [Matrix.cons_val_zero]
  rw [X_pow_eq_monomial, coeff_monomial_mul']
  by_cases h : p ≤ i
  · rw [if_pos, if_pos h, one_mul, w299100]
    · congr 1
      ext a
      fin_cases a <;> simp [Finsupp.single_apply]
    · intro a
      fin_cases a <;> simp [Finsupp.single_apply, h]
  · rw [if_neg, if_neg h]
    intro hle
    have := hle 0
    simp at this
    exact h this

lemma w426673 {H : w042895 R} {n : ℕ} (hH : H.IsHomogeneous n) {i k : ℕ}
    (h : n < i + k) : w570966 H i k = 0 := by
  apply Finset.sum_eq_zero
  intro m hm
  obtain ⟨hm, h0, h2⟩ := Finset.mem_filter.mp hm
  exfalso
  have := hH (mem_support_iff.mp hm)
  simp only [Finsupp.weight_apply, Pi.one_apply, smul_eq_mul, mul_one] at this
  rw [Finsupp.sum_fintype _ _ (by simp), Fin.sum_univ_three] at this
  omega

lemma w597388 {F : w042895 R} {δ : ℕ} (h : degreeOf 2 F < δ) (p : ℕ) :
    degreeOf 2 (MvPolynomial.X 0 ^ p * F) < δ := by
  refine lt_of_le_of_lt (degreeOf_mul_le _ _ _) ?_
  rw [degreeOf_X_pow_of_ne p (by decide : (2 : Fin 3) ≠ 0), zero_add]
  exact h

lemma w322183 {δ : ℕ} {G : w042895 R} {X : Fin 3 → R⸨X⸩} (hP : w747219 δ G X) :
    aeval X G = 0 := by
  obtain ⟨ρ, hρ⟩ := hP.2.2.2.2.2
  exact hρ.1

lemma w665194 [Nontrivial R] {δ : ℕ} {G : w042895 R} {X : Fin 3 → R⸨X⸩} (hP : w747219 δ G X) :
    0 < δ := by
  by_contra h
  have hδ : δ = 0 := by omega
  have hG := hP.1
  rw [hδ, ← totalDegree_zero_iff_isHomogeneous, totalDegree_eq_zero_iff_eq_C] at hG
  have h1 := hP.2.2.1
  rw [hδ, Finsupp.single_zero] at h1
  have h0 := w322183 hP
  rw [hG, h1, map_one, map_one] at h0
  exact one_ne_zero h0

lemma w453894 {δ : ℕ} {G : w042895 R} {X : Fin 3 → R⸨X⸩} (hP : w747219 δ G X) (hδ : 0 < δ)
    (A : w042895 R) : ∃ w160042 : w042895 R, degreeOf 2 w160042 < δ ∧ aeval X w160042 = aeval X A := by
  obtain ⟨Q, w160042, -, w795580, hA⟩ := w438592.v100749.w566998.w616728 hδ hP.1 hP.2.2.1
    (v786488 (F := A) le_rfl)
  refine ⟨w160042, w795580, ?_⟩
  rw [← w631035 hP.2.2.2.2.1 A.totalDegree A, hA, map_add, map_mul,
    w322183 hP, zero_mul, zero_add]

lemma w927336 {δ n : ℕ} {G : w042895 R} {X : Fin 3 → R⸨X⸩} (hP : w747219 δ G X)
    (hδ : 0 < δ) {H : w042895 R} (hH : H.IsHomogeneous n) :
    ∃ H0 : w042895 R, H0.IsHomogeneous n ∧ degreeOf 2 H0 < δ ∧ aeval X H0 = aeval X H := by
  obtain ⟨Q, H0, w152520, w795580, hA⟩ := w438592.v100749.w566998.w616728 hδ hP.1 hP.2.2.1 hH
  refine ⟨H0, w152520, w795580, ?_⟩
  rw [hA, map_add, map_mul, w322183 hP, zero_mul, zero_add]

lemma w451856 {D : Type} [CommRing D] [IsDomain D] (hK : v983226) {δ : ℕ}
    {G : w042895 D} {X : Fin 3 → D⸨X⸩} (hP : w747219 δ G X) {F : w042895 D} (hF : degreeOf 2 F < δ)
    {M n : ℕ} {a b : D⸨X⸩} (ha : a ∈ (aeval X : w042895 D →ₐ[D] D⸨X⸩).range) {H : w042895 D}
    (hH : H.IsHomogeneous n) (hb : b * X 0 ^ n = aeval X H) (h : (a + b) * X 0 ^ M = aeval X F)
    {j k : ℕ} (hj : 0 < j) (hjk : j < k) (w493926 : j ≤ M) : w570966 F (M - j) k = 0 := by
  have hδ := w665194 hP
  obtain ⟨A, hA⟩ := ha
  have hA' : aeval X A = a := hA
  subst hA'
  obtain ⟨w160042, w868210, w671926⟩ := w453894 hP hδ A
  obtain ⟨H0, w152520, w801085, w908463⟩ := w927336 hP hδ hH
  set Φ := MvPolynomial.X 0 ^ n * F - MvPolynomial.X 0 ^ (M + n) * w160042 - MvPolynomial.X 0 ^ M * H0 with w149044
  have hΦ : aeval X Φ = 0 := by
    simp only [w149044, map_sub, map_mul, map_pow, aeval_X, w671926, w908463, ← h, ← hb]
    ring
  have w795580 : degreeOf 2 Φ < δ := by
    refine lt_of_le_of_lt (degreeOf_sub_le _ _ _) (max_lt (lt_of_le_of_lt (degreeOf_sub_le _ _ _)
      (max_lt (w597388 hF _) (w597388 w868210 _))) (w597388 w801085 _))
  have := w913406 hK hP w795580 hΦ (M - j + n) k
  rw [w149044, w963459, w963459, w717074, w717074, w717074,
    if_pos (by omega), if_neg (by omega), Nat.add_sub_cancel] at this
  split_ifs at this with hM
  · rw [w426673 w152520 (by omega : n < M - j + n - M + k)] at this
    simpa using this
  · simpa using this


private lemma w207072 {δ : ℕ} {G : w042895 R} {X : Fin 3 → R⸨X⸩} (hP : w747219 δ G X) (i : Fin 3) :
    ((0 : ℤ) : WithTop ℤ) ≤ (X i).orderTop := by
  obtain ⟨ρ, hρ⟩ := hP.2.2.2.2.2
  rw [HahnSeries.le_orderTop_iff_forall]
  intro j hj
  exact (hρ.2.1 i).2 j (by exact_mod_cast hj)

private lemma w027697 {δ : ℕ} {G : w042895 R} {X : Fin 3 → R⸨X⸩} (hP : w747219 δ G X) :
    ((1 : ℤ) : WithTop ℤ) ≤ (X 2).orderTop := by
  obtain ⟨ρ, hρ⟩ := hP.2.2.2.2.2
  rw [HahnSeries.le_orderTop_iff_forall]
  intro j hj
  have hj' : j < 1 := by exact_mod_cast hj
  rcases lt_or_eq_of_le (show j ≤ 0 by omega) with h | h
  · exact (hρ.2.1 2).2 j h
  · rw [h]; simpa using (hρ.2.1 2).1

private lemma w360884 {δ : ℕ} {G : w042895 R} {X : Fin 3 → R⸨X⸩} (hP : w747219 δ G X) {e u : R⸨X⸩}
    (hu : u ∈ (aeval X : w042895 R →ₐ[R] R⸨X⸩).range) {n : ℕ} (he : 1 - e = X 2 ^ (n + 1) * u) {i : ℤ}
    (hi : i < n + 1) : e.coeff i = if i = 0 then 1 else 0 := by
  have w472461 : (((n + 1 : ℕ) : ℤ) : WithTop ℤ) ≤ (X 2 ^ (n + 1) * u).orderTop := by
    obtain ⟨U, rfl⟩ := hu
    refine le_trans ?_ HahnSeries.orderTop_add_le_mul
    have h1 := w059388 (w027697 hP) (n + 1)
    have h2 := w709771 (w207072 hP) U
    have := add_le_add h1 h2
    rw [← WithTop.coe_add] at this
    simpa using this
  have hz := HahnSeries.coeff_eq_zero_of_lt_orderTop (lt_of_lt_of_le (by exact_mod_cast hi) w472461)
  rw [← he] at hz
  have : e = 1 - (1 - e) := by ring
  rw [this, HahnSeries.coeff_sub, hz, sub_zero, ← HahnSeries.single_zero_one, HahnSeries.coeff_single]
  by_cases h0 : i = 0 <;> simp [h0]

section Domain

variable {D : Type} [CommRing D] [IsDomain D]

private def w497930 (X : Fin 3 → D⸨X⸩) (E : ℕ → w042895 D) (n : ℕ) : D⸨X⸩ :=
  HahnSeries.single (-((n + 1 : ℕ) : ℤ)) (1 : D) * aeval X (E n)

private lemma w130691 {X : Fin 3 → D⸨X⸩} (hs : X 0 = HahnSeries.single 1 1) (E : ℕ → w042895 D)
    (n : ℕ) : w497930 X E n * X 0 ^ (n + 1) = aeval X (E n) := by
  rw [w497930, hs, HahnSeries.single_pow, mul_comm, ← mul_assoc, HahnSeries.single_mul_single]
  simp

private lemma w365055 {δ : ℕ} {G : w042895 D} {X : Fin 3 → D⸨X⸩} (hP : w747219 δ G X)
    {E : ℕ → w042895 D} (hE : w619216 δ X E) (n m : ℕ) :
    (w497930 X E n).coeff (-((m + 1 : ℕ) : ℤ)) = if m = n then 1 else 0 := by
  rw [w497930, HahnSeries.coeff_single_mul, one_mul]
  obtain ⟨u, hu, he⟩ := (hE n).2.1
  rw [w360884 hP hu he (by push_cast; omega)]
  by_cases h : m = n
  · subst h; simp
  · rw [if_neg (by push_cast; omega), if_neg h]

private lemma w476835 {X : Fin 3 → D⸨X⸩} (hs : X 0 = HahnSeries.single 1 1)
    {δ : ℕ} {E : ℕ → w042895 D} (hE : w619216 δ X E) (n : ℕ) :
    w497930 X E n * X 2 ^ (n + 1) ∈ (aeval X : w042895 D →ₐ[D] D⸨X⸩).range := by
  obtain ⟨w, hw, hw'⟩ := (hE n).2.2.1
  have : w497930 X E n * X 2 ^ (n + 1) = w := by
    rw [w497930, mul_assoc, mul_comm (aeval X (E n)), hw', ← mul_assoc, hs, HahnSeries.single_pow,
      HahnSeries.single_mul_single]
    simp
  rw [this]
  exact hw

theorem w430918 (hB : w226772) (hK : v983226) {δ : ℕ} {G : w042895 D} {X : Fin 3 → D⸨X⸩}
    (hP : w747219 δ G X) {E : ℕ → w042895 D} (hE : w619216 δ X E) (c : ℕ →₀ D) {y : D⸨X⸩}
    (hy : y ∈ v110816 X) (hc : ∀ n : ℕ, y.coeff (-(n + 1 : ℕ) : ℤ) = c n) :
    (c.sum fun n a => a • w755467 δ E n) = 0 := by
  have hδ := w665194 hP
  have hs : X 0 = HahnSeries.single 1 1 := hP.2.2.2.1
  have h1 : X 1 = 1 := hP.2.2.2.2.1
  obtain ⟨ρ, hρ⟩ := hP.2.2.2.2.2
  have hz : ∀ n ≤ 0, (X 2).coeff n = 0 := by
    intro n hn
    rcases lt_or_eq_of_le hn with h | h
    · exact (hρ.2.1 2).2 n h
    · rw [h]; simpa using (hρ.2.1 2).1
  have hreg : v024771 X y := (((hB δ D G hP.1).2 _ X ρ hρ).1 y).mp hy
  obtain ⟨⟨N, H, hH, w328037⟩, ⟨N', H', w837062, w187561⟩⟩ :=
    (w438592.v100749.w171993.v063466 (by rw [hs]; simp) (by rw [h1]; simp)
      (hz 0 le_rfl) y).mp hreg
  set L := c.support.sup id + δ + N + N' + 1 with hL
  have w452441 : ∀ n ∈ c.support, n + 1 ≤ L := fun n hn => by
    have := Finset.le_sup (f := id) hn
    simp only [id] at this
    omega
  set W := ∑ n ∈ c.support, algebraMap D D⸨X⸩ (c n) * w497930 X E n with hW
  set F := ∑ n ∈ c.support, C (c n) * (MvPolynomial.X 0 ^ (L - (n + 1)) * E n) with hF
  have w143720 : W * X 0 ^ L = aeval X F := by
    rw [hW, hF, Finset.sum_mul, map_sum]
    refine Finset.sum_congr rfl fun n hn => ?_
    rw [map_mul, aeval_C, map_mul, map_pow, aeval_X, ← w130691 hs E n]
    conv_lhs => rw [show L = (n + 1) + (L - (n + 1)) by have := w452441 n hn; omega, pow_add]
    ring
  have w292249 : ∀ m : ℕ, W.coeff (-(m + 1 : ℕ) : ℤ) = c m := by
    intro m
    rw [hW]
    simp only [HahnSeries.coeff_sum, w752861, HahnSeries.coeff_single_mul, sub_zero,
      w365055 hP hE, mul_ite, mul_one, mul_zero]
    rw [Finset.sum_ite_eq]
    split_ifs with hm
    · rfl
    · exact (Finsupp.notMem_support_iff.mp hm).symm
  set v := y - W with w573381
  have w961853 : ∀ i < 0, v.coeff i = 0 := by
    intro i hi
    obtain ⟨m, rfl⟩ : ∃ m : ℕ, i = -((m + 1 : ℕ) : ℤ) := ⟨(-i - 1).toNat, by omega⟩
    rw [w573381, HahnSeries.coeff_sub, hc, w292249, sub_self]
  have w080721 : ∀ i, X i ∈ (aeval X : w042895 D →ₐ[D] D⸨X⸩).range := fun i => ⟨MvPolynomial.X i, aeval_X _ _⟩
  have hvs : v * X 0 ^ L ∈ (aeval X : w042895 D →ₐ[D] D⸨X⸩).range := by
    rw [w573381, sub_mul, w143720]
    refine Subalgebra.sub_mem _ ?_ ⟨F, rfl⟩
    rw [show L = N + (L - N) by omega, pow_add, ← mul_assoc, w328037]
    exact Subalgebra.mul_mem _ ⟨H, rfl⟩ (Subalgebra.pow_mem _ (w080721 0) _)
  have w483633 : v * X 2 ^ L ∈ (aeval X : w042895 D →ₐ[D] D⸨X⸩).range := by
    rw [w573381, sub_mul]
    refine Subalgebra.sub_mem _ ?_ ?_
    · rw [show L = N' + (L - N') by omega, pow_add, ← mul_assoc, w187561]
      exact Subalgebra.mul_mem _ ⟨H', rfl⟩ (Subalgebra.pow_mem _ (w080721 2) _)
    · rw [hW, Finset.sum_mul]
      refine Subalgebra.sum_mem _ fun n hn => ?_
      rw [mul_assoc, show L = (n + 1) + (L - (n + 1)) by have := w452441 n hn; omega, pow_add,
        ← mul_assoc (w497930 X E n)]
      exact Subalgebra.mul_mem _ (Subalgebra.algebraMap_mem _ _) (Subalgebra.mul_mem _
        (w476835 hs hE n) (Subalgebra.pow_mem _ (w080721 2) _))
  obtain ⟨w244574, ⟨u, hu, w152904⟩, ⟨w, hw, w865760⟩, ⟨t, ht, het⟩⟩ := hE (L - 1)
  rw [show L - 1 + 1 = L by omega] at w152904 w865760
  have w651042 := w438592.v100749.w022673.w287316 hs h1 hz le_rfl ⟨E (L - 1), rfl⟩
    ⟨u, hu, w152904⟩ ⟨w, hw, w865760⟩ ⟨t, ht, het⟩ w961853 hvs w483633
  have w591794 : degreeOf 2 F < δ := by
    rw [hF]
    refine Finset.sum_induction _ (fun P : w042895 D => degreeOf 2 P < δ) (fun a b ha hb =>
      lt_of_le_of_lt (degreeOf_add_le _ _ _) (max_lt ha hb)) (by simpa using hδ) ?_
    intro n _
    exact lt_of_le_of_lt (degreeOf_C_mul_le _ _ _) (w597388 (hE n).1 _)
  have hsum : (-v + y) * X 0 ^ L = aeval X F := by rw [← w143720, w573381]; ring
  have w307406 := fun {j k : ℕ} (hj : 0 < j) (hjk : j < k) (w005394 : j ≤ L) =>
    w451856 hK hP w591794 (Subalgebra.neg_mem _ w651042) hH w328037 hsum hj hjk w005394
  funext ι
  obtain ⟨⟨k, j⟩, hkj⟩ := w140197 δ ι
  have hmem := (w140197 δ ι).2
  simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_Ioo] at hmem
  rw [Finsupp.sum, Finset.sum_apply, Pi.zero_apply]
  have key : w570966 F (L - (w140197 δ ι).1.2) (w140197 δ ι).1.1 =
      ∑ n ∈ c.support, (c n • w755467 δ E n) ι := by
    rw [hF, w338187]
    refine Finset.sum_congr rfl fun n hn => ?_
    have := w452441 n hn
    rw [w680697, w717074, Pi.smul_apply, smul_eq_mul, w755467]
    congr 1
    by_cases hjn : (w140197 δ ι).1.2 ≤ n + 1
    · rw [ite_cond_eq_true _ _ (eq_true (by omega)), ite_cond_eq_true _ _ (eq_true hjn)]
      congr 1
      omega
    · rw [ite_cond_eq_false _ _ (eq_false (by omega)), ite_cond_eq_false _ _ (eq_false hjn)]
  rw [← key]
  exact w307406 hmem.2.1 hmem.2.2 (by omega)

end Domain

end w439130.w705092.w151119.w438592.v100749.w992890
