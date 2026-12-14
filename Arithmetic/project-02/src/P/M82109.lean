import P.M15797

noncomputable section

open MvPolynomial
open scoped LaurentSeries

namespace w439130.w705092.w541206.v228379
open HahnSeries (single)

variable {R : Type} [CommRing R]

private lemma w918108 {ν : RingSeminorm R} {s : ℕ} {y : R⸨X⸩} (h : w488775 ν s y) (n : ℤ) :
    ν (y.coeff n) ≤ 2 ^ (s * ((n + s).toNat + 1)) := by
  by_cases hn : n < -(s : ℤ)
  · rw [h.1 n hn, map_zero]
    positivity
  · have hw : n = (((n + s).toNat : ℕ) : ℤ) - s := by omega
    have := h.2 (n + s).toNat
    rwa [← hw] at this

private lemma w738617 {ν : RingSeminorm R} {s : ℕ} {y : R⸨X⸩}
    (h0 : ∀ n < -(s : ℤ), y.coeff n = 0)
    (h1 : ∀ n : ℤ, -(s : ℤ) ≤ n → ν (y.coeff n) ≤ 2 ^ (s * ((n + s).toNat + 1))) : w488775 ν s y := by
  refine ⟨h0, fun w => ?_⟩
  have := h1 ((w : ℤ) - s) (by omega)
  rwa [show ((w : ℤ) - s + s).toNat = w by omega] at this

private lemma w805988 (ν : RingSeminorm R) {ι : Type*} (A : Finset ι) (f : ι → R) :
    ν (∑ i ∈ A, f i) ≤ ∑ i ∈ A, ν (f i) := by
  classical
  induction A using Finset.induction_on with
  | empty => simp
  | insert a A ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (map_add_le_add ν _ _).trans (add_le_add le_rfl ih)

private lemma w886362 (s t k : ℕ) (h : t ≤ k) : s + s * (t + 1) ≤ 2 * s * (k + 1) := by
  calc s + s * (t + 1) = s * (t + 2) := by ring
    _ ≤ s * (2 * (k + 1)) := Nat.mul_le_mul_left _ (by omega)
    _ = 2 * s * (k + 1) := by ring

private lemma w492295 (s : ℕ) : s * (2 * s + 1) ≤ ex s := by
  unfold ex
  rcases Nat.eq_zero_or_pos s with rfl | hs
  · simp
  · calc s * (2 * s + 1) ≤ (s + 2) ^ 3 := by
          have e : (s + 2) ^ 3 = s ^ 3 + 6 * s ^ 2 + 12 * s + 8 := by ring
          rw [e]
          nlinarith [Nat.zero_le (s ^ 3)]
      _ ≤ (s + 2) ^ (s + 2) := Nat.pow_le_pow_right (by omega) (by omega)

private lemma w983948 (s : ℕ) : 3 ^ s * (s + 1) ≤ ex s := by
  unfold ex
  rcases Nat.eq_zero_or_pos s with rfl | hs
  · simp
  · calc 3 ^ s * (s + 1) ≤ (s + 2) ^ s * (s + 2) ^ 2 :=
          Nat.mul_le_mul (Nat.pow_le_pow_left (by omega) _) (by nlinarith)
      _ = (s + 2) ^ (s + 2) := by ring

private lemma w270806 (m : ℕ) (hm : 4 ≤ m) : 8 * m + 4 ≤ ex m := by
  unfold ex
  calc 8 * m + 4 ≤ (m + 2) ^ 2 := by nlinarith
    _ ≤ (m + 2) ^ (m + 2) := Nat.pow_le_pow_right (by omega) (by omega)

private lemma w894969 (s : ℕ) : 4 ≤ ex s := by
  unfold ex
  calc 4 = 2 ^ 2 := by norm_num
    _ ≤ (s + 2) ^ 2 := Nat.pow_le_pow_left (by omega) _
    _ ≤ (s + 2) ^ (s + 2) := Nat.pow_le_pow_right (by omega) (by omega)

private lemma w277645 (ν : RingSeminorm R) (n : ℕ) (x : R) : ν (n • x) ≤ n * ν x := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [succ_nsmul]
    calc ν (n • x + x) ≤ ν (n • x) + ν x := map_add_le_add ν _ _
      _ ≤ n * ν x + ν x := by linarith
      _ = ((n + 1 : ℕ) : ℝ) * ν x := by push_cast; ring

private lemma w052965 (ν : RingSeminorm R) (k : ℤ) (x : R) :
    ν (k • x) ≤ (k.natAbs : ℝ) * ν x := by
  obtain ⟨n, rfl | rfl⟩ := Int.eq_nat_or_neg k
  · rw [natCast_zsmul]; simpa using w277645 ν n x
  · rw [neg_smul, map_neg_eq_map, natCast_zsmul]; simpa using w277645 ν n x

private lemma w458430 {ν : RingSeminorm R} {s : ℕ} {y : R⸨X⸩} (hy : w488775 ν s y) :
    w488775 ν (2 * s + 1) (LaurentSeries.derivative R y) := by
  have hc : ∀ n : ℤ, (LaurentSeries.derivative R y).coeff n = (n + 1) • y.coeff (n + 1) := by
    intro n
    simp [LaurentSeries.hasseDeriv_coeff]
  refine w738617 (fun n hn => ?_) (fun n hn => ?_)
  · rw [hc, hy.1 (n + 1) (by push_cast at hn; omega), smul_zero]
  · rw [hc]
    by_cases hlt : n + 1 < -(s : ℤ)
    · rw [hy.1 (n + 1) hlt, smul_zero, map_zero]; positivity
    obtain ⟨m, hm⟩ : ∃ m : ℕ, (m : ℤ) = n + 1 + s := ⟨(n + 1 + s).toNat, by omega⟩
    have h1 : (n + 1 + s).toNat = m := by omega
    have h2 : (n + ((2 * s + 1 : ℕ) : ℤ)).toNat = m + s := by push_cast; omega
    have h3 : (n + 1).natAbs ≤ m + s := by omega
    have hb := w918108 hy (n + 1)
    rw [h1] at hb
    rw [h2]
    calc ν ((n + 1) • y.coeff (n + 1)) ≤ ((n + 1).natAbs : ℝ) * ν (y.coeff (n + 1)) :=
          w052965 ν _ _
      _ ≤ (2 : ℝ) ^ (m + s) * 2 ^ (s * (m + 1)) := by
          gcongr
          calc ((n + 1).natAbs : ℝ) ≤ ((m + s : ℕ) : ℝ) := by exact_mod_cast h3
            _ ≤ 2 ^ (m + s) := by exact_mod_cast (Nat.lt_two_pow_self).le
      _ = 2 ^ (m + s + s * (m + 1)) := by ring
      _ ≤ 2 ^ ((2 * s + 1) * (m + s + 1)) := pow_le_pow_right₀ (by norm_num) (by nlinarith)

private lemma w267958 {ν : RingSeminorm R} {s : ℕ} {y z : R⸨X⸩} (hy : w488775 ν s y) (hz : w488775 ν s z) :
    w488775 ν (2 * s + 1) (y * z) := by
  have hsy : ∀ i ∈ y.support, -(s : ℤ) ≤ i := fun i hi => by
    by_contra h; exact hi (hy.1 i (by omega))
  have w240261 : ∀ j ∈ z.support, -(s : ℤ) ≤ j := fun j hj => by
    by_contra h; exact hj (hz.1 j (by omega))
  refine w738617 (fun n hn => ?_) (fun n hn => ?_)
  · rw [HahnSeries.coeff_mul]
    refine Finset.sum_eq_zero fun w842588 hij => ?_
    rw [Finset.mem_antidiagonal] at hij
    have := hsy _ hij.1
    have := w240261 _ hij.2.1
    push_cast at hn
    omega
  · obtain ⟨w, hw⟩ : ∃ w : ℕ, (w : ℤ) = n + 2 * s + 1 := ⟨(n + 2 * s + 1).toNat, by push_cast at hn; omega⟩
    have h2 : (n + ((2 * s + 1 : ℕ) : ℤ)).toNat = w := by push_cast; omega
    rw [h2, HahnSeries.coeff_mul]
    have w220495 : ∀ w842588 ∈ Finset.antidiagonal y.isPWO_support z.isPWO_support n,
        ν (y.coeff w842588.1 * z.coeff w842588.2) ≤ 2 ^ (s * (w + 1)) := by
      intro w842588 hij
      rw [Finset.mem_antidiagonal] at hij
      have hi := hsy _ hij.1
      have hj := w240261 _ hij.2.1
      have hsum : (w842588.1 + s).toNat + 1 + ((w842588.2 + s).toNat + 1) = w + 1 := by omega
      calc ν (y.coeff w842588.1 * z.coeff w842588.2) ≤ ν (y.coeff w842588.1) * ν (z.coeff w842588.2) := map_mul_le_mul ν _ _
        _ ≤ 2 ^ (s * ((w842588.1 + s).toNat + 1)) * 2 ^ (s * ((w842588.2 + s).toNat + 1)) :=
          mul_le_mul (w918108 hy _) (w918108 hz _) (apply_nonneg ν _) (by positivity)
        _ = 2 ^ (s * (w + 1)) := by rw [← pow_add, ← mul_add, hsum]
    have hcard : (Finset.antidiagonal y.isPWO_support z.isPWO_support n).card ≤ w := by
      calc _ ≤ (Finset.Icc (-(s : ℤ)) (n + s)).card := by
            refine Finset.card_le_card_of_injOn Prod.fst (fun w842588 hij => ?_) (fun w842588 hij kl w794563 h => ?_)
            · have hij' := Finset.mem_antidiagonal.1 hij
              have := hsy _ hij'.1
              have := w240261 _ hij'.2.1
              simp only [Finset.coe_Icc, Set.mem_Icc]
              omega
            · have hij' := Finset.mem_antidiagonal.1 hij
              have w171090 := Finset.mem_antidiagonal.1 w794563
              exact Prod.ext h (by omega)
        _ = w := by rw [Int.card_Icc]; omega
    calc ν (∑ w842588 ∈ Finset.antidiagonal y.isPWO_support z.isPWO_support n, y.coeff w842588.1 * z.coeff w842588.2)
        ≤ ∑ w842588 ∈ Finset.antidiagonal y.isPWO_support z.isPWO_support n, ν (y.coeff w842588.1 * z.coeff w842588.2) :=
          Finset.le_sum_of_subadditive ν (map_zero ν).le (map_add_le_add ν) _ _
      _ ≤ (Finset.antidiagonal y.isPWO_support z.isPWO_support n).card • (2 : ℝ) ^ (s * (w + 1)) :=
          Finset.sum_le_card_nsmul _ _ _ w220495
      _ ≤ (2 : ℝ) ^ w * 2 ^ (s * (w + 1)) := by
          rw [nsmul_eq_mul]
          gcongr
          calc ((Finset.antidiagonal y.isPWO_support z.isPWO_support n).card : ℝ) ≤ (w : ℝ) := by
                exact_mod_cast hcard
            _ ≤ 2 ^ w := by exact_mod_cast (Nat.lt_two_pow_self).le
      _ = 2 ^ (w + s * (w + 1)) := by ring
      _ ≤ 2 ^ ((2 * s + 1) * (w + 1)) := pow_le_pow_right₀ (by norm_num) (by nlinarith)

private lemma w761697 {ν : RingSeminorm R} (hν : ν 1 ≤ 1) {ι : Type} (A : Finset ι) (f : ι → R)
    (c : ℝ) (hf : ∀ i ∈ A, ν (f i) ≤ c) : ν (∏ i ∈ A, f i) ≤ c ^ A.card := by
  classical
  induction A using Finset.induction_on with
  | empty => simpa using hν
  | insert a A ha ih =>
    rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha, pow_succ']
    have hc : 0 ≤ c := (apply_nonneg ν _).trans (hf a (Finset.mem_insert_self a A))
    calc ν (f a * ∏ i ∈ A, f i) ≤ ν (f a) * ν (∏ i ∈ A, f i) := map_mul_le_mul ν _ _
      _ ≤ c * c ^ A.card :=
        mul_le_mul (hf a (Finset.mem_insert_self a A))
          (ih fun i hi => hf i (Finset.mem_insert_of_mem hi)) (apply_nonneg ν _) hc

private lemma w454061 {n s : ℕ} (h : n ≤ s) :
    n.factorial * (2 ^ s) ^ n ≤ 2 ^ ex s := by
  have h1 : n.factorial ≤ 2 ^ (s * s) :=
    calc n.factorial ≤ n ^ n := Nat.factorial_le_pow n
      _ ≤ (2 ^ n) ^ n := Nat.pow_le_pow_left Nat.lt_two_pow_self.le n
      _ = 2 ^ (n * n) := (pow_mul 2 n n).symm
      _ ≤ 2 ^ (s * s) := Nat.pow_le_pow_right (by norm_num) (Nat.mul_le_mul h h)
  have h2 : (2 ^ s) ^ n ≤ 2 ^ (s * s) := by
    rw [← pow_mul]
    exact Nat.pow_le_pow_right (by norm_num) (Nat.mul_le_mul_left s h)
  have h3 : s * s + s * s ≤ ex s := by
    unfold ex
    rcases Nat.eq_zero_or_pos s with hs | hs
    · simp [hs]
    calc s * s + s * s ≤ (s + 2) ^ 3 := by nlinarith
      _ ≤ (s + 2) ^ (s + 2) := Nat.pow_le_pow_right (by omega) (by omega)
  calc n.factorial * (2 ^ s) ^ n ≤ 2 ^ (s * s) * 2 ^ (s * s) := Nat.mul_le_mul h1 h2
    _ = 2 ^ (s * s + s * s) := (pow_add 2 _ _).symm
    _ ≤ 2 ^ ex s := Nat.pow_le_pow_right (by norm_num) h3

private lemma v743440 {ν : RingSeminorm R} (hν : ν 1 ≤ 1) {ι : Type} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι R) (s : ℕ) (hc : Fintype.card ι ≤ s) (hM : ∀ i j, ν (M i j) ≤ 2 ^ s) :
    ν M.det ≤ 2 ^ ex s := by
  rw [Matrix.det_apply]
  have w220495 : ∀ σ : Equiv.Perm ι, ν (Equiv.Perm.sign σ • ∏ i, M (σ i) i) ≤ ((2 : ℝ) ^ s) ^ Fintype.card ι := by
    intro σ
    have hp : ν (∏ i, M (σ i) i) ≤ ((2 : ℝ) ^ s) ^ Fintype.card ι :=
      w761697 hν Finset.univ _ _ fun i _ => hM (σ i) i
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h
    · rw [h, one_smul]; exact hp
    · rw [h, Units.neg_smul, one_smul, map_neg_eq_map]; exact hp
  calc ν (∑ σ : Equiv.Perm ι, Equiv.Perm.sign σ • ∏ i, M (σ i) i)
      ≤ ∑ σ : Equiv.Perm ι, ν (Equiv.Perm.sign σ • ∏ i, M (σ i) i) := w805988 ν _ _
    _ ≤ ∑ _σ : Equiv.Perm ι, ((2 : ℝ) ^ s) ^ Fintype.card ι := Finset.sum_le_sum fun σ _ => w220495 σ
    _ = (((Fintype.card ι).factorial * (2 ^ s) ^ Fintype.card ι : ℕ) : ℝ) := by
        simp [Fintype.card_perm]
    _ ≤ ((2 ^ ex s : ℕ) : ℝ) := by exact_mod_cast w454061 hc
    _ = 2 ^ ex s := by push_cast; ring

private lemma w749801 {ν : RingSeminorm R} {s : ℕ} {n : ℤ} {a : R} (hn : -(s : ℤ) ≤ n)
    (ha : ν a ≤ 2 ^ s) : w488775 ν s (single n a) := by
  refine w738617 (fun m hm => HahnSeries.coeff_single_of_ne (by omega)) (fun m _ => ?_)
  by_cases hmn : m = n
  · subst hmn
    rw [HahnSeries.coeff_single_same]
    exact ha.trans (pow_le_pow_right₀ (by norm_num) (Nat.le_mul_of_pos_right s (by omega)))
  · rw [HahnSeries.coeff_single_of_ne hmn, map_zero]
    positivity

private lemma w006661 {ν : RingSeminorm R} {s t : ℕ} {y : R⸨X⸩} (h : w488775 ν s y) (hst : s ≤ t) :
    w488775 ν t y :=
  w738617 (fun n hn => h.1 n (by omega)) fun n _ =>
    (w918108 h n).trans (pow_le_pow_right₀ (by norm_num) (Nat.mul_le_mul hst (by omega)))

private lemma w418729 {ν : RingSeminorm R} {s : ℕ} {y : R⸨X⸩} (h : w488775 ν s y) : w488775 ν s (-y) :=
  ⟨fun n hn => by rw [HahnSeries.coeff_neg, h.1 n hn, neg_zero], fun w => by
    rw [HahnSeries.coeff_neg, map_neg_eq_map]
    exact h.2 w⟩

private lemma w691560 {ν : RingSeminorm R} {s : ℕ} {a : R} {y : R⸨X⸩} (ha : ν a ≤ 2 ^ s)
    (h : w488775 ν s y) : w488775 ν (2 * s) (a • y) := by
  refine w738617 (fun n hn => by rw [HahnSeries.coeff_smul, h.1 n (by omega), smul_zero])
    fun n _ => ?_
  rw [HahnSeries.coeff_smul, smul_eq_mul]
  calc ν (a * y.coeff n) ≤ ν a * ν (y.coeff n) := map_mul_le_mul ν _ _
    _ ≤ 2 ^ s * 2 ^ (s * ((n + s).toNat + 1)) :=
        mul_le_mul ha (w918108 h n) (apply_nonneg _ _) (by positivity)
    _ = 2 ^ (s + s * ((n + s).toNat + 1)) := (pow_add _ _ _).symm
    _ ≤ 2 ^ (2 * s * ((n + (2 * s : ℕ)).toNat + 1)) :=
        pow_le_pow_right₀ (by norm_num) (w886362 _ _ _ (by omega))

private lemma w876668 {ν : RingSeminorm R} {ι : Type} (A : Finset ι) (y : ι → R⸨X⸩) (s : ℕ)
    (hA : A.card ≤ 2 ^ s) (h : ∀ i ∈ A, w488775 ν s (y i)) : w488775 ν (2 * s) (∑ i ∈ A, y i) := by
  refine w738617 (fun n hn => ?_) fun n _ => ?_
  · rw [HahnSeries.coeff_sum]
    exact Finset.sum_eq_zero fun i hi => (h i hi).1 n (by omega)
  · rw [HahnSeries.coeff_sum]
    calc ν (∑ i ∈ A, (y i).coeff n) ≤ ∑ i ∈ A, ν ((y i).coeff n) := w805988 ν _ _
      _ ≤ A.card • (2 : ℝ) ^ (s * ((n + s).toNat + 1)) :=
          Finset.sum_le_card_nsmul _ _ _ fun i hi => w918108 (h i hi) n
      _ ≤ 2 ^ s * 2 ^ (s * ((n + s).toNat + 1)) := by
          rw [nsmul_eq_mul]
          gcongr
          exact_mod_cast hA
      _ = 2 ^ (s + s * ((n + s).toNat + 1)) := (pow_add _ _ _).symm
      _ ≤ 2 ^ (2 * s * ((n + (2 * s : ℕ)).toNat + 1)) :=
          pow_le_pow_right₀ (by norm_num) (w886362 _ _ _ (by omega))

private lemma w037584 {ν : RingSeminorm R} {s : ℕ} {y : R⸨X⸩} (h : w488775 ν s y) {n : ℤ}
    (hn : n ≤ s) : ν (y.coeff n) ≤ 2 ^ ex s :=
  (w918108 h n).trans (pow_le_pow_right₀ (by norm_num)
    ((Nat.mul_le_mul_left s (by omega)).trans (w492295 s)))

private lemma w788416 {ν : RingSeminorm R} (hν : ν 1 ≤ 1) {s : ℕ} {y : R⸨X⸩} (h : w488775 ν s y) (i : ℕ) :
    w488775 ν (3 ^ i * (s + 1)) (y ^ i) := by
  induction i with
  | zero =>
    simp only [pow_zero, one_mul]
    rw [← HahnSeries.single_zero_one]
    exact w749801 (by omega) (hν.trans (one_le_pow₀ (by norm_num)))
  | succ i ih =>
    have hs : s ≤ 3 ^ i * (s + 1) := by nlinarith [Nat.one_le_pow i 3 (by norm_num)]
    rw [pow_succ]
    refine w006661 (w267958 ih (w006661 h hs)) ?_
    have : 1 ≤ 3 ^ i * (s + 1) := by nlinarith [Nat.one_le_pow i 3 (by norm_num)]
    nlinarith

private lemma w877722 (y z : R⸨X⸩) (F : MvPolynomial (Fin 2) R) :
    aeval ![y, z] F = ∑ m ∈ F.support, F.coeff m • (y ^ m 0 * z ^ m 1) := by
  conv_lhs => rw [F.as_sum]
  rw [map_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [aeval_monomial, Finsupp.prod_fintype _ _ (by simp), Fin.prod_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [HahnSeries.algebraMap_apply', PowerSeries.algebraMap_apply, Algebra.algebraMap_self,
    RingHom.id_apply, HahnSeries.ofPowerSeries_C, HahnSeries.C_mul_eq_smul]

private lemma w797177 (F : MvPolynomial (Fin 2) R) (s : ℕ) (hF : F.totalDegree ≤ s) :
    F.support.card ≤ (s + 1) ^ 2 := by
  calc F.support.card ≤ (Finset.range (s + 1) ×ˢ Finset.range (s + 1)).card := by
        refine Finset.card_le_card_of_injOn (fun m => (m 0, m 1)) (fun m hm => ?_) ?_
        · have h := (le_totalDegree (Finset.mem_coe.mp hm)).trans hF
          rw [Finsupp.sum_fintype _ _ (by simp), Fin.sum_univ_two] at h
          simp only [Finset.coe_product, Set.mem_prod, Finset.mem_coe, Finset.mem_range]
          omega
        · intro m _ m' _ hmm'
          simp only [Prod.mk.injEq] at hmm'
          ext i
          fin_cases i
          · exact hmm'.1
          · exact hmm'.2
    _ = (s + 1) ^ 2 := by rw [Finset.card_product, Finset.card_range]; ring

private lemma w664508 {ν : RingSeminorm R} (hν : ν 1 ≤ 1) (s : ℕ) (y z : R⸨X⸩)
    (F : MvPolynomial (Fin 2) R) (hy : w488775 ν s y) (hz : w488775 ν s z) (hF : F.totalDegree ≤ s)
    (hc : ∀ m, ν (F.coeff m) ≤ 2 ^ s) : w488775 ν (ex (ex s)) (aeval ![y, z] F) := by
  set T := 3 ^ s * (s + 1) with hT
  have w941848 : s ≤ T := by nlinarith [Nat.one_le_pow s 3 (by norm_num)]
  have w295639 : ∀ m ∈ F.support, w488775 ν (2 * (2 * T + 1)) (F.coeff m • (y ^ m 0 * z ^ m 1)) := by
    intro m hm
    have w795580 := (le_totalDegree hm).trans hF
    rw [Finsupp.sum_fintype _ _ (by simp), Fin.sum_univ_two] at w795580
    have w462571 : ∀ i ≤ s, 3 ^ i * (s + 1) ≤ T := fun i hi =>
      Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by norm_num) hi)
    refine w691560 ((hc m).trans (pow_le_pow_right₀ (by norm_num) (by omega))) ?_
    exact w267958 (w006661 (w788416 hν hy _) (w462571 _ (by omega)))
      (w006661 (w788416 hν hz _) (w462571 _ (by omega)))
  rw [w877722]
  refine w006661 (w876668 _ _ _ ?_ w295639) ?_
  · calc F.support.card ≤ (s + 1) ^ 2 := w797177 F s hF
      _ ≤ (2 ^ s) ^ 2 := Nat.pow_le_pow_left (Nat.lt_two_pow_self) _
      _ = 2 ^ (2 * s) := by ring
      _ ≤ 2 ^ (2 * (2 * T + 1)) := Nat.pow_le_pow_right (by norm_num) (by omega)
  · calc 2 * (2 * (2 * T + 1)) = 8 * T + 4 := by ring
      _ ≤ 8 * ex s + 4 := by have := w983948      s; omega
      _ ≤ ex (ex s) := w270806 _                  (w894969 s)

private lemma w375322 {ν : RingSeminorm R} (hν : ν 1 ≤ 1) {ι : Type} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι R) (s : ℕ) (hc : Fintype.card ι ≤ s) (hM : ∀ i j, ν (M i j) ≤ 2 ^ s) (i j : ι) :
    ν (M.adjugate i j) ≤ 2 ^ ex s := by
  rw [Matrix.adjugate_apply]
  refine v743440 hν _ s hc fun k l => ?_
  rw [Matrix.updateRow_apply]
  split_ifs
  · rw [Pi.single_apply]
    split_ifs
    · exact hν.trans (one_le_pow₀ (by norm_num))
    · rw [map_zero]
      positivity
  · exact hM k l

theorem w830025 : w899759 := by
  intro R _ ν hν
  refine ⟨fun s n a hn ha => w749801 hn ha, fun s y hy => ⟨fun s' hs' => w006661 hy hs', w418729 hy,
    w458430 hy, fun a ha => w691560 ha hy, fun z hz => w267958 hy hz,
    fun n hn => w037584 hy hn⟩, fun ι A y s hA h => w876668 A y s hA h,
    fun s y z F hy hz hF hc => w664508 hν s y z F hy hz hF hc,
    fun ι _ _ M s hc hM => ⟨v743440 hν M s hc hM, w375322 hν M s hc hM⟩⟩

end w439130.w705092.w541206.v228379
