import P.M94622

noncomputable section
namespace w439130.D
open Polynomial NumberField

variable {F : Type} [Field F] [NumberField F]

private theorem w809172 (x : 𝓞 F) : 0 ≤ house (x : F) := by
  unfold house
  exact norm_nonneg _

private theorem w203699 : house ((0 : 𝓞 F) : F) = 0 := by
  rw [show ((0 : 𝓞 F) : F) = 0 from map_zero (algebraMap (𝓞 F) F)]
  unfold house
  simp

private theorem w965616 : house ((1 : 𝓞 F) : F) ≤ 1 := by
  rw [show ((1 : 𝓞 F) : F) = 1 from map_one (algebraMap (𝓞 F) F)]
  unfold house
  rw [map_one]
  refine (pi_norm_le_iff_of_nonneg zero_le_one).2 (fun i => ?_)
  simp

private theorem w940590 (x y : 𝓞 F) : house ((x + y : 𝓞 F) : F) ≤ house (x : F) + house (y : F) := by
  rw [show ((x + y : 𝓞 F) : F) = (x : F) + (y : F) from map_add (algebraMap (𝓞 F) F) x y]
  unfold house
  rw [map_add]
  exact norm_add_le _ _

private theorem w775523 (x y : 𝓞 F) : house ((x * y : 𝓞 F) : F) ≤ house (x : F) * house (y : F) := by
  rw [show ((x * y : 𝓞 F) : F) = (x : F) * (y : F) from map_mul (algebraMap (𝓞 F) F) x y]
  unfold house
  rw [map_mul]
  exact norm_mul_le _ _

private theorem w091385 (x : 𝓞 F) : house ((-x : 𝓞 F) : F) = house (x : F) := by
  rw [show ((-x : 𝓞 F) : F) = -(x : F) from map_neg (algebraMap (𝓞 F) F) x]
  unfold house
  rw [map_neg, norm_neg]

private theorem w442141 {ι : Type} (s : Finset ι) (f : ι → 𝓞 F) :
    house (((∑ i ∈ s, f i : 𝓞 F)) : F) ≤ ∑ i ∈ s, house ((f i : 𝓞 F) : F) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; rw [w203699]
  | insert x s hx ih =>
    rw [Finset.sum_insert hx, Finset.sum_insert hx]
    exact (w940590 _ _).trans (by linarith)

private theorem w671264 (n : ℕ) (x : 𝓞 F) : house (((n • x : 𝓞 F)) : F) ≤ n * house (x : F) := by
  induction n with
  | zero => rw [zero_nsmul, w203699]; simp
  | succ n ih =>
    rw [succ_nsmul]
    refine (w940590 _ _).trans ?_
    rw [Nat.cast_succ]
    linarith

def w273311 (P : (𝓞 F)[X][X]) (B : ℝ) : Prop := ∀ e : ℕ × ℕ, house ((w112503 P e : 𝓞 F) : F) ≤ B

theorem w273311.mono {P : (𝓞 F)[X][X]} {B B' : ℝ} (h : w273311 P B) (hB : B ≤ B') : w273311 P B' :=
  fun e => (h e).trans hB

theorem w273311.v479103 {P : (𝓞 F)[X][X]} {B : ℝ} (h : w273311 P B) : 0 ≤ B :=
  (w809172 _).trans (h (0, 0))

theorem w273311.add {P Q : (𝓞 F)[X][X]} {B C : ℝ} (hP : w273311 P B) (hQ : w273311 Q C) :
    w273311 (P + Q) (B + C) := fun e => by
  unfold w112503
  rw [Polynomial.coeff_add, Polynomial.coeff_add]
  exact (w940590 _ _).trans (add_le_add (hP e) (hQ e))

theorem w273311.v480196 {P : (𝓞 F)[X][X]} {B : ℝ} (hP : w273311 P B) : w273311 (-P) B := fun e => by
  unfold w112503
  rw [Polynomial.coeff_neg, Polynomial.coeff_neg, w091385]
  exact hP e

theorem w273311.v121055 {P Q : (𝓞 F)[X][X]} {B C : ℝ} (hP : w273311 P B) (hQ : w273311 Q C) :
    w273311 (P - Q) (B + C) := by
  rw [sub_eq_add_neg]
  exact hP.add hQ.v480196

private theorem w196324 (i A : ℕ) :
    ∑ x ∈ Finset.HasAntidiagonal.antidiagonal i, (if x.1 ≤ A then (1 : ℝ) else 0) ≤ A + 1 := by
  rw [Finset.sum_boole]
  have h : ((Finset.HasAntidiagonal.antidiagonal i).filter (fun x => x.1 ≤ A)).card ≤ (Finset.range (A + 1)).card := by
    refine Finset.card_le_card_of_injOn (fun x => x.1) ?_ ?_
    · intro x hx
      simp only [Finset.coe_filter, Set.mem_setOf_eq, Finset.mem_coe, Finset.mem_range] at hx ⊢
      omega
    · intro x hx y hy hxy
      simp only [Finset.coe_filter, Set.mem_setOf_eq, Finset.HasAntidiagonal.mem_antidiagonal] at hx hy
      exact Prod.ext hxy (by simp only at hxy; omega)
  rw [Finset.card_range] at h
  exact_mod_cast h

private theorem w597354 (i A : ℕ) :
    0 ≤ ∑ x ∈ Finset.HasAntidiagonal.antidiagonal i, (if x.1 ≤ A then (1 : ℝ) else 0) :=
  Finset.sum_nonneg fun x _ => by split_ifs <;> norm_num

theorem w273311.mul {P Q : (𝓞 F)[X][X]} {A T : ℕ} {B C : ℝ} (w046396 : w759515 A T P) (hP : w273311 P B)
    (hQ : w273311 Q C) : w273311 (P * Q) ((A + 1) * (T + 1) * (B * C)) := by
  rintro ⟨i, j⟩
  have hB := hP.v479103
  have hC := hQ.v479103
  have w220495 : ∀ x ∈ Finset.HasAntidiagonal.antidiagonal i, ∀ y ∈ Finset.HasAntidiagonal.antidiagonal j,
      house ((((P.coeff x.1).coeff y.1 * (Q.coeff x.2).coeff y.2 : 𝓞 F)) : F) ≤
        (if x.1 ≤ A then (1 : ℝ) else 0) * (if y.1 ≤ T then (1 : ℝ) else 0) * (B * C) := by
    intro x _ y _
    by_cases hx : x.1 ≤ A
    · by_cases hy : y.1 ≤ T
      · rw [if_pos hx, if_pos hy, one_mul, one_mul]
        exact (w775523 _ _).trans
          (mul_le_mul (hP (x.1, y.1)) (hQ (x.2, y.2)) (w809172 _) hB)
      · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (w046396.2 x.1) (not_le.1 hy)), zero_mul,
          w203699, if_neg hy]
        simp
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt w046396.1 (not_le.1 hx)), Polynomial.coeff_zero,
        zero_mul, w203699, if_neg hx]
      simp
  unfold w112503
  simp only [Polynomial.coeff_mul, Polynomial.finsetSum_coeff]
  calc _ ≤ ∑ x ∈ Finset.HasAntidiagonal.antidiagonal i, ∑ y ∈ Finset.HasAntidiagonal.antidiagonal j,
        house ((((P.coeff x.1).coeff y.1 * (Q.coeff x.2).coeff y.2 : 𝓞 F)) : F) :=
        (w442141 _ _).trans (Finset.sum_le_sum fun x _ => w442141 _ _)
    _ ≤ ∑ x ∈ Finset.HasAntidiagonal.antidiagonal i, ∑ y ∈ Finset.HasAntidiagonal.antidiagonal j,
        (if x.1 ≤ A then (1 : ℝ) else 0) * (if y.1 ≤ T then (1 : ℝ) else 0) * (B * C) :=
        Finset.sum_le_sum fun x hx => Finset.sum_le_sum fun y hy => w220495 x hx y hy
    _ = (∑ x ∈ Finset.HasAntidiagonal.antidiagonal i, (if x.1 ≤ A then (1 : ℝ) else 0)) *
        (∑ y ∈ Finset.HasAntidiagonal.antidiagonal j, (if y.1 ≤ T then (1 : ℝ) else 0)) * (B * C) := by
        rw [Finset.sum_mul_sum, Finset.sum_mul]
        exact Finset.sum_congr rfl fun x _ => by rw [Finset.sum_mul]
    _ ≤ _ := mul_le_mul (mul_le_mul (w196324 i A) (w196324 j T)
          (w597354 j T) (by positivity)) le_rfl (mul_nonneg hB hC) (by positivity)

theorem w569746 {R : Type} [CommRing R] (u : R[X][X]) (i : ℕ) : (w632723 u).coeff i = derivative (u.coeff i) := by
  classical
  simp only [w632723, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial, Finset.sum_ite_eq',
    Finset.sum_ite_eq, Polynomial.mem_support_iff]
  split_ifs with h
  · rfl
  · push_neg at h
    rw [h, derivative_zero]

theorem w273311.v367928 {P : (𝓞 F)[X][X]} {A T : ℕ} {B : ℝ} (w046396 : w759515 A T P) (hP : w273311 P B) :
    w273311 (Polynomial.derivative P) (A * B) := by
  rintro ⟨i, j⟩
  have hB := hP.v479103
  unfold w112503
  simp only
  rw [Polynomial.coeff_derivative]
  by_cases hi : i + 1 ≤ A
  · rw [show P.coeff (i + 1) * ((i : (𝓞 F)[X]) + 1) = (i + 1) • P.coeff (i + 1) by
      rw [nsmul_eq_mul]; push_cast; ring, Polynomial.coeff_smul]
    exact (w671264 _ _).trans
      (mul_le_mul (by exact_mod_cast hi) (hP (i + 1, j)) (w809172 _) (Nat.cast_nonneg _))
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt w046396.1 (by omega)), zero_mul,
      Polynomial.coeff_zero, w203699]
    exact mul_nonneg (Nat.cast_nonneg _) hB

theorem w273311.w632723 {P : (𝓞 F)[X][X]} {A T : ℕ} {B : ℝ} (w046396 : w759515 A T P) (hP : w273311 P B) :
    w273311 (w632723 P) (T * B) := by
  rintro ⟨i, j⟩
  have hB := hP.v479103
  unfold w112503
  simp only
  rw [w569746, Polynomial.coeff_derivative]
  by_cases hj : j + 1 ≤ T
  · rw [show (P.coeff i).coeff (j + 1) * ((j : 𝓞 F) + 1) = (j + 1) • (P.coeff i).coeff (j + 1) by
      rw [nsmul_eq_mul]; push_cast; ring]
    exact (w671264 _ _).trans
      (mul_le_mul (by exact_mod_cast hj) (hP (i, j + 1)) (w809172 _) (Nat.cast_nonneg _))
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (w046396.2 i) (by omega)), zero_mul,
      w203699]
    exact mul_nonneg (Nat.cast_nonneg _) hB

section Box
variable {R : Type} [CommRing R]

theorem w759515.mono {A T A' T' : ℕ} {u : R[X][X]} (h : w759515 A T u) (hA : A ≤ A') (hT : T ≤ T') :
    w759515 A' T' u :=
  ⟨h.1.trans hA, fun i => (h.2 i).trans hT⟩

theorem w759515.v367928 {A T : ℕ} {u : R[X][X]} (h : w759515 A T u) : w759515 A T (Polynomial.derivative u) := by
  refine ⟨(Polynomial.natDegree_derivative_le u).trans (by have := h.1; omega), fun i => ?_⟩
  rw [Polynomial.coeff_derivative, show u.coeff (i + 1) * ((i : R[X]) + 1) = (i + 1) • u.coeff (i + 1) by
    rw [nsmul_eq_mul]; push_cast; ring]
  exact (Polynomial.natDegree_smul_le _ _).trans (h.2 _)

theorem w759515.w632723 {A T : ℕ} {u : R[X][X]} (h : w759515 A T u) : w759515 A T (w632723 u) := by
  refine ⟨Polynomial.natDegree_le_iff_coeff_eq_zero.2 fun i hi => ?_, fun i => ?_⟩
  · rw [w569746, Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt h.1 (by exact_mod_cast hi)),
      Polynomial.derivative_zero]
  · rw [w569746]
    exact (Polynomial.natDegree_derivative_le _).trans (by have := h.2 i; omega)

theorem w989492 (e : ℕ × ℕ) : w759515 e.1 e.2 (w799082 e : R[X][X]) := by
  refine ⟨Polynomial.natDegree_monomial_le _, fun i => ?_⟩
  simp only [w799082, Polynomial.coeff_monomial]
  split_ifs
  · exact Polynomial.natDegree_monomial_le _
  · simp

theorem w047540 {A T : ℕ} (k : Fin ((A + 1) * (T + 1))) : (w554553 A T k).1 ≤ A ∧ (w554553 A T k).2 ≤ T :=
  ⟨Nat.lt_succ_iff.1 (finProdFinEquiv.symm k).1.isLt, Nat.lt_succ_iff.1 (finProdFinEquiv.symm k).2.isLt⟩

theorem w545353 (G : (MvPolynomial (Fin 2) R)[X]) (i j : ℕ) :
    w112503 (w710569 G) (i, j) = ∑ m ∈ (G.coeff i).support, if j = m 1 then (G.coeff i).coeff m else 0 := by
  simp only [w112503, w710569, Polynomial.coeff_map]
  rw [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, MvPolynomial.aeval_def, MvPolynomial.eval₂_eq',
    Polynomial.finsetSum_coeff]
  refine Finset.sum_congr rfl fun m _ => ?_
  simp [Fin.prod_univ_two, Polynomial.coeff_C_mul_X_pow, Polynomial.algebraMap_eq]

theorem w977590.w268921 {a N i : ℕ} {G : (MvPolynomial (Fin 2) R)[X]} (hG : w977590 a N G) {m : Fin 2 →₀ ℕ}
    (hm : m ∈ (G.coeff i).support) : i ≤ N ∧ m 0 + m 1 = a * (N - i) := by
  by_cases hi : i ≤ N
  · refine ⟨hi, ?_⟩
    have h1 := hG.hom i hi (MvPolynomial.mem_support_iff.1 hm)
    rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp)] at h1
    simpa [Fin.sum_univ_two] using h1
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [hG.deg]; omega)] at hm
    simp at hm

theorem w977590.w645338 {a N : ℕ} {G : (MvPolynomial (Fin 2) R)[X]} (hG : w977590 a N G) :
    w759515 N (a * N) (w710569 G) := by
  refine ⟨(Polynomial.natDegree_map_le).trans hG.deg.le, fun i => ?_⟩
  refine Polynomial.natDegree_le_iff_coeff_eq_zero.2 fun j hj => ?_
  have := w545353 G i j
  simp only [w112503] at this
  rw [this]
  refine Finset.sum_eq_zero fun m hm => if_neg fun hjm => ?_
  obtain ⟨-, h⟩ := hG.w268921 hm
  have : a * (N - i) ≤ a * N := Nat.mul_le_mul_left _ (Nat.sub_le _ _)
  have : (a * N : ℕ) < j := by exact_mod_cast hj
  omega

end Box

theorem w230727 (e : ℕ × ℕ) : w273311 (w799082 e : (𝓞 F)[X][X]) 1 := by
  rintro ⟨i, j⟩
  simp only [w112503, w799082, Polynomial.coeff_monomial]
  by_cases h1 : e.1 = i
  · rw [if_pos h1, Polynomial.coeff_monomial]
    split_ifs
    · exact w965616
    · rw [w203699]
      norm_num
  · rw [if_neg h1, Polynomial.coeff_zero, w203699]
    norm_num

theorem w977590.w426154 {a N : ℕ} {G : (MvPolynomial (Fin 2) (𝓞 F))[X]} {Λ : ℝ} (hG : w977590 a N G)
    (hΛ : ∀ i m, Real.log (max 1 (house (((G.coeff i).coeff m : 𝓞 F) : F))) ≤ Λ) :
    w273311 (w710569 G) (Real.exp Λ) := by
  classical
  rintro ⟨i, j⟩
  rw [w545353]
  refine (w442141 _ _).trans ?_
  have hle : ∀ m, house ((((G.coeff i).coeff m : 𝓞 F)) : F) ≤ Real.exp Λ := fun m =>
    (le_max_right _ _).trans
      ((Real.log_le_iff_le_exp (lt_of_lt_of_le zero_lt_one (le_max_left _ _))).1 (hΛ i m))
  have hcard : ((G.coeff i).support.filter (fun m => j = m 1)).card ≤ 1 := by
    refine Finset.card_le_one.2 fun m hm m' hm' => ?_
    rw [Finset.mem_filter] at hm hm'
    have h1 := (hG.w268921 hm.1).2
    have h2 := (hG.w268921 hm'.1).2
    have h3 := hm.2
    have h4 := hm'.2
    ext k
    fin_cases k
    · simp only [Fin.zero_eta, Fin.isValue]
      omega
    · simp only [Fin.mk_one, Fin.isValue]
      omega
  calc ∑ m ∈ (G.coeff i).support, house (((if j = m 1 then (G.coeff i).coeff m else 0 : 𝓞 F)) : F)
      = ∑ m ∈ (G.coeff i).support.filter (fun m => j = m 1), house ((((G.coeff i).coeff m : 𝓞 F)) : F) := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun m _ => ?_
        split_ifs
        · rfl
        · exact w203699
    _ ≤ ∑ _m ∈ (G.coeff i).support.filter (fun m => j = m 1), Real.exp Λ := Finset.sum_le_sum fun m _ => hle m
    _ = ((G.coeff i).support.filter (fun m => j = m 1)).card * Real.exp Λ := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ 1 * Real.exp Λ := mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (Real.exp_pos _).le
    _ = Real.exp Λ := one_mul _

private theorem w141014 {n m B K : ℝ} (hn : 0 ≤ n) (hm : 0 ≤ m) (hK : K = 64 * (n + 1) ^ 6 * (m + 1) ^ 4) :
    4 * ((n + 1) * (m + 1)) ^ 2 * n ^ 2 * m * B ^ 2 ≤ K * B ^ 2 := by
  have hx : 1 ≤ n + 1 := by linarith
  have hy : 1 ≤ m + 1 := by linarith
  refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg B)
  calc 4 * ((n + 1) * (m + 1)) ^ 2 * n ^ 2 * m ≤ 4 * ((n + 1) * (m + 1)) ^ 2 * (n + 1) ^ 2 * (m + 1) := by
        gcongr <;> linarith
    _ = 4 * ((n + 1) ^ 4 * (m + 1) ^ 3) := by ring
    _ ≤ 64 * ((n + 1) ^ 6 * (m + 1) ^ 4) :=
        mul_le_mul (by norm_num) (mul_le_mul (pow_le_pow_right₀ hx (by norm_num))
          (pow_le_pow_right₀ hy (by norm_num)) (by positivity) (by positivity)) (by positivity) (by norm_num)
    _ = K := by rw [hK]; ring

private theorem w006655 {n m B K : ℝ} (hn : 0 ≤ n) (hm : 0 ≤ m) (hB : 1 ≤ B)
    (hK : K = 64 * (n + 1) ^ 6 * (m + 1) ^ 4) : (n + 1) * (m + 1) * ((n + 1) * B) ≤ K * B ^ 2 := by
  have hx : 1 ≤ n + 1 := by linarith
  have hy : 1 ≤ m + 1 := by linarith
  calc (n + 1) * (m + 1) * ((n + 1) * B) = (n + 1) ^ 2 * (m + 1) * B := by ring
    _ ≤ 64 * (n + 1) ^ 6 * (m + 1) ^ 4 * B ^ 2 := by
        have h1 : (n + 1) ^ 2 ≤ (n + 1) ^ 6 := pow_le_pow_right₀ hx (by norm_num)
        have h2 : m + 1 ≤ (m + 1) ^ 4 := by
          calc m + 1 = (m + 1) ^ 1 := (pow_one _).symm
            _ ≤ (m + 1) ^ 4 := pow_le_pow_right₀ hy (by norm_num)
        have h3 : B ≤ B ^ 2 := by nlinarith
        have h4 : (n + 1) ^ 2 * (m + 1) * B ≤ (n + 1) ^ 6 * (m + 1) ^ 4 * B ^ 2 :=
          mul_le_mul (mul_le_mul h1 h2 (by positivity) (by positivity)) h3 (by linarith) (by positivity)
        nlinarith [h4, show (0 : ℝ) ≤ (n + 1) ^ 6 * (m + 1) ^ 4 * B ^ 2 by positivity]
    _ = K * B ^ 2 := by rw [hK]

private theorem w488471 {h K Λ : ℝ} (hK : 1 ≤ K) (hΛ : 0 ≤ Λ) (hh : h ≤ K * Real.exp Λ ^ 2) :
    Real.log (max 1 h) ≤ 2 * Λ + Real.log K := by
  have hE : 1 ≤ Real.exp Λ ^ 2 := one_le_pow₀ (Real.one_le_exp hΛ)
  have h1 : 1 ≤ K * Real.exp Λ ^ 2 := one_le_mul_of_one_le_of_one_le hK hE
  calc Real.log (max 1 h) ≤ Real.log (K * Real.exp Λ ^ 2) :=
        Real.log_le_log (lt_of_lt_of_le zero_lt_one (le_max_left _ _)) (max_le h1 hh)
    _ = 2 * Λ + Real.log K := by
        rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_exp]
        push_cast
        ring

theorem w881104 : w382593 := by
  intro a N F _ _ w452882 Λ hΛ hG w639332
  have hB : 1 ≤ Real.exp Λ := Real.one_le_exp hΛ
  have hK1 : (1 : ℝ) ≤ (w392837 a N : ℝ) := by
    exact_mod_cast Nat.succ_le_of_lt (by unfold w392837; positivity)
  have hK : (w392837 a N : ℝ) = 64 * ((N : ℝ) + 1) ^ 6 * (((a * N : ℕ) : ℝ) + 1) ^ 4 := by
    unfold w392837
    push_cast
    ring
  have hn : (0 : ℝ) ≤ N := Nat.cast_nonneg _
  have hm : (0 : ℝ) ≤ ((a * N : ℕ) : ℝ) := Nat.cast_nonneg _
  have hnn : (N : ℝ) ≤ N + 1 := by linarith
  have w046396 : w759515 N (a * N) (w710569 w452882) := hG.w645338
  have w736210 : w273311 (w710569 w452882) (Real.exp Λ) := hG.w426154 w639332
  have w209727 := w046396.v367928
  have hg := w736210.v367928 w046396
  have w891327 := w046396.w632723
  have ht := w736210.w632723 w046396
  have w860278 : ∀ A k, A ≤ N → w759515 N (a * N) (w799082 (w554553 A (a * N) k) : (𝓞 F)[X][X]) := fun A k hA =>
    (w989492 _).mono ((w047540 k).1.trans hA) (w047540 k).2
  have w745081 : (N + 1 : ℝ) * (((a * N : ℕ) : ℝ) + 1) * ((N + 1) * Real.exp Λ) ≤
      (w392837 a N : ℝ) * Real.exp Λ ^ 2 := w006655 hn hm hB hK
  have w424931 : ∀ c : ℝ, 0 ≤ c → c ≤ N + 1 →
      (N + 1 : ℝ) * (((a * N : ℕ) : ℝ) + 1) * (c * Real.exp Λ) ≤ (w392837 a N : ℝ) * Real.exp Λ ^ 2 :=
    fun c hc0 hc => le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hc (by linarith))
      (by positivity)) w745081
  have hR : ∀ k, w273311 (w885033 (w710569 w452882) (w799082 (w554553 (N - 1) (a * N) k)))
      ((w392837 a N : ℝ) * Real.exp Λ ^ 2) := by
    intro k
    have hu := w230727 (F := F) (w554553 (N - 1) (a * N) k)
    have hk := w860278 (N - 1) k (Nat.sub_le _ _)
    have h1 : w273311 (w312041 (w710569 w452882) (w799082 (w554553 (N - 1) (a * N) k))) _ :=
      (w273311.mul w209727 hg (hu.w632723 hk)).v121055 (w273311.mul w891327 ht (hu.v367928 hk))
    have h2 : w273311 (w312041 (w710569 w452882) (derivative (w710569 w452882))) _ :=
      (w273311.mul w209727 hg (hg.w632723 w209727)).v121055 (w273311.mul w891327 ht (hg.v367928 w209727))
    exact ((w273311.mul w209727 hg h1).v121055 (w273311.mul hk hu h2)).mono
      ((le_of_eq (by ring)).trans (w141014 hn hm hK))
  refine ⟨fun o c => w488471 hK1 hΛ ?_, fun o c => w488471 hK1 hΛ ?_⟩
  · induction c using Fin.addCases with
    | left w144888 =>
      simp only [w343343, Fin.addCases_left]
      exact hR w144888 _
    | right w364621 =>
      simp only [w343343, Fin.addCases_right]
      exact (w273311.mul w046396 w736210 (w230727 _)).v480196.mono
        ((le_of_eq (by ring)).trans (w424931 1 zero_le_one (by linarith))) _
  · induction c using Fin.addCases with
    | left w040329 =>
      simp only [w477402, Fin.addCases_left]
      exact (w273311.mul (w860278 (N - 1) w040329 (Nat.sub_le _ _)) (w230727 _) w736210).mono
        ((le_of_eq (by ring)).trans (w424931 1 zero_le_one (by linarith))) _
    | right w093081 =>
      simp only [w477402, Fin.addCases_right]
      exact (w273311.mul (w860278 (N - 1) w093081 (Nat.sub_le _ _)) (w230727 _) hg).mono
        ((le_of_eq (by ring)).trans (w424931 N hn hnn)) _

end w439130.D
