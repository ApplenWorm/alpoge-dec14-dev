import P.M99131
import P.M16000

noncomputable section
namespace w439130.v262029.v819083.w891367
open NumberField Module w439130.w906888 Polynomial
open w351061 (ht)

namespace w831906

theorem w511933 {K : Type} [Field K] [NumberField K] (a : 𝓞 K) :
    ht (a : K) ≤ Real.log (max 1 (house (a : K))) := by
  have hfin : ∑ᶠ v : FinitePlace K, Real.posLog (v (a : K)) = 0 := by
    apply finsum_eq_zero_of_forall_eq_zero
    intro v
    have h1 : v (a : K) ≤ 1 := by
      rw [← FinitePlace.norm_embedding_eq]
      exact FinitePlace.norm_le_one (K := K) (v := FinitePlace.maximalIdeal v) (x := a)
    rw [Real.posLog_eq_zero_iff, abs_of_nonneg (apply_nonneg _ _)]
    exact h1
  have hinf : ∑ v : InfinitePlace K, (v.mult : ℝ) * Real.posLog (v (a : K)) ≤
      finrank ℚ K * Real.posLog (house (a : K)) := by
    calc ∑ v : InfinitePlace K, (v.mult : ℝ) * Real.posLog (v (a : K))
        ≤ ∑ v : InfinitePlace K, (v.mult : ℝ) * Real.posLog (house (a : K)) := by
          refine Finset.sum_le_sum fun v _ => mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
          refine Real.posLog_le_posLog (by linarith [apply_nonneg v (a : K)]) ?_
          rw [← InfinitePlace.norm_embedding_eq]
          exact norm_embedding_le_house _ _
      _ = finrank ℚ K * Real.posLog (house (a : K)) := by
          rw [← Finset.sum_mul]
          exact_mod_cast congrArg (fun n : ℕ => (n : ℝ) * Real.posLog (house (a : K))) InfinitePlace.sum_mult_eq
  have hd : (0 : ℝ) < finrank ℚ K := by exact_mod_cast finrank_pos
  unfold ht
  rw [div_le_iff₀ hd, NumberField.logHeight₁_eq, hfin, add_zero, ← Real.posLog_eq_log_max_one (house_nonneg _)]
  linarith

theorem w324825 {K : Type} [Field K] [NumberField K] {v : K} (w573381 : IsIntegral ℤ v) :
    ht v ≤ Real.log (max 1 (house v)) :=
  w511933 (⟨v, w573381⟩ : 𝓞 K)

theorem w368845 {n : ℕ} (z : ℂ) (c : Fin n → ℂ) {M : ℝ} (hM : 0 < M)
    (hc : ∀ k, ‖c k‖ ≤ M ^ (n - k : ℕ)) (h : z ^ n + ∑ k, c k * z ^ (k : ℕ) = 0) : ‖z‖ ≤ 2 * M := by
  by_contra hlt'
  have hlt := not_le.mp hlt'
  set r := ‖z‖ with hr
  have key : ∀ m : ℕ, ∑ k ∈ Finset.range m, M ^ (m - k) * r ^ k ≤ r ^ m - M ^ m := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      have hsplit : ∑ k ∈ Finset.range (m + 1), M ^ (m + 1 - k) * r ^ k =
          M * (∑ k ∈ Finset.range m, M ^ (m - k) * r ^ k + r ^ m) := by
        rw [Finset.sum_range_succ, mul_add, Finset.mul_sum]
        congr 1
        · refine Finset.sum_congr rfl fun k hk => ?_
          rw [Finset.mem_range] at hk
          rw [show m + 1 - k = (m - k) + 1 by omega, pow_succ]
          ring
        · simp
      rw [hsplit]
      have hrM : 2 * M ≤ r := hlt.le
      have hr0 : 0 ≤ r := norm_nonneg _
      have w426712 : 0 ≤ M ^ m := pow_nonneg hM.le _
      have hrm : M ^ m ≤ r ^ m := pow_le_pow_left₀ hM.le (by linarith) m
      calc M * (∑ k ∈ Finset.range m, M ^ (m - k) * r ^ k + r ^ m) ≤ M * (r ^ m - M ^ m + r ^ m) :=
            mul_le_mul_of_nonneg_left (by linarith) hM.le
        _ ≤ r ^ (m + 1) - M ^ (m + 1) := by
            rw [pow_succ, pow_succ]
            nlinarith [mul_le_mul_of_nonneg_left hrM (by linarith : (0 : ℝ) ≤ r ^ m)]
  have w815141 : z ^ n = -∑ k, c k * z ^ (k : ℕ) := eq_neg_of_add_eq_zero_left h
  have hle : r ^ n ≤ ∑ k ∈ Finset.range n, M ^ (n - k) * r ^ k := by
    have := congrArg norm w815141
    rw [norm_pow, norm_neg] at this
    rw [← hr] at this
    rw [this, ← Fin.sum_univ_eq_sum_range (fun k => M ^ (n - k) * r ^ k)]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_)
    rw [norm_mul, norm_pow]
    exact mul_le_mul_of_nonneg_right (hc k) (pow_nonneg (norm_nonneg _) _)
  have := (hle.trans (key n))
  linarith [pow_pos hM n]


theorem w944874 {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
    (t : F) : house (algebraMap F E t) ≤ house t := by
  obtain ⟨σ, -, hσ⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
    (fun φ : E →+* ℂ => ‖φ (algebraMap F E t)‖₊)
  rw [house_eq_sup', hσ, coe_nnnorm]
  exact norm_embedding_le_house t (σ.comp (algebraMap F E))

theorem w998141 {K : Type} [Field K] [NumberField K] {t : 𝓞 K} {b : ℝ} (hb : v896959.w168457 t ≤ b)
    (σ : K →+* ℂ) : ‖σ t‖ ≤ Real.exp b := by
  have h1 : max 1 (house (t : K)) ≤ Real.exp b := by
    rw [← Real.log_le_iff_le_exp (by positivity)]
    exact hb
  exact (norm_embedding_le_house _ σ).trans ((le_max_right _ _).trans h1)

theorem w993117 {F E : Type} [Field F] [Field E] [Algebra F E] [FiniteDimensional F E] (x : E) :
    x ^ finrank F E + ∑ k : Fin (finrank F E),
      algebraMap F E ((LinearMap.charpoly (Algebra.lmul F E x)).coeff k) * x ^ (k : ℕ) = 0 := by
  have w618489 : aeval x (LinearMap.charpoly (Algebra.lmul F E x)) = 0 := by
    have h := LinearMap.aeval_self_charpoly (Algebra.lmul F E x)
    rw [Polynomial.aeval_algHom_apply] at h
    simpa using congrArg (fun f => f 1) h
  set p := LinearMap.charpoly (Algebra.lmul F E x)
  have w295639 : p.Monic := LinearMap.charpoly_monic _
  have w795580 : p.natDegree = finrank F E := LinearMap.charpoly_natDegree _
  rw [aeval_eq_sum_range, w795580, Finset.sum_range_succ, ← w795580, w295639.coeff_natDegree, w795580, one_smul,
    add_comm] at w618489
  rw [← w618489, Fin.sum_univ_eq_sum_range (fun k => algebraMap F E (p.coeff k) * x ^ k)]
  simp only [Algebra.smul_def]

end w831906

open w831906 in
theorem w266734 : w831906 := by
  intro hB hC F E _ _ _ _ _ _ N h y hN hy hh hyh
  classical
  set b := w529411 N h (w697787 F) with w860044
  set d := finrank F E with hd
  set a : E → ℕ → F := fun x i => (LinearMap.charpoly (Algebra.lmul F E x)).coeff i with ha
  obtain ⟨m, z, hm0, hmb, hz⟩ := hB F (E × ℕ) (y ×ˢ Finset.range d) (fun q => a q.1 q.2)
  have hsum : ∑ q ∈ y ×ˢ Finset.range d, ht (a q.1 q.2) + 2 * w697787 F ≤ b := by
    have w220495 : ∀ q ∈ y ×ˢ Finset.range d, ht (a q.1 q.2) ≤ N * (h + 1) := by
      intro q hq
      have hx := hyh q.1 (Finset.mem_product.1 hq).1
      have h0 : 0 ≤ ht q.1 := div_nonneg (by positivity) (Nat.cast_nonneg _)
      calc ht (a q.1 q.2) ≤ d * (ht q.1 + 1) := hC F E q.1 q.2
        _ ≤ N * (h + 1) := mul_le_mul (by exact_mod_cast hN) (by linarith) (by linarith) (Nat.cast_nonneg _)
    have hcard : ((y ×ˢ Finset.range d).card : ℝ) ≤ N * N := by
      rw [Finset.card_product, Finset.card_range]
      push_cast
      exact mul_le_mul (by exact_mod_cast hy) (by exact_mod_cast hN) (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    have hs := Finset.sum_le_card_nsmul _ _ _ w220495
    rw [nsmul_eq_mul] at hs
    have w807147 : 0 ≤ (N : ℝ) * (h + 1) := by positivity
    have w728137 := mul_le_mul_of_nonneg_right hcard w807147
    have he : (N : ℝ) ^ 2 * (N * h + N) = N * N * (N * (h + 1)) := by ring
    simp only [w860044, w529411]
    linarith
  have w172686 : v896959.w168457 m ≤ b := hmb.trans hsum
  have w438260 : IsIntegral ℤ (algebraMap F E (m : F)) := (RingOfIntegers.isIntegral_coe m).algebraMap
  have w681542 : ∀ τ : E →+* ℂ, ‖τ (algebraMap F E (m : F))‖ ≤ Real.exp b := fun τ =>
    w998141 w172686 (τ.comp (algebraMap F E))
  refine ⟨m, hm0, fun φ => w998141 w172686 φ, ?_, ?_⟩
  · calc ht (algebraMap F E (m : F)) ≤ Real.log (max 1 (house (algebraMap F E (m : F)))) :=
          w324825 w438260
      _ ≤ v896959.w168457 m := Real.log_le_log (by positivity) (max_le_max le_rfl (w944874 _))
      _ ≤ b := w172686
  intro x hx
  set D' := algebraMap F E (m : F) with hD'
  have w579332 : ∀ k : Fin d, (z (x, k) : F) = m * a x k ∧ v896959.w168457 (z (x, k)) ≤ b := fun k =>
    let h' := hz (x, k) (Finset.mem_product.2 ⟨hx, Finset.mem_range.2 k.2⟩)
    ⟨h'.1, h'.2.trans hsum⟩
  set e : Fin d → E := fun k => D' ^ (d - k - 1) * algebraMap F E (z (x, k)) with he
  have heq : (D' * x) ^ d + ∑ k, e k * (D' * x) ^ (k : ℕ) = 0 := by
    have hfac : (D' * x) ^ d + ∑ k, e k * (D' * x) ^ (k : ℕ) =
        D' ^ d * (x ^ d + ∑ k : Fin d, algebraMap F E (a x k) * x ^ (k : ℕ)) := by
      rw [mul_add, Finset.mul_sum, mul_pow]
      congr 1
      refine Finset.sum_congr rfl fun k _ => ?_
      have hk := k.isLt
      have w462571 : D' ^ d = D' ^ (d - k - 1) * D' * D' ^ (k : ℕ) := by
        rw [← pow_succ, ← pow_add]
        congr 1
        omega
      simp only [he, (w579332 k).1, map_mul, w462571, mul_pow]
      ring
    rw [hfac, w993117 x, mul_zero]
  refine ⟨w439130.V.v817492.w187995.w802934 (D' * x) e (fun k => ?_) heq, fun τ => ?_⟩
  · exact (w438260.pow _).mul (RingOfIntegers.isIntegral_coe (z (x, k))).algebraMap
  · refine w368845 (τ (D' * x)) (fun k => τ (e k)) (Real.exp_pos b) (fun k => ?_) ?_
    · have hk := k.isLt
      have w332046 : ‖τ (algebraMap F E (z (x, k) : F))‖ ≤ Real.exp b :=
        w998141 (w579332 k).2 (τ.comp (algebraMap F E))
      calc ‖τ (e k)‖ = ‖τ D'‖ ^ (d - k - 1) * ‖τ (algebraMap F E (z (x, k) : F))‖ := by
            simp only [he, map_mul, map_pow, norm_mul, norm_pow]
        _ ≤ Real.exp b ^ (d - k - 1) * Real.exp b :=
            mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (w681542 τ) _) w332046 (norm_nonneg _)
              (pow_nonneg (Real.exp_pos b).le _)
        _ = Real.exp b ^ (d - k : ℕ) := by
            rw [← pow_succ]
            congr 1
            omega
    · have h2 := congrArg τ heq
      rw [map_add, map_pow, map_sum, map_zero] at h2
      rw [← h2]
      congr 1
      exact Finset.sum_congr rfl fun k _ => by rw [map_mul τ (e k), map_pow]

end w439130.v262029.v819083.w891367
