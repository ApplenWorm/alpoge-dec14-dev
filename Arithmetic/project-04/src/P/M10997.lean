module
public import P.M21290
public import Mathlib.Analysis.Normed.Ring.InfiniteSum
public import Mathlib.Analysis.Normed.Module.FiniteDimension

@[expose] public section

namespace ModularForm

open UpperHalfPlane Function.Periodic
open scoped MatrixGroups

variable {A : Type*} [CommRing A] [Algebra A ℂ]

theorem w682642 (N : ℕ) (τ : ℍ) :
    qParam N ((ModularGroup.T • τ : ℍ) : ℂ) =
      Complex.exp (2 * Real.pi * Complex.I / N) * qParam N τ := by
  rw [modular_T_smul, coe_vadd, qParam, qParam, ← Complex.exp_add]
  congr 1
  push_cast
  ring

theorem w815437 {N : ℕ} (hN : 0 < N) (τ : ℍ) :
    qParam ((1 : ℕ) : ℝ) (τ : ℂ) = qParam N τ ^ N := by
  have hN' : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  rw [qParam, qParam, ← Complex.exp_nat_mul]
  congr 1
  push_cast
  field_simp

theorem w317353 {N : ℕ} (hN : 0 < N) {d : ℕ → ℂ}
    (hd : ∀ τ : ℍ, HasSum (fun n ↦ d n * qParam N τ ^ n) 0) (n : ℕ) : d n = 0 := by
  have hh : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have w579418 : ∀ τ : ℍ,
      HasSum (fun m ↦ (0 : ℕ → ℂ) m • qParam N τ ^ m) ((fun _ : ℍ ↦ (0 : ℂ)) τ) :=
    fun τ ↦ by simp [hasSum_zero]
  have han : AnalyticAt ℂ (cuspFunction (N : ℝ) (fun _ : ℍ ↦ (0 : ℂ))) 0 :=
    analyticAt_cuspFunction_zero hh (fun _ ↦ rfl) mdifferentiable_const
      (isBoundedAtImInfty_of_hasSum_qExpansion hh w579418)
  have h1 := (hasFPowerSeriesOnBall_cuspFunction hh han (c := d)
    (fun τ ↦ by simpa [smul_eq_mul] using hd τ)).hasFPowerSeriesAt
  have h2 := (hasFPowerSeriesOnBall_cuspFunction hh han w579418).hasFPowerSeriesAt
  have key := congr_arg (FormalMultilinearSeries.coeff · n) (h1.eq_formalMultilinearSeries h2)
  rwa [FormalMultilinearSeries.coeff_ofScalars, FormalMultilinearSeries.coeff_ofScalars] at key

theorem w747391.w734375 {N a : ℕ} {c d : ℕ → A} {f : ℍ → ℂ} (hN : 0 < N)
    (hc : w747391 N a c f) (hd : w747391 N a d f) (n : ℕ) :
    algebraMap A ℂ (c n) = algebraMap A ℂ (d n) := by
  refine sub_eq_zero.mp (w317353 hN
    (d := fun n ↦ algebraMap A ℂ (c n) - algebraMap A ℂ (d n)) (fun τ ↦ ?_) n)
  simpa [sub_mul] using (hc τ).sub (hd τ)

theorem w358625 {x y : ℕ → ℂ} {T X Y : ℂ}
    (hx : HasSum (fun n ↦ x n * T ^ n) X) (hy : HasSum (fun n ↦ y n * T ^ n) Y) :
    HasSum (fun n ↦ (∑ p ∈ Finset.antidiagonal n, x p.1 * y p.2) * T ^ n) (X * Y) := by
  have hfx : Summable fun n ↦ ‖x n * T ^ n‖ := summable_norm_iff.2 hx.summable
  have hfy : Summable fun n ↦ ‖y n * T ^ n‖ := summable_norm_iff.2 hy.summable
  have hs := (summable_norm_sum_mul_antidiagonal_of_summable_norm hfx hfy).of_norm
  have ht := tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm hfx hfy
  rw [hx.tsum_eq, hy.tsum_eq] at ht
  rw [ht]
  convert hs.hasSum using 2 with n
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun p hp ↦ ?_
  rw [← Finset.mem_antidiagonal.1 hp, pow_add]
  ring

theorem w400624 (N : ℕ) (x : A) :
    w747391 N 0 (fun n ↦ if n = 0 then x else 0) fun _ ↦ algebraMap A ℂ x := by
  intro τ
  convert hasSum_ite_eq (0 : ℕ) (algebraMap A ℂ x) using 1
  · funext n
    split_ifs with hn <;> simp [hn]
  · simp

theorem w747391.add {N a : ℕ} {c d : ℕ → A} {f g : ℍ → ℂ}
    (hf : w747391 N a c f) (hg : w747391 N a d g) :
    w747391 N a (fun n ↦ c n + d n) fun τ ↦ f τ + g τ := fun τ ↦ by
  simpa [add_mul, mul_add] using (hf τ).add (hg τ)

theorem w747391.v305283 {N a : ℕ} {c : ℕ → A} {f : ℍ → ℂ}
    (hf : w747391 N a c f) (x : A) :
    w747391 N a (fun n ↦ x * c n) fun τ ↦ algebraMap A ℂ x * f τ := fun τ ↦ by
  simpa [mul_assoc, mul_left_comm] using (hf τ).mul_left (algebraMap A ℂ x)

theorem w747391.w583409 {N a : ℕ} {c : ℕ → A} {f : ℍ → ℂ}
    (hf : w747391 N a c f) (k : ℕ) :
    w747391 N (a + k) (fun n ↦ if k ≤ n then c (n - k) else 0) f := by
  intro τ
  rw [← hasSum_nat_add_iff' k]
  have h0 : ∑ i ∈ Finset.range k,
      algebraMap A ℂ (if k ≤ i then c (i - k) else 0) * qParam N τ ^ i = 0 :=
    Finset.sum_eq_zero fun i hi ↦ by simp [show ¬k ≤ i by simpa using hi]
  rw [h0, sub_zero]
  convert (hf τ).mul_left (qParam N τ ^ k) using 1
  · funext n
    simp only [le_add_iff_nonneg_left, zero_le, ite_true, Nat.add_sub_cancel, pow_add]
    ring
  · ring

theorem w747391.mul {N a b : ℕ} {c d : ℕ → A} {f g : ℍ → ℂ}
    (hf : w747391 N a c f) (hg : w747391 N b d g) :
    w747391 N (a + b) (fun n ↦ ∑ p ∈ Finset.antidiagonal n, c p.1 * d p.2)
      fun τ ↦ f τ * g τ := fun τ ↦ by
  convert w358625 (hf τ) (hg τ) using 1
  · funext n
    simp only [map_sum, map_mul]
  · ring

theorem w747391.v761678 {ι : Type*} (I : Ideal A) {N b : ℕ} {F : ι → ℍ → ℂ}
    {c : ι → ℕ → A} (s : Finset ι) (hc : ∀ i ∈ s, ∀ n, c i n ∈ I)
    (hF : ∀ i ∈ s, w747391 N b (c i) (F i)) :
    ∃ e : ℕ → A, (∀ n, e n ∈ I ^ s.card) ∧
      w747391 N (s.card * b) e fun τ ↦ ∏ i ∈ s, F i τ := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨fun n ↦ if n = 0 then 1 else 0, fun n ↦ by simp, ?_⟩
    simpa using w400624 N (1 : A)
  | insert i s hi ih =>
    obtain ⟨e, he, hs⟩ := ih (fun j hj ↦ hc j (Finset.mem_insert_of_mem hj))
      (fun j hj ↦ hF j (Finset.mem_insert_of_mem hj))
    refine ⟨fun n ↦ ∑ p ∈ Finset.antidiagonal n, c i p.1 * e p.2, fun n ↦ ?_, ?_⟩
    · rw [Finset.card_insert_of_notMem hi, pow_succ']
      exact Ideal.sum_mem _ fun p _ ↦
        Ideal.mul_mem_mul (hc i (Finset.mem_insert_self i s) p.1) (he p.2)
    · have h := (hF i (Finset.mem_insert_self i s)).mul hs
      rw [Finset.card_insert_of_notMem hi, Nat.succ_mul, add_comm]
      simpa [Finset.prod_insert hi] using h

theorem w038153.v058612 {N a b : ℕ} {c d : ℕ → A} {f g : ℍ → ℂ}
    (hf : w747391 N a c f) (hg : w747391 N b d g) :
    w038153 N a b (fun m n ↦ c m * d n) fun τ σ ↦ f τ * g σ := by
  intro τ σ
  set F : ℕ → ℂ := fun m ↦ algebraMap A ℂ (c m) * qParam N τ ^ m with hF
  set G : ℕ → ℂ := fun n ↦ algebraMap A ℂ (d n) * qParam N σ ^ n with hG
  have hF' : HasSum F (qParam N τ ^ a * f τ) := hf τ
  have hG' : HasSum G (qParam N σ ^ b * g σ) := hg σ
  have hs : Summable fun z : ℕ × ℕ ↦ F z.1 * G z.2 :=
    summable_mul_of_summable_norm (summable_norm_iff.2 hF'.summable)
      (summable_norm_iff.2 hG'.summable)
  have h := hF'.mul hG' hs
  rw [show qParam N τ ^ a * qParam N σ ^ b * (f τ * g σ) =
    (qParam N τ ^ a * f τ) * (qParam N σ ^ b * g σ) by ring]
  convert h using 2 with z
  simp only [hF, hG, map_mul]
  ring

end ModularForm
