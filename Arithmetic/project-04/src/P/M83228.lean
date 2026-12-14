module
public import P.M50496

@[expose] public section

namespace w387988.w875162.w947916

open Real Module NumberField Height

namespace w132590

theorem w646548 {K ι : Type} [Field K] [Finite ι] {f : K → ℝ} (hf : f 1 = 1) {x : ι → K}
    {B : ℝ} (hB : 1 ≤ B) (hx : ∀ i, f (x i) ≤ B) :
    ⨆ i : Option ι, f ((fun i : Option ι => i.elim 1 x) i) ≤ B :=
  ciSup_le fun i => by cases i with
    | none => simpa [hf] using hB
    | some i => exact hx i

theorem w914538 {K ι : Type} [Field K] [Finite ι] {f : K → ℝ} (hf : f 1 = 1) (x : ι → K) :
    1 ≤ ⨆ i : Option ι, f ((fun i : Option ι => i.elim 1 x) i) :=
  le_ciSup_of_le (Set.finite_range _).bddAbove none (by simp [hf])

variable {K : Type} [Field K] [NumberField K]

theorem v481994 (v : FinitePlace K) {N : ℕ} (hN : 1 ≤ N) : 0 < v (N : K) ∧ v (N : K) ≤ 1 :=
  ⟨FinitePlace.pos_iff.mpr (by exact_mod_cast (by omega : N ≠ 0)),
    IsNonarchimedean.apply_natCast_le_one (by simp) (by simp) (FinitePlace.add_le v)⟩

theorem w891590 {N : ℕ} (hN : 1 ≤ N) :
    ∏ᶠ v : FinitePlace K, v (N : K) = ((N : ℝ) ^ finrank ℚ K)⁻¹ := by
  have h := prod_abs_eq_one (K := K) (x := (N : K)) (by exact_mod_cast (by omega : N ≠ 0))
  simp only [InfinitePlace.map_natCast, Finset.prod_pow_eq_pow_sum, InfinitePlace.sum_mult_eq] at h
  exact eq_inv_of_mul_eq_one_left (by rw [mul_comm]; exact h)

theorem w496821 {N : ℕ} (hN : 1 ≤ N) (c : K) :
    Function.HasFiniteMulSupport fun v : FinitePlace K => (v (N : K))⁻¹ ^ 3 * max 1 (v c) ^ 2 := by
  have h₁ : Function.HasFiniteMulSupport fun v : FinitePlace K => v (N : K) :=
    FinitePlace.hasFiniteMulSupport (by exact_mod_cast (by omega : N ≠ 0))
  have h₂ : Function.HasFiniteMulSupport fun v : FinitePlace K => max 1 (v c) := by
    by_cases hc : c = 0
    · simpa [hc] using Function.hasFiniteMulSupport_one
    · exact Function.hasFiniteMulSupport_one.max (FinitePlace.hasFiniteMulSupport hc)
  exact (h₁.inv.pow 3).mul (h₂.pow 2)

theorem w578016 {N : ℕ} (hN : 1 ≤ N) (c : K) :
    ∏ᶠ v : FinitePlace K, (v (N : K))⁻¹ ^ 3 * max 1 (v c) ^ 2 =
      (N : ℝ) ^ (3 * finrank ℚ K) * (∏ᶠ v : FinitePlace K, max (v c) 1) ^ 2 := by
  have hN' : (N : K) ≠ 0 := by exact_mod_cast (by omega : N ≠ 0)
  have h₁ : Function.HasFiniteMulSupport fun v : FinitePlace K => v (N : K) :=
    FinitePlace.hasFiniteMulSupport hN'
  have h₂ : Function.HasFiniteMulSupport fun v : FinitePlace K => max (v c) 1 := by
    by_cases hc : c = 0
    · simpa [hc] using Function.hasFiniteMulSupport_one
    · exact (FinitePlace.hasFiniteMulSupport hc).max Function.hasFiniteMulSupport_one
  have h₃ : Function.HasFiniteMulSupport fun v : FinitePlace K => (v (N : K))⁻¹ := h₁.inv
  have h₄ : Function.HasFiniteMulSupport fun v : FinitePlace K => (v (N : K))⁻¹ ^ 3 := h₃.pow 3
  have h₅ : Function.HasFiniteMulSupport fun v : FinitePlace K => max (v c) 1 ^ 2 := h₂.pow 2
  simp_rw [max_comm (1 : ℝ)]
  rw [finprod_mul_distrib h₄ h₅, ← finprod_pow h₃, ← finprod_pow h₂, finprod_inv_distrib,
    w891590 hN, inv_inv, pow_mul']

theorem w643720 (c : K) (N C : ℝ) :
    ∏ v : InfinitePlace K, (C * N ^ 3 * max 1 (v c) ^ 2) ^ v.mult =
      (C * N ^ 3) ^ finrank ℚ K * (∏ v : InfinitePlace K, max (v c) 1 ^ v.mult) ^ 2 := by
  rw [← InfinitePlace.sum_mult_eq, ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_pow,
    ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun v _ => by rw [max_comm]; ring

end w132590

open w132590 in
theorem w372102 : w132590 := by
  intro K _ _ ι _ x c N C hN hC hinf hfin
  set y : Option ι → K := fun i => i.elim 1 x with hy
  have hy0 : y ≠ 0 := fun h => one_ne_zero (congrFun h none)
  have w271105 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hI : ∏ v : InfinitePlace K, (⨆ i, v (y i)) ^ v.mult ≤
      ∏ v : InfinitePlace K, (C * N ^ 3 * max 1 (v c) ^ 2) ^ v.mult :=
    Finset.prod_le_prod₀ (fun v _ => pow_nonneg (zero_le_one.trans (w914538 (map_one v) x)) _)
      fun v _ => pow_le_pow_left₀ (zero_le_one.trans (w914538 (map_one v) x))
        (w646548 (map_one v) (one_le_mul_of_one_le_of_one_le
          (one_le_mul_of_one_le_of_one_le hC (one_le_pow₀ w271105)) (one_le_pow₀ (le_max_left _ _)))
          (hinf v)) _
  have hbound : ∀ v : FinitePlace K, (⨆ i, v (y i)) ≤ (v (N : K))⁻¹ ^ 3 * max 1 (v c) ^ 2 :=
    fun v => w646548 (map_one v) (one_le_mul_of_one_le_of_one_le
      (one_le_pow₀ ((one_le_inv₀ (v481994 v hN).1).mpr (v481994 v hN).2))
      (one_le_pow₀ (le_max_left _ _))) (hfin v)
  have hF : ∏ᶠ v : FinitePlace K, (⨆ i, v (y i)) ≤
      ∏ᶠ v : FinitePlace K, (v (N : K))⁻¹ ^ 3 * max 1 (v c) ^ 2 :=
    finprod_le_finprod₀ ((w496821 hN c).subset fun v w573381 hg =>
        w573381 (le_antisymm (hg ▸ hbound v) (w914538 (map_one v) x)))
      (fun v => zero_le_one.trans (w914538 (map_one v) x)) (w496821 hN c)
      hbound
  have hM : mulHeight y ≤ C ^ finrank ℚ K * (N : ℝ) ^ (6 * finrank ℚ K) * mulHeight₁ c ^ 2 := by
    rw [NumberField.mulHeight_eq hy0, NumberField.mulHeight₁_eq]
    refine (mul_le_mul hI hF (finprod_nonneg fun v => zero_le_one.trans
      (w914538 (map_one v) x)) (Finset.prod_nonneg fun v _ => by positivity)).trans_eq ?_
    rw [w643720, w578016 hN]
    ring
  have w819175 : 0 < C := zero_lt_one.trans_le hC
  have w595136 : (0 : ℝ) < N := zero_lt_one.trans_le w271105
  calc logHeight y = log (mulHeight y) := rfl
    _ ≤ log (C ^ finrank ℚ K * (N : ℝ) ^ (6 * finrank ℚ K) * mulHeight₁ c ^ 2) :=
      log_le_log (mulHeight_pos y) hM
    _ = finrank ℚ K * (log C + 6 * log N) + 2 * logHeight₁ c := by
      rw [log_mul (by positivity) (by positivity), log_mul (by positivity) (by positivity),
        log_pow, log_pow, log_pow, logHeight₁_eq_log_mulHeight₁]
      push_cast
      ring

end w387988.w875162.w947916
