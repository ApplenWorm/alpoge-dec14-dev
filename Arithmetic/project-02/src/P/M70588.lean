module
public import P.M12791

@[expose] public section

noncomputable section
namespace w439130.V.w214750.v131027
open w351061
open w439130.V.w564828 (w440787)

private lemma w469965 (q : ℚ) : ht q = Real.log (max q.num.natAbs q.den : ℕ) := by
  rw [w351061.ht, Module.finrank_self, Nat.cast_one, div_one, Rat.logHeight₁_eq_log_max]

private lemma w281849 (y : ℚ) (h : ∀ q : Nat.Primes, padicNorm q y ≤ 1) :
    y.den = 1 := by
  by_contra w713276
  set p := y.den.minFac with w008784
  have hp : p.Prime := Nat.minFac_prime w713276
  have : Fact p.Prime := ⟨hp⟩
  have hpd : p ∣ y.den := Nat.minFac_dvd _
  have hy : y ≠ 0 := fun h0 => w713276 (by simp [h0])
  have hnum : ¬ (p : ℤ) ∣ y.num := by
    intro hdvd
    have h1 : p ∣ y.num.natAbs := Int.natCast_dvd.1 hdvd
    have h2 : p ∣ Nat.gcd y.num.natAbs y.den := Nat.dvd_gcd h1 hpd
    rw [y.reduced.gcd_eq_one] at h2
    exact hp.one_lt.ne' (Nat.dvd_one.1 h2)
  have w573381 : 1 ≤ padicValNat p y.den := one_le_padicValNat_of_dvd y.den_nz hpd
  have w107972 : padicValRat p y = - (padicValNat p y.den : ℤ) := by
    rw [padicValRat_def, padicValInt.eq_zero_of_not_dvd hnum, Nat.cast_zero, zero_sub]
  have hlt : 1 < padicNorm p y := by
    rw [padicNorm.eq_zpow_of_nonzero hy, w107972, neg_neg]
    exact one_lt_zpow₀ (by exact_mod_cast hp.one_lt) (by omega)
  exact absurd (h ⟨p, hp⟩) (not_le.2 hlt)

private lemma w844045 {τ : Type} [Fintype τ] [DecidableEq τ] (x : τ → ℚ) (t : τ) :
    x t * ((∏ s, (x s).den : ℕ) : ℚ) =
      (((x t).num * ∏ s ∈ Finset.univ.erase t, ((x s).den : ℤ) : ℤ) : ℚ) := by
  rw [← Finset.mul_prod_erase Finset.univ (fun s => (x s).den) (Finset.mem_univ t)]
  push_cast
  rw [← mul_assoc, Rat.mul_den_eq_num]

private lemma w418029 {τ : Type} [Fintype τ] [DecidableEq τ] (x : τ → ℚ) (t : τ) :
    |x t| * ((∏ s, (x s).den : ℕ) : ℚ) ≤ ((∏ s, max (x s).num.natAbs (x s).den : ℕ) : ℚ) := by
  have hD : (0 : ℚ) ≤ ((∏ s, (x s).den : ℕ) : ℚ) := Nat.cast_nonneg _
  rw [← abs_of_nonneg hD, ← abs_mul, w844045, ← Finset.mul_prod_erase Finset.univ
    (fun s => max (x s).num.natAbs (x s).den) (Finset.mem_univ t)]
  push_cast
  rw [abs_mul, Finset.abs_prod]
  refine mul_le_mul (le_max_of_le_left (by simp)) (Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _)
    fun s _ => le_max_of_le_right (by simp)) (Finset.prod_nonneg fun _ _ => abs_nonneg _) (by positivity)

theorem w138149 : w287332 := by
  intro τ _ r x θ Λ hΛ h
  classical
  set D : ℕ := ∏ s, (x s).den with w527052
  set P : ℕ := ∏ s, max (x s).num.natAbs (x s).den with w481624
  have w348293 : 0 < D := Finset.prod_pos fun s _ => (x s).den_pos
  have w758293 : D ≤ P := Finset.prod_le_prod fun s _ => le_max_right _ _
  have hP1 : 1 ≤ P := w348293.trans_le w758293
  have hint : (θ * D).den = 1 := by
    refine w281849 _ fun q => ?_
    have : Fact (q : ℕ).Prime := ⟨q.2⟩
    obtain ⟨l, c, hc, hθ⟩ := h (some q)
    rw [hθ, Finset.sum_mul]
    refine padicNorm.sum_le' (fun k _ => ?_) zero_le_one
    have w960916 : padicNorm q (c k) ≤ 1 := by
      have := hc k
      simp only [w440787, bound, Option.elim] at this
      exact_mod_cast this
    rw [mul_assoc, padicNorm.mul, w844045]
    calc _ ≤ 1 * 1 := mul_le_mul w960916 (padicNorm.of_int _) (padicNorm.nonneg _) zero_le_one
      _ = 1 := one_mul 1
  have hden : θ.den ≤ D := by
    have hθ : θ = Rat.divInt (θ * D).num D := by
      rw [Rat.divInt_eq_div, Rat.coe_int_num_of_den_eq_one hint]
      push_cast
      field_simp
    have := Rat.den_dvd (θ * D).num D
    rw [← hθ] at this
    exact Nat.le_of_dvd w348293 (by exact_mod_cast this)
  have hinf : |(θ : ℝ)| * D ≤ r * Real.exp Λ * P := by
    obtain ⟨l, c, hc, hθ⟩ := h none
    have hc' : ∀ k, |(c k : ℝ)| ≤ Real.exp Λ := fun k => by
      simpa only [w440787, bound, Option.elim] using hc k
    have hx : ∀ t, |(x t : ℝ)| * D ≤ P := fun t => by
      have := w418029 x t
      rw [← w527052, ← w481624] at this
      exact_mod_cast this
    rw [hθ]
    push_cast
    calc |∑ k, (c k : ℝ) * x (l k)| * D ≤ (∑ k, |(c k : ℝ) * x (l k)|) * D :=
          mul_le_mul_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _) (Nat.cast_nonneg _)
      _ = ∑ k, |(c k : ℝ)| * (|(x (l k) : ℝ)| * D) := by
          rw [Finset.sum_mul]
          exact Finset.sum_congr rfl fun k _ => by rw [abs_mul, mul_assoc]
      _ ≤ ∑ _k : Fin r, Real.exp Λ * P :=
          Finset.sum_le_sum fun k _ => mul_le_mul (hc' k) (hx (l k)) (by positivity) (Real.exp_pos _).le
      _ = r * Real.exp Λ * P := by simp [mul_assoc]
  have hnum : (θ.num.natAbs : ℝ) ≤ |(θ : ℝ)| * D := by
    have h1 : (θ.num.natAbs : ℝ) = |(θ : ℝ)| * θ.den := by
      have := congrArg (fun q : ℚ => ((|q| : ℚ) : ℝ)) (Rat.mul_den_eq_num θ)
      simp only [abs_mul, Nat.abs_cast] at this
      push_cast at this
      rw [Nat.cast_natAbs, Int.cast_abs, ← this]
    rw [h1]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast hden) (abs_nonneg _)
  have w354342 : 1 ≤ Real.exp Λ := Real.one_le_exp hΛ
  have hH : ((max θ.num.natAbs θ.den : ℕ) : ℝ) ≤ (r + 1) * Real.exp Λ * P := by
    have w895930 : (1 : ℝ) ≤ P := by exact_mod_cast hP1
    have hdr : (θ.den : ℝ) ≤ P := by exact_mod_cast hden.trans w758293
    rw [Nat.cast_max]
    refine max_le (hnum.trans (hinf.trans ?_)) (hdr.trans ?_)
    · nlinarith [Real.exp_pos Λ]
    · nlinarith [Real.exp_pos Λ]
  have w740734 : (0 : ℝ) < ((max θ.num.natAbs θ.den : ℕ) : ℝ) := by
    exact_mod_cast lt_max_of_lt_right θ.den_pos
  have w011886 : Real.log P = ∑ t, ht (x t) := by
    rw [w481624, Nat.cast_prod, Real.log_prod fun s _ => by
      exact_mod_cast (lt_max_of_lt_right (x s).den_pos).ne']
    exact Finset.sum_congr rfl fun s _ => (w469965 (x s)).symm
  have hr : Real.log (r + 1) ≤ r := by
    have := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < r + 1)
    linarith
  rw [w469965]
  calc Real.log ((max θ.num.natAbs θ.den : ℕ) : ℝ) ≤ Real.log ((r + 1) * Real.exp Λ * P) :=
        Real.log_le_log w740734 hH
    _ = Real.log (r + 1) + Λ + Real.log P := by
        rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
          Real.log_exp]
    _ ≤ Λ + r + ∑ t, ht (x t) := by rw [w011886]; linarith

theorem w228294 : w568404 := fun _ => w138149

end w439130.V.w214750.v131027
