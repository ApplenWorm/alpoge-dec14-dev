module
public import P.M14444
public import P.M26652

@[expose] public section

namespace w387988

open UpperHalfPlane Matrix Real Function.Periodic
open scoped MatrixGroups Manifold

variable {p : ℕ} [Fact p.Prime] {t : ZMod p} {N₀ m₀ : ℕ} {c : w708722 p}
  {F : w892617 p → w892617 p → ℍ → ℂ} {ψ : w892617 p}

private def w261636 (c : ℕ → ℤ) (a b : ℕ) : ℤ :=
  if a = 0 ∧ b = 0 then 1 else if a ≠ 0 ∧ b ≠ 0 then -c (a + b) else 0

private def w253747 (c : ℕ → ℤ) : MvPowerSeries (Fin 2) ℤ :=
  fun e => w261636 c (e 0) (e 1)

private lemma w468368 (c : ℕ → ℤ) (e : Fin 2 →₀ ℕ) :
    MvPowerSeries.coeff e (w253747 c) = w261636 c (e 0) (e 1) := rfl

private lemma w018975 (q₁ q₂ : ℂ) (m : ℕ) :
    (∑ x ∈ Finset.HasAntidiagonal.antidiagonal m, q₁ ^ x.1 * q₂ ^ x.2) * (q₂ - q₁) =
      q₂ ^ (m + 1) - q₁ ^ (m + 1) := by
  have h := geom_sum₂_mul q₁ q₂ (m + 1)
  simp only [Nat.add_sub_cancel] at h
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => q₁ ^ i * q₂ ^ j),
    Nat.succ_eq_add_one]
  linear_combination -h

private lemma w651665 {c : ℕ → ℤ} {s M : ℝ} (hs0 : 0 ≤ s) (hs1 : s < 1)
    (hM : ∀ n, |(c n : ℝ)| * s ^ n ≤ M) {q₁ q₂ : ℂ} (h₁ : ‖q₁‖ ≤ s ^ 2) (h₂ : ‖q₂‖ ≤ s ^ 2) :
    Summable fun x : ℕ × ℕ => -(c (x.1 + x.2 + 2) : ℂ) * q₁ ^ (x.1 + 1) * q₂ ^ (x.2 + 1) := by
  have w646646 : 0 ≤ M := le_trans (by positivity) (hM 0)
  have hg : Summable fun n : ℕ => s ^ n := summable_geometric_of_lt_one hs0 hs1
  have w728137 : Summable fun x : ℕ × ℕ => M * s * s ^ x.1 * (s * s ^ x.2) :=
    Summable.mul_of_nonneg (f := fun a => M * s * s ^ a) (g := fun b => s * s ^ b)
      (hg.mul_left (M * s)) (hg.mul_left s) (fun a => by positivity) (fun b => by positivity)
  refine Summable.of_norm (Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun x => ?_) w728137)
  obtain ⟨a, b⟩ := x
  simp only [norm_mul, norm_neg, norm_pow, Complex.norm_intCast]
  calc |(c (a + b + 2) : ℝ)| * ‖q₁‖ ^ (a + 1) * ‖q₂‖ ^ (b + 1)
      ≤ |(c (a + b + 2) : ℝ)| * (s ^ 2) ^ (a + 1) * (s ^ 2) ^ (b + 1) := by gcongr
    _ = |(c (a + b + 2) : ℝ)| * s ^ (a + b + 2) * (s * s ^ a) * (s * s ^ b) := by ring
    _ ≤ M * (s * s ^ a) * (s * s ^ b) := by gcongr; exact hM _
    _ = M * s * s ^ a * (s * s ^ b) := by ring

theorem w198423 :
    ∃ u : MvPowerSeries (Fin 2) ℤ, MvPowerSeries.constantCoeff u = 1 ∧ ∀ τ₁ τ₂ : ℍ, ∃ v : ℂ,
      HasSum (fun e : Fin 2 →₀ ℕ => ((MvPowerSeries.coeff e u : ℤ) : ℂ) * qParam 1 τ₁ ^ e 0 *
        qParam 1 τ₂ ^ e 1) v ∧
      qParam 1 τ₁ * qParam 1 τ₂ * (w949631 τ₁ - w949631 τ₂) = (qParam 1 τ₂ - qParam 1 τ₁) * v := by
  obtain ⟨c, hc0, hc1, hc⟩ := ModularForm.w054570
  refine ⟨w253747 c, ?_, fun τ₁ τ₂ => ?_⟩
  · rw [← MvPowerSeries.coeff_zero_eq_constantCoeff_apply, w468368]
    simp [w261636]
  set y : ℝ := min τ₁.im τ₂.im / 2 with hy
  have hy0 : 0 < y := by
    have := lt_min τ₁.im_pos τ₂.im_pos
    rw [hy]; positivity
  set τ' : ℍ := UpperHalfPlane.mk (Complex.I * y) (by simpa using hy0) with hτ'
  have w671367 : (τ' : ℂ).im = y := by simp [hτ']
  obtain ⟨M, hM⟩ := ((hc τ').summable.tendsto_atTop_zero.norm).bddAbove_range
  set s : ℝ := ‖qParam 1 (τ' : ℂ)‖ with hs
  have hMs : ∀ n, |(c n : ℝ)| * s ^ n ≤ M := fun n => by
    have := hM ⟨n, rfl⟩
    simpa [norm_mul, norm_pow, Complex.norm_intCast] using this
  have hs0 : 0 ≤ s := norm_nonneg _
  have hs1 : s < 1 := norm_qParam_lt_one one_pos τ'.im_pos
  have hbound : ∀ τ : ℍ, min τ₁.im τ₂.im ≤ τ.im → ‖qParam 1 (τ : ℂ)‖ ≤ s ^ 2 := by
    intro τ hτ
    rw [hs, norm_qParam, norm_qParam, w671367, ← Real.exp_nat_mul, div_one, div_one]
    refine Real.exp_le_exp.mpr ?_
    simp only [UpperHalfPlane.coe_im]
    rw [hy]
    push_cast
    nlinarith [mul_le_mul_of_nonneg_left hτ Real.pi_pos.le]
  have h₁ := hbound τ₁ (min_le_left _ _)
  have h₂ := hbound τ₂ (min_le_right _ _)
  have hj : ∀ τ, w949631 τ = ModularForm.w695924 τ := fun τ => rfl
  rw [hj, hj]
  have hc₁ := hc τ₁
  have hc₂ := hc τ₂
  generalize qParam 1 (τ₁ : ℂ) = q₁ at h₁ hc₁ ⊢
  generalize qParam 1 (τ₂ : ℂ) = q₂ at h₂ hc₂ ⊢
  obtain ⟨K, w423438⟩ : ∃ K : ℕ × ℕ → ℂ,
      ∀ x, K x = -(c (x.1 + x.2 + 2) : ℂ) * q₁ ^ (x.1 + 1) * q₂ ^ (x.2 + 1) := ⟨_, fun _ => rfl⟩
  have hKs : Summable K := by
    simpa only [← w423438] using w651665 hs0 hs1 hMs h₁ h₂
  set w := ∑' x, K x with hw
  have hK : HasSum K w := hKs.hasSum
  refine ⟨1 + w, ?_, ?_⟩
  ·
    obtain ⟨H, w736681⟩ : ∃ H : ℕ × ℕ → ℂ, ∀ x, H x =
        if x.1 ≠ 0 ∧ x.2 ≠ 0 then -(c (x.1 + x.2) : ℂ) * q₁ ^ x.1 * q₂ ^ x.2 else 0 :=
      ⟨_, fun _ => rfl⟩
    have hH : HasSum H w := by
      have hinj : Function.Injective fun x : ℕ × ℕ => (x.1 + 1, x.2 + 1) := by
        intro x x' h
        simp only [Prod.mk.injEq, Nat.add_right_cancel_iff] at h
        exact Prod.ext h.1 h.2
      refine (hinj.hasSum_iff fun x hx => ?_).mp ?_
      · obtain ⟨a, b⟩ := x
        rw [w736681]
        split_ifs with hab
        · exact absurd ⟨(a - 1, b - 1), Prod.ext (by dsimp only; omega) (by dsimp only; omega)⟩ hx
        · rfl
      · convert hK using 1
        funext x
        obtain ⟨a, b⟩ := x
        have hab : a + 1 + (b + 1) = a + b + 2 := by omega
        simp [w736681, w423438, hab]
    refine (Equiv.hasSum_iff (finTwoArrowEquiv' ℕ).symm).mp ?_
    convert (hasSum_ite_eq ((0 : ℕ), (0 : ℕ)) (1 : ℂ)).add hH using 1
    funext x
    obtain ⟨a, b⟩ := x
    rcases a with _ | a <;> rcases b with _ | b <;>
      simp [w468368, w261636, w736681]
  ·
    have w423081 : ∀ m, ∑ x ∈ Finset.HasAntidiagonal.antidiagonal m, (q₂ - q₁) * K x =
        q₂ * ((c (m + 2) : ℂ) * q₁ ^ (m + 2)) - q₁ * ((c (m + 2) : ℂ) * q₂ ^ (m + 2)) := by
      intro m
      have h : ∑ x ∈ Finset.HasAntidiagonal.antidiagonal m, (q₂ - q₁) * K x =
          -(c (m + 2) : ℂ) * q₁ * q₂ *
          ((∑ x ∈ Finset.HasAntidiagonal.antidiagonal m, q₁ ^ x.1 * q₂ ^ x.2) * (q₂ - q₁)) := by
        rw [Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun x hx => ?_
        rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
        rw [w423438, hx]
        ring
      rw [h, w018975]
      ring
    have hB : HasSum (fun m => ∑ x ∈ Finset.HasAntidiagonal.antidiagonal m, (q₂ - q₁) * K x)
        ((q₂ - q₁) * w) := by
      have h1 := (Finset.HasAntidiagonal.sigmaAntidiagonalEquivProd (A := ℕ)).hasSum_iff.mpr
        (hK.mul_left (q₂ - q₁))
      exact h1.sigma fun m =>
        Finset.hasSum (Finset.HasAntidiagonal.antidiagonal m) (fun x => (q₂ - q₁) * K x)
    simp only [w423081] at hB
    have hA := (hasSum_nat_add_iff' 2).mpr ((hc₁.mul_left q₂).sub (hc₂.mul_left q₁))
    have he := hA.unique hB
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, hc0, hc1] at he
    push_cast at he
    linear_combination he

end w387988
