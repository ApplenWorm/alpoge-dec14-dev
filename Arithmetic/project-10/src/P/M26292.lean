module

public import P.M49231

@[expose] public section

namespace w387988.w007212

open Finset

private theorem w130327 {g : ℕ → ℝ} (h₀ : g 0 = 0) (N : ℕ) :
    ∑ n ∈ range (N + 1), g n = ∑ n ∈ Icc 1 N, g n := by
  rw [range_eq_Ico, sum_eq_sum_Ico_succ_bot N.succ_pos, h₀, zero_add]
  rfl

private theorem w030363 {c : ℕ → ℝ} {M : ℝ} (hc₀ : c 0 = 0)
    (w954715 : ∀ N : ℕ, ∑ n ∈ Icc 1 N, |c n| * (n : ℝ) ^ ((1 : ℝ) / 36) ≤ M) :
    Summable (fun n : ℕ => |c n| * (n : ℝ) ^ ((1 : ℝ) / 36)) ∧
      ∑' n : ℕ, |c n| * (n : ℝ) ^ ((1 : ℝ) / 36) ≤ M := by
  have w201631 (n : ℕ) : 0 ≤ |c n| * (n : ℝ) ^ ((1 : ℝ) / 36) := by positivity
  have hrange (N : ℕ) : ∑ n ∈ range N, |c n| * (n : ℝ) ^ ((1 : ℝ) / 36) ≤ M := by
    calc _ ≤ ∑ n ∈ range (N + 1), |c n| * (n : ℝ) ^ ((1 : ℝ) / 36) :=
          sum_le_sum_of_subset_of_nonneg (range_subset_range.2 N.le_succ) fun n _ _ =>
            w201631 n
      _ = ∑ n ∈ Icc 1 N, |c n| * (n : ℝ) ^ ((1 : ℝ) / 36) :=
          w130327 (by simp [hc₀]) N
      _ ≤ M := w954715 N
  exact ⟨summable_of_sum_range_le w201631 hrange, Real.tsum_le_of_sum_range_le w201631 hrange⟩

private theorem w573838 {c : ℕ → ℝ} {M : ℝ} (hc₀ : c 0 = 0)
    (w954715 : ∀ N : ℕ, ∑ n ∈ Icc 1 N, |c n| * (n : ℝ) ^ ((1 : ℝ) / 36) ≤ M) :
    Summable fun n => |c n| := by
  refine (w030363 hc₀ w954715).1.of_nonneg_of_le (fun _ => abs_nonneg _) fun n => ?_
  rcases n.eq_zero_or_pos with rfl | hn
  · simp [hc₀]
  · exact le_mul_of_one_le_right (abs_nonneg _)
      (Real.one_le_rpow (Nat.one_le_cast.2 hn) (by norm_num))

private theorem w123873 {c : ℕ → ℝ} {M : ℝ} (hc₀ : c 0 = 0)
    (w954715 : ∀ N : ℕ, ∑ n ∈ Icc 1 N, |c n| * (n : ℝ) ^ ((1 : ℝ) / 36) ≤ M) {Y : ℝ}
    (hY : 1 ≤ Y) :
    |∑ n ∈ Icc 1 ⌊Y⌋₊, c n - ∑' n, c n| ≤ M * Y ^ (-(1 : ℝ) / 36) := by
  obtain ⟨hg, w998494⟩ := w030363 hc₀ w954715
  have habs := w573838 hc₀ w954715
  have w896554 : 0 < Y := one_pos.trans_le hY
  set N := ⌊Y⌋₊
  set g : ℕ → ℝ := fun n => |c n| * (n : ℝ) ^ ((1 : ℝ) / 36)
  rw [← w130327 hc₀, ← habs.of_abs.sum_add_tsum_nat_add (N + 1),
    sub_add_cancel_left, abs_neg]
  have htail (k : ℕ) : |c (k + (N + 1))| ≤ g (k + (N + 1)) * Y ^ (-(1 : ℝ) / 36) := by
    have hlt : Y < ((k + (N + 1) : ℕ) : ℝ) := by
      push_cast
      linarith [Nat.lt_floor_add_one Y, (k.cast_nonneg : (0 : ℝ) ≤ k)]
    have w462571 : Y ^ ((1 : ℝ) / 36) ≤ ((k + (N + 1) : ℕ) : ℝ) ^ ((1 : ℝ) / 36) :=
      Real.rpow_le_rpow w896554.le hlt.le (by norm_num)
    rw [neg_div, Real.rpow_neg w896554.le, mul_assoc]
    refine le_mul_of_one_le_right (abs_nonneg _) ?_
    rwa [← div_eq_mul_inv, one_le_div (by positivity)]
  have w361502 : Summable fun k => |c (k + (N + 1))| := (summable_nat_add_iff _).2 habs
  have w021824 : Summable fun k => g (k + (N + 1)) := (summable_nat_add_iff _).2 hg
  calc |∑' k, c (k + (N + 1))| ≤ ∑' k, |c (k + (N + 1))| := by
        simpa only [Real.norm_eq_abs] using
          norm_tsum_le_tsum_norm (f := fun k => c (k + (N + 1))) w361502
      _ ≤ ∑' k, g (k + (N + 1)) * Y ^ (-(1 : ℝ) / 36) :=
        Summable.tsum_le_tsum htail w361502 (w021824.mul_right _)
      _ = (∑' k, g (k + (N + 1))) * Y ^ (-(1 : ℝ) / 36) := tsum_mul_right
      _ ≤ M * Y ^ (-(1 : ℝ) / 36) := by
        gcongr
        calc ∑' k, g (k + (N + 1)) ≤ ∑' n, g n := by
              rw [← hg.sum_add_tsum_nat_add (N + 1)]
              exact le_add_of_nonneg_left (sum_nonneg fun n _ => by positivity)
          _ ≤ M := w998494

theorem w344695 : w805489 := by
  intro hmul w954715 w123776 w398131 f hf
  obtain ⟨hc₀, hc₁, w735892⟩ := hmul f hf
  have habs := w573838 hc₀ (w954715 f hf)
  have hlocal (p : Nat.Primes) : ∑' e, w571709 f (p ^ e) = w009727 f p := by
    unfold w009727
    split_ifs with hp
    · have h23 : (p : ℕ) = 2 ∨ (p : ℕ) = 3 := by
        have h₂ := p.2.two_le
        have h₄ : (p : ℕ) ≠ 4 := fun h => absurd (h ▸ p.2) (by norm_num)
        omega
      exact (w398131 f p h23).1.tsum_eq
    · exact (w123776 f p p.2 (not_lt.1 hp)).1.tsum_eq
  have w728137 : HasProd (fun p : Nat.Primes => w009727 f p) (∑' n, w571709 f n) := by
    simpa only [hlocal] using EulerProduct.eulerProduct_hasProd hc₁
      (fun {m n} h => w735892 m n h) (by simpa only [Real.norm_eq_abs] using habs) hc₀
  refine ⟨w728137.multipliable, fun Y hY => ?_⟩
  rw [w728137.tprod_eq]
  exact w123873 hc₀ (w954715 f hf) hY

end w387988.w007212
