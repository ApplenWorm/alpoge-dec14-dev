import P.M69338

open scoped NNReal BigOperators
noncomputable section
namespace w403962.w089526
open w357961 w357961.w560388.w846893 MvPolynomial

variable {ι κ φ : Type} [Fintype φ] {n s k : ℕ}

private theorem w738242 {x : ℝ} (hx : x ≤ (k : ℝ) ^ 2 / 4) :
    ⌈(w283026 n k : ℝ) * x⌉₊ ≤ (n + 1) * k ^ 4 := by
  refine Nat.ceil_le.2 ?_
  calc (w283026 n k : ℝ) * x ≤ 4 * ((n : ℝ) + 1) * k ^ 2 * ((k : ℝ) ^ 2 / 4) := by
        unfold w283026; push_cast; gcongr
    _ = ((n + 1) * k ^ 4 : ℕ) := by push_cast; ring

private theorem w052207 (hk : 1 ≤ k) (hnk : n ≤ k) {γ : ℕ → ℝ} {i : ℕ} (w528902 : 0 ≤ γ i)
    (hγ : γ i ≤ (k : ℝ) ^ 2 / 4) :
    (w076313 n k γ i : ℝ) ≤ w283026 n k * γ i + (n + 1) * k ∧
      w076313 n k γ i ≤ 3 * k ^ 5 := by
  have hc := w738242 (n := n) hγ
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  constructor
  · unfold w076313
    push_cast
    linarith [Nat.ceil_lt_add_one (by positivity : 0 ≤ (w283026 n k : ℝ) * γ i)]
  · have h1 : (n + 1) * k ^ 4 ≤ 2 * k ^ 5 := by
      calc (n + 1) * k ^ 4 ≤ 2 * k * k ^ 4 := by gcongr; omega
        _ = 2 * k ^ 5 := by ring
    have h2 : n * k ≤ k ^ 5 := by
      calc n * k ≤ k ^ 2 := by rw [sq]; gcongr
        _ ≤ k ^ 5 := Nat.pow_le_pow_right hk (by norm_num)
    unfold w076313
    omega

theorem w820023 (hφ : Fintype.card φ ≤ k) (hn : 0 < n) (hnk : n ≤ k) {w993658 : ℕ} {J : ℝ}
    {z : ι → ℤ} {ρ : κ → MvPolynomial ι ℤ}
    {u : ℕ → φ → MvPolynomial ι ℤ} {g : ℕ → φ → ℕ} {τ : ι → ℝ} {γ : ℕ → ℝ}
    (w513829 : 0 < J) (hC : w439130.w949381.w776062 s k w993658 J z ρ u g τ γ) :
    (∀ l, 0 ≤ τ l ∧ (w445442 n k τ l : ℝ) ≤ w283026 n k * τ l + 1 ∧
      w445442 n k τ l ≤ (n + 1) * k ^ 2) ∧
    (∀ i < s, 0 ≤ γ i ∧ γ i ≤ (k : ℝ) ^ 2 / 4 ∧ (w283026 n k : ℝ) * γ i + n
      * k ≤ w076313 n k γ i ∧
      n * k + w076313 n k γ i ≤ w108639 n k ∧
      w534108 n k * w076313 n k γ i ≤ w172225 k γ i) ∧
    4 * w108639 n k + 2 * k ≤ w871630 k := by
  have hk : 1 ≤ k := hn.trans_le hnk
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hr : (w283026 n k : ℝ) = 4 * ((n : ℝ) + 1) * k ^ 2 := by
    unfold w283026; push_cast; ring
  have hE : w108639 n k = 12 * ((n + 1) * k ^ 5) := by unfold w108639 w283026; ring
  have w810295 : k ≤ k ^ 5 := by simpa using Nat.pow_le_pow_right hk (by norm_num : 1 ≤ 5)
  refine ⟨fun l => ?_, fun i hi => ?_, ?_⟩
  · obtain ⟨w147078, hτ⟩ := hC.1 l
    have w159769 : 0 ≤ w439130.v023688 (z l) := Real.log_nonneg (le_max_left _ _)
    have w551961 : 0 ≤ τ l := by nlinarith
    refine ⟨w551961, (Nat.ceil_lt_add_one (by positivity)).le, Nat.ceil_le.2 ?_⟩
    calc (w283026 n k : ℝ) * τ l ≤ 4 * ((n : ℝ) + 1) * k ^ 2 * (1 / 4) := by
          rw [hr]; gcongr
      _ = ((n + 1) * k ^ 2 : ℕ) := by push_cast; ring
  · obtain ⟨hf, -, w528902, hγ⟩ := hC.2.2 i hi
    have hsum : ∑ f, (g i f : ℝ) * (w439130.v023688 (eval z (u i f)) / J) ≤ ∑ _f : φ, (k : ℝ) * (1 / 4) :=
        by
      refine Finset.sum_le_sum fun f _ => ?_
      obtain ⟨-, hg, -, hl⟩ := hf f
      have w159769 : 0 ≤ w439130.v023688 (eval z (u i f)) := Real.log_nonneg (le_max_left _ _)
      refine mul_le_mul (by exact_mod_cast hg) ?_ (by positivity) (by positivity)
      rw [div_le_iff₀ w513829]
      linarith
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hsum
    have w369475 : γ i ≤ (k : ℝ) ^ 2 / 4 := by
      have := mul_le_mul_of_nonneg_right (show (Fintype.card φ : ℝ) ≤ k by exact_mod_cast hφ)
        (by positivity : (0 : ℝ) ≤ k * (1 / 4))
      have : 0 ≤ 1 / (k : ℝ) := by positivity
      nlinarith
    obtain ⟨hD1, w750152⟩ := w052207 hk hnk w528902 w369475
    refine ⟨w528902, w369475, ?_, ?_, ?_⟩
    · unfold w076313
      push_cast
      linarith [Nat.le_ceil ((w283026 n k : ℝ) * γ i)]
    · have hc := w738242 (n := n) w369475
      have h4 : k ^ 4 ≤ k ^ 5 := Nat.pow_le_pow_right hk (by norm_num)
      have h1 : (n + 1) * k ^ 4 ≤ (n + 1) * k ^ 5 := by gcongr
      have h2 : n * k ≤ (n + 1) * k ^ 5 := by gcongr; omega
      rw [hE]
      unfold w076313
      omega
    · have w453659 : (w076313 n k γ i : ℝ) ≤ 3 * (k : ℝ) ^ 5 := by exact_mod_cast w750152
      have hA : 1 / (w283026 n k : ℝ) * w076313 n k γ i ≤ γ         i + 1 / (4 * k) := by
        rw [one_div_mul_eq_div, div_le_iff₀ (by rw [hr]; positivity)]
        calc (w076313 n k γ i : ℝ) ≤ w283026 n k * γ i + (n         + 1) * k := hD1
          _ = (γ i + 1 / (4 * k)) * w283026 n k := by rw [hr]; field_simp
      have hB : w776732 k * w076313 n k γ i ≤ 1 / (4 * k) :=        by
        calc w776732 k * w076313 n k γ i ≤ 1 / (40 * (k : ℝ)        ^ 6) * (3 * k ^ 5) := by
              unfold w776732; gcongr
          _ = 3 / 40 * (1 / k) := by field_simp
          _ ≤ 1 / (4 * k) := by
            rw [mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
            nlinarith
      unfold w534108 w172225
      rw [div_mul_eq_mul_div, div_le_div_iff_of_pos_right (by unfold w330807; positivity),
        add_mul]
      have : 1 / (2 * (k : ℝ)) = 1 / (4 * k) + 1 / (4 * k) := by ring
      linarith
  · rw [hE]
    unfold w871630
    have h1 : (n + 1) * k ^ 5 ≤ 2 * k ^ 6 := by
      calc (n + 1) * k ^ 5 ≤ 2 * k * k ^ 5 := by gcongr; omega
        _ = 2 * k ^ 6 := by ring
    have h2 : k ^ 6 ≤ k ^ 8 := Nat.pow_le_pow_right hk (by norm_num)
    have h3 : k ≤ k ^ 8 := by simpa using Nat.pow_le_pow_right hk (by norm_num : 1 ≤ 8)
    omega

end w403962.w089526
