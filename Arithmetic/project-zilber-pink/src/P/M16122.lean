import P.M38878

open scoped BigOperators
noncomputable section
namespace w439130.E.w735106
open w357961 MvPolynomial

section
variable {ι κ φ : Type} [Fintype ι] [Fintype κ] [Fintype φ]

theorem w212920 {s k Q : ℕ} {J : ℝ} {z : ι → ℤ} {ρ : κ → MvPolynomial ι ℤ}
    {u : ℕ → φ → MvPolynomial ι ℤ} {g : ℕ → φ → ℕ} {τ : ι → ℝ} {γ : ℕ → ℝ} (w513829 : 0 < J)
    (h : w949381.w776062 s k Q J z ρ u g τ γ) (l : ι) : 0 ≤ τ l ∧ τ l ≤ 1 / 4 := by
  obtain ⟨h1, h2⟩ := h.1 l
  have h0 : 0 ≤ v023688 (z l) := Real.log_nonneg (le_max_left _ _)
  exact ⟨by nlinarith, h2⟩

theorem w403585 {s k Q : ℕ} {J : ℝ} {z : ι → ℤ} {ρ : κ → MvPolynomial ι ℤ}
    {u : ℕ → φ → MvPolynomial ι ℤ} {g : ℕ → φ → ℕ} {τ : ι → ℝ} {γ : ℕ → ℝ} (w513829 : 0 < J)
    (hφ : Fintype.card φ ≤ k) (h : w949381.w776062 s k Q J z ρ u g τ γ) {j : ℕ} (hj : j < s) :
    0 ≤ γ j ∧ γ j ≤ (k : ℝ) ^ 2 / 4 := by
  obtain ⟨hf, -, w528902, hγ⟩ := h.2.2 j hj
  refine ⟨w528902, ?_⟩
  have w220495 : ∀ f, (g j f : ℝ) * (v023688 (eval z (u j f)) / J) ≤ (k : ℝ) * (1 / 4) := by
    intro f
    obtain ⟨-, hg, -, hl⟩ := hf f
    have h0 : 0 ≤ v023688 (eval z (u j f)) := Real.log_nonneg (le_max_left _ _)
    have hx : v023688 (eval z (u j f)) / J ≤ 1 / 4 := by
      rw [div_le_iff₀ w513829]
      linarith
    exact mul_le_mul (by exact_mod_cast hg) hx (div_nonneg h0 w513829.le) (Nat.cast_nonneg k)
  have hsum : ∑ f, (g j f : ℝ) * (v023688 (eval z (u j f)) / J) ≤
      (Fintype.card φ : ℝ) * ((k : ℝ) * (1 / 4)) := by
    calc _ ≤ ∑ _f : φ, (k : ℝ) * (1 / 4) := Finset.sum_le_sum fun f _ => w220495 f
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hcard : (Fintype.card φ : ℝ) * ((k : ℝ) * (1 / 4)) ≤ (k : ℝ) * ((k : ℝ) * (1 / 4)) :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast hφ) (by positivity)
  have w578897 : (0 : ℝ) ≤ 1 / (k : ℝ) := by positivity
  nlinarith

end

theorem w971543 (n k : ℕ) : (w582906 n k : ℝ) = 4 * ((n : ℝ) + 1) * (k : ℝ) ^ 2 := by
  unfold w582906
  push_cast
  ring

theorem w503343 {n k : ℕ} {x : ℝ} (hx : x ≤ (k : ℝ) ^ 2 / 4) :
    ⌈(w582906 n k : ℝ) * x⌉₊ ≤ (n + 1) * k ^ 4 := by
  apply Nat.ceil_le.2
  rw [w971543]
  push_cast
  have hpos : (0 : ℝ) ≤ 4 * ((n : ℝ) + 1) * (k : ℝ) ^ 2 := by positivity
  nlinarith [mul_le_mul_of_nonneg_left hx hpos]

theorem w445783 {n k : ℕ} {γ : ℕ → ℝ} {i : ℕ} (hk : 1 ≤ k) (hn : n ≤ k)
    (hγ : γ i ≤ (k : ℝ) ^ 2 / 4) : w665140 n k γ i ≤ 3 * k ^ 5 := by
  have hc := w503343 (n := n) hγ
  have a1 : (n + 1) * k ^ 4 ≤ 2 * k ^ 5 := by
    calc (n + 1) * k ^ 4 ≤ (2 * k) * k ^ 4 := Nat.mul_le_mul (by omega) le_rfl
      _ = 2 * k ^ 5 := by ring
  have a2 : n * k ≤ k ^ 5 := by
    calc n * k ≤ k * k := Nat.mul_le_mul hn le_rfl
      _ = k ^ 2 := by ring
      _ ≤ k ^ 5 := Nat.pow_le_pow_right (by omega) (by norm_num)
  unfold w665140
  linarith

theorem w148096 {n k : ℕ} {γ : ℕ → ℝ} {i : ℕ} (hk : 1 ≤ k) (hn : n ≤ k) (w528902 : 0 ≤ γ i)
    (hγ : γ i ≤ (k : ℝ) ^ 2 / 4) : w029735 n k * (w665140 n k γ i : ℝ) ≤ w451514 k γ i := by
  have hK : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hK0 : (k : ℝ) ≠ 0 := by positivity
  have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
  have w221876 : (0 : ℝ) < (w582906 n k : ℝ) := by rw [w971543]; positivity
  have hr0 : (0 : ℝ) ≤ (w582906 n k : ℝ) * γ i := mul_nonneg w221876.le w528902
  have hD1 : (w665140 n k γ i : ℝ) ≤ (w582906 n k : ℝ) * γ i + ((n : ℝ) + 1) * (k : ℝ) := by
    unfold w665140
    push_cast
    have := Nat.ceil_lt_add_one hr0
    nlinarith
  have w750152 : (w665140 n k γ i : ℝ) ≤ 3 * (k : ℝ) ^ 5 := by
    exact_mod_cast w445783 hk hn hγ
  have hA : 1 / (w582906 n k : ℝ) * (w665140 n k γ i : ℝ) ≤ γ i + 1 / (4 * (k : ℝ)) := by
    calc 1 / (w582906 n k : ℝ) * (w665140 n k γ i : ℝ)
        ≤ 1 / (w582906 n k : ℝ) * ((w582906 n k : ℝ) * γ i + ((n : ℝ) + 1) * (k : ℝ)) :=
          mul_le_mul_of_nonneg_left hD1 (by positivity)
      _ = γ i + 1 / (4 * (k : ℝ)) := by
          rw [w971543]
          field_simp
  have hB : w455204 k * (w665140 n k γ i : ℝ) ≤ 1 / (4 * (k : ℝ)) := by
    have hη : (0 : ℝ) ≤ w455204 k := by unfold w455204; positivity
    calc w455204 k * (w665140 n k γ i : ℝ) ≤ w455204 k * (3 * (k : ℝ) ^ 5) := mul_le_mul_of_nonneg_left w750152 hη
      _ = 3 / 40 * (1 / (k : ℝ)) := by
          unfold w455204
          field_simp
      _ ≤ 1 / 4 * (1 / (k : ℝ)) := mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
      _ = 1 / (4 * (k : ℝ)) := by ring
  have key : (1 / (w582906 n k : ℝ) + w455204 k) * (w665140 n k γ i : ℝ) ≤ γ i + 1 / (2 * (k : ℝ)) := by
    have h2 : 1 / (2 * (k : ℝ)) = 1 / (4 * (k : ℝ)) + 1 / (4 * (k : ℝ)) := by ring
    rw [add_mul, h2]
    linarith
  have hS : (0 : ℝ) < (w885182 k : ℝ) := by unfold w885182; push_cast; positivity
  unfold w029735 w451514
  rw [← sub_nonneg]
  have e : (γ i + 1 / (2 * (k : ℝ))) / (w885182 k : ℝ) - (1 / (w582906 n k : ℝ) + w455204 k) / (w885182 k : ℝ) * (w665140 n k γ i : ℝ) =
      (γ i + 1 / (2 * (k : ℝ)) - (1 / (w582906 n k : ℝ) + w455204 k) * (w665140 n k γ i : ℝ)) / (w885182 k : ℝ) := by ring
  rw [e]
  exact div_nonneg (by linarith) hS.le

theorem w157391 : w798395 := by
  intro ι κ φ _ _ _ n s k hφ hn hnk w993658 J z ρ u g τ γ w513829 h
  have hk : 1 ≤ k := by omega
  have w532320 : 0 < k := by omega
  refine ⟨fun l => ?_, fun i hi => ?_, ?_⟩
  · obtain ⟨h0, h4⟩ := w212920 w513829 h l
    have hr0 : (0 : ℝ) ≤ (w582906 n k : ℝ) * τ l := mul_nonneg (Nat.cast_nonneg _) h0
    refine ⟨h0, (Nat.ceil_lt_add_one hr0).le, ?_⟩
    unfold w927159
    apply Nat.ceil_le.2
    rw [w971543]
    push_cast
    have hpos : (0 : ℝ) ≤ 4 * ((n : ℝ) + 1) * (k : ℝ) ^ 2 := by positivity
    nlinarith [mul_le_mul_of_nonneg_left h4 hpos]
  · obtain ⟨w528902, hγ⟩ := w403585 w513829 hφ h hi
    refine ⟨w528902, hγ, ?_, ?_, w148096 hk hnk w528902 hγ⟩
    · unfold w665140
      push_cast
      linarith [Nat.le_ceil ((w582906 n k : ℝ) * γ i)]
    · have hc := w503343 (n := n) hγ
      have a1 : (n + 1) * k ^ 4 ≤ (n + 1) * k ^ 5 :=
        Nat.mul_le_mul le_rfl (Nat.pow_le_pow_right w532320 (by norm_num))
      have a2 : n * k ≤ (n + 1) * k ^ 5 := by
        apply Nat.mul_le_mul (by omega)
        calc k = k ^ 1 := (pow_one k).symm
          _ ≤ k ^ 5 := Nat.pow_le_pow_right w532320 (by norm_num)
      have e : w438915 n k = 12 * ((n + 1) * k ^ 5) := by unfold w438915 w582906; ring
      rw [e]
      unfold w665140
      linarith
  · have w747348 : (n + 1) * k ^ 5 ≤ 2 * k ^ 6 := by
      calc (n + 1) * k ^ 5 ≤ (2 * k) * k ^ 5 := Nat.mul_le_mul (by omega) le_rfl
        _ = 2 * k ^ 6 := by ring
    have w583709 : k ^ 6 ≤ k ^ 8 := Nat.pow_le_pow_right w532320 (by norm_num)
    have w462446 : k ≤ k ^ 8 := by
      calc k = k ^ 1 := (pow_one k).symm
        _ ≤ k ^ 8 := Nat.pow_le_pow_right w532320 (by norm_num)
    have e : w438915 n k = 12 * ((n + 1) * k ^ 5) := by unfold w438915 w582906; ring
    rw [e]
    unfold w093005
    linarith

end w439130.E.w735106
