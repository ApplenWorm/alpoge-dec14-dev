import P.M45007
import P.M48334
import P.M69394

noncomputable section
namespace w439130.v819083
open NumberField Height MvPolynomial Module w439130.V w439130.w906888 w439130.w906888.w487073
open w439130.V.w618655 (w536890)
open w351061 (w719260)

private theorem w585629 (h x : ℕ) : x ≤ w719260 h x := by
  induction h with
  | zero => exact le_rfl
  | succ h ih => exact ih.trans (Nat.lt_two_pow_self).le

private theorem w911662 (E : ℕ → ℕ) (hQ : w842224 E) {g n B : ℕ} (hn : n ≤ g) (w839725 : g + 2 ≤ B)
    (w374189 : E ((g + 2) ^ 2) ≤ B) (F : Type) [Field F] [NumberField F] (hT₀ : 0 ≤ v088870 (E ((g + 2) ^ 2)) F)
    (hB : 2 * Real.log (n + 1) + 2 * v088870 (E ((g + 2) ^ 2)) F ≤ v088870 B F) (x : Fin n → F) :
    w536890 B x ∨ logHeight (Fin.cons 1 x : Fin (n + 1) → F) ≤ (1 + 1 / (g + 1) : ℝ) *
      (∑ᶠ (w : FinitePlace F) (_ : w (1 + ∑ i, x i) ≠ 1 ∨ ∃ i, w (x i) ≠ 1), w874488.w370835 w) +
      finrank ℚ F * v088870 B F := by
  by_cases hz : ∃ k, w487288.w982453 x k = 0
  · left
    obtain ⟨k, hk⟩ := hz
    cases k with
    | none =>
      refine ⟨1 + ∑ i, X i, w487288.w091847 id, w487288.w004384 (by omega) id, ?_⟩
      simpa [w487288.w982453] using hk
    | some i =>
      exact ⟨X i, X_ne_zero i, w487288.w721313 (by omega) i, by simpa [w487288.w982453] using hk⟩
  push Not at hz
  have hQ' := hQ ((g + 2) ^ 2) (Fin n) Empty (Option (Fin n)) (fun e => e.elim)
    (fun k => k.elim (1 + ∑ i, X (Sum.inl i)) fun i => X (Sum.inl i)) (fun _ => 1)
    (by simp; nlinarith) (fun e => e.elim)
    (fun k => by
      cases k with
      | none => exact ⟨w487288.w004384 (by nlinarith) _, w487288.w002415 _⟩
      | some i => exact ⟨w487288.w721313 (by nlinarith) _, w487288.w002415 _⟩)
    F (Sum.elim x fun e => e.elim) (fun s => Sum.elim (fun t => if s = t then 1 else 0) fun e => e.elim)
    (w487288.w982453 x) w487288.w768310
    ⟨fun e => e.elim, by rw [Matrix.det_isEmpty]; exact one_ne_zero, fun s t => rfl, fun s e => e.elim⟩
    (fun k => by cases k <;> simp [w487288.w982453])
    (fun s k => by
      cases k with
      | none => simp [w487288.w768310, Fintype.sum_sum_type, pderiv_X, Pi.single_apply, Finset.filter_eq']
      | some i => simp [w487288.w768310, pderiv_X, Pi.single_apply])
  rcases hQ' with hE | w264725
  · left
    obtain ⟨H, w152520, w954584, w708344⟩ := hE
    exact ⟨H, w152520, w487288.w586498 w954584 (by omega), w708344⟩
  right
  obtain ⟨a, b, ha, hb, w800715⟩ := w487288.w205434 x hz
  have w974735 := w264725 a b ha hb
  simp only [Fintype.sum_sum_type, Sum.elim_inl, Finset.univ_eq_empty, Finset.sum_empty, add_zero] at w974735
  set Y := logHeight (Fin.cons 1 x : Fin (n + 1) → F)
  set N := ∑ᶠ (w : FinitePlace F) (_ : w (1 + ∑ i, x i) ≠ 1 ∨ ∃ i, w (x i) ≠ 1), w874488.w370835 w
  set d := finrank ℚ F
  set T₀ := v088870 (E ((g + 2) ^ 2)) F
  set T := v088870 B F
  have hY : 0 ≤ Y := logHeight_nonneg _
  have hN : 0 ≤ N := finsum_nonneg fun w => finsum_nonneg fun _ => w487288.w735406 w
  have hS1 : ∑ i, logHeight₁ (x i) ≤ n * Y := by
    simpa using Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => w487288.w590674 x i
  have hc := w487288.w527919 x
  set α : ℝ := 1 / ((((g + 2) ^ 2 : ℕ) : ℝ) + 1) with w283081
  have hα0 : 0 ≤ α := one_div_nonneg.2 (by positivity)
  have w470264 : α * n ≤ 1 / (g + 2) := by
    have hng : (n : ℝ) * (g + 2) ≤ (((g + 2) ^ 2 : ℕ) : ℝ) + 1 := by
      have : n * (g + 2) ≤ (g + 2) ^ 2 + 1 := by nlinarith
      exact_mod_cast this
    rw [w283081, one_div_mul_eq_div, div_le_div_iff₀ (by positivity) (by positivity)]
    linarith
  have w054423 : α * ∑ i, logHeight₁ (x i) ≤ 1 / (g + 2) * Y :=
    (mul_le_mul_of_nonneg_left hS1 hα0).trans (by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right w470264 hY)
  have w823810 : 0 ≤ Real.log (n + 1) := Real.log_nonneg (by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)])
  set K : ℝ := d * Real.log (n + 1) + d * T₀ with w423438
  have hK0 : 0 ≤ K := by positivity
  have w657856 : Y - 1 / (g + 2) * Y ≤ N + K := by
    have := hc
    linarith
  have w594193 : Y ≤ (1 + 1 / (g + 1 : ℝ)) * (N + K) := by
    have w759487 : Y = (1 + 1 / (g + 1 : ℝ)) * (Y - 1 / (g + 2) * Y) := by
      field_simp
      ring
    rw [w759487]
    exact mul_le_mul_of_nonneg_left w657856 (by positivity)
  have h2 : (1 + 1 / (g + 1 : ℝ)) * K ≤ d * T := by
    have hg1 : 1 / (g + 1 : ℝ) ≤ 1 := by
      rw [div_le_one (by positivity)]
      linarith [(Nat.cast_nonneg g : (0 : ℝ) ≤ g)]
    calc (1 + 1 / (g + 1 : ℝ)) * K ≤ 2 * K := mul_le_mul_of_nonneg_right (by linarith) hK0
      _ = d * (2 * Real.log (n + 1) + 2 * T₀) := by rw [w423438]; ring
      _ ≤ d * T := mul_le_mul_of_nonneg_left hB (Nat.cast_nonneg d)
  nlinarith

theorem w635857 : w010373 := by
  intro hS w960047 hF g n hn F _ _ x
  beta_reduce
  have w098009 := w487288.w241617 g
  have w839725 : g + 2 ≤ w719260 3 (10 ^ 26 * (g + 1) ^ 30) := by
    refine le_trans ?_ (w585629 3 _)
    calc g + 2 ≤ 1 * (g + 1) ^ 30 + 1 * (g + 1) ^ 30 := by
          have := Nat.le_self_pow (by norm_num : 30 ≠ 0) (g + 1); omega
      _ ≤ 10 ^ 26 * (g + 1) ^ 30 := by rw [← add_mul]; exact Nat.mul_le_mul_right _ (by norm_num)
  have hT₀ : 0 ≤ v088870 (w719260 3 (10 ^ 15 * (((g + 2) ^ 2 + 1) ^ 3 + 1) ^ 5) + 1) F := by
    obtain ⟨-, h⟩ := hS F
    obtain ⟨h1, h2, -⟩ := h (w719260 3 (10 ^ 15 * (((g + 2) ^ 2 + 1) ^ 3 + 1) ^ 5) + 1)
    rw [h2]
    exact mul_nonneg (Nat.cast_nonneg _) (by linarith)
  exact w911662 (fun g => w719260 3 (10 ^ 15 * ((g + 1) ^ 3 + 1) ^ 5) + 1) (w960047 hS _ hF) hn w839725
    (by omega) F hT₀ (w487288.w021873 hS hn F) x

end w439130.v819083
