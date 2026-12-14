module
public import P.M91051
public import P.M23763
public import P.M24649

@[expose] public section

noncomputable section

namespace w439130.w611278

open Matrix Complex

variable {g : ℕ}

theorem w946792 {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : w137641 τ) (a : Fin g → ℝ)
    (z : Fin g → ℂ) : ∃ α β : Fin g → Fin 2,
      w909634 0 τ (fun j => a j + ((α j : ℕ) : ℝ) / 2) (fun j => z j + ((β j : ℕ) : ℂ) / 2) ≠ 0 := by
  by_contra hcon
  simp only [not_exists, not_not] at hcon
  set b : Fin g → ℝ := fun j => 2 * a j with hb
  have w728137 : ∀ w : Fin g → ℂ,
      w909634 0 τ b (fun j => 2 * z j - 3 * w j) * w909634 0 τ 0 w ^ 3 = 0 := by
    intro w
    have hR := w973765 hτ ![b, 0, 0, 0] ![fun j => 2 * z j - 3 * w j, w, w, w]
    have w579418 : ∀ α β : Fin g → Fin 2,
        w247581 0 τ (w682693 ![b, 0, 0, 0] α)
          (w030128 ![fun j => 2 * z j - 3 * w j, w, w, w] β) = 0 := by
      intro α β
      refine Finset.prod_eq_zero (Finset.mem_univ 0) ?_
      have h1 : w682693 ![b, 0, 0, 0] α 0 = fun j => a j + ((α j : ℕ) : ℝ) / 2 := by
        funext j
        simp [w682693, w770130, Fin.sum_univ_four, hb]
      have h2 : w030128 ![fun j => 2 * z j - 3 * w j, w, w, w] β 0 =
          fun j => z j + ((β j : ℕ) : ℂ) / 2 := by
        funext j
        simp [w030128, w770130, Fin.sum_univ_four]
        ring
      simp only [Pi.zero_apply]
      rw [h1, h2]
      exact hcon α β
    simp only [w579418, mul_zero, Finset.sum_const_zero] at hR
    rw [w247581, Fin.prod_univ_four] at hR
    rw [← hR]
    change _ = w909634 0 τ b (fun j => 2 * z j - 3 * w j) * w909634 0 τ 0 w *
      w909634 0 τ 0 w * w909634 0 τ 0 w
    ring
  obtain ⟨w₁, hw₁⟩ := w257676 hτ
  set zp : Fin g → ℂ := w₁ - τ *ᵥ fun j => (b j : ℂ) with w042980
  have w575438 : w909634 0 τ b zp ≠ 0 := by
    have h := w396181 hτ.1 0 b zp
    rw [zero_add, w042980, sub_add_cancel] at h
    rw [w042980, h]
    exact mul_ne_zero (Complex.exp_ne_zero _) hw₁
  set w₀ : Fin g → ℂ := fun j => (2 * z j - zp j) / 3 with hw₀
  set u : Fin g → ℂ := w₁ - w₀ with hu
  set v : Fin g → ℂ := fun j => -3 * u j with w573381
  have w379370 : ∀ t : ℂ, (fun j => 2 * z j - 3 * (w₀ + t • u) j) = zp + t • v := by
    intro t
    funext j
    simp only [hw₀, w573381, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have hf : AnalyticOnNhd ℂ (fun t : ℂ => w909634 0 τ b (zp + t • v)) Set.univ :=
    analyticOnNhd_univ_iff_differentiable.mpr fun t =>
      (w411228 0 hτ b zp v t).differentiableAt
  have hh : AnalyticOnNhd ℂ (fun t : ℂ => w909634 0 τ 0 (w₀ + t • u) ^ 3) Set.univ :=
    analyticOnNhd_univ_iff_differentiable.mpr fun t =>
      ((w411228 0 hτ 0 w₀ u t).differentiableAt).pow 3
  have hfh : ∀ t ∈ (Set.univ : Set ℂ),
      w909634 0 τ b (zp + t • v) * w909634 0 τ 0 (w₀ + t • u) ^ 3 = 0 := by
    intro t _
    rw [← w379370 t]
    exact w728137 _
  rcases hf.eq_zero_or_eq_zero_of_mul_eq_zero hh hfh isPreconnected_univ with h | h
  · have h0 := h 0 (Set.mem_univ _)
    rw [zero_smul, add_zero] at h0
    exact w575438 h0
  · have h1 := h 1 (Set.mem_univ _)
    rw [one_smul, hu, add_sub_cancel] at h1
    exact hw₁ (pow_eq_zero_iff (by norm_num) |>.mp h1)

theorem w138380 {M : ℕ} (hM : 0 < M) (h4 : 4 ∣ M) {τ : Matrix (Fin g) (Fin g) ℂ}
    (hτ : w137641 τ) : ∃ σ : w935068 g 2 → w935068 g M,
      w778806 σ ∧ w941579 M τ σ ≠ 0 := by
  obtain ⟨N, rfl⟩ := h4
  have hN : 0 < N := by omega
  have hex : ∀ s : w935068 g 2, ∃ α β : Fin g → Fin 2,
      w909634 0 τ (fun j => ((s.1 j : ℕ) : ℝ) / 4 + ((α j : ℕ) : ℝ) / 2)
        (fun j => ((s.2 j : ℕ) : ℂ) / 4 + ((β j : ℕ) : ℂ) / 2) ≠ 0 :=
    fun s => w946792 hτ (fun j => ((s.1 j : ℕ) : ℝ) / 4)
      (fun j => ((s.2 j : ℕ) : ℂ) / 4)
  choose α β hαβ using hex
  have hlt : ∀ x y : Fin 2, (x : ℕ) * N + (y : ℕ) * (2 * N) < 4 * N := by
    intro x y
    have hx : (x : ℕ) ≤ 1 := by omega
    have hy : (y : ℕ) ≤ 1 := by omega
    nlinarith
  have w245098 : ∀ x y : Fin 2, ((x : ℕ) * N + (y : ℕ) * (2 * N)) % (4 * N / 2) = (x : ℕ) * (4 * N / 4) := by
    intro x y
    have hx : (x : ℕ) ≤ 1 := by omega
    rw [show 4 * N / 2 = 2 * N by omega, show 4 * N / 4 = N by omega, Nat.add_mul_mod_self_right]
    exact Nat.mod_eq_of_lt (by nlinarith)
  have w751008 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have w415848 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  refine ⟨fun s => (fun j => ⟨(s.1 j : ℕ) * N + (α s j : ℕ) * (2 * N), hlt _ _⟩,
    fun j => ⟨(s.2 j : ℕ) * N + (β s j : ℕ) * (2 * N), hlt _ _⟩), fun s j => ⟨w245098 _ _, w245098 _ _⟩, ?_⟩
  rw [w941579, Finset.prod_ne_zero_iff]
  intro s _
  rw [w667951, w639509, w970752]
  convert hαβ s using 2
  · funext j
    push_cast
    field_simp
    ring
  · funext j
    simp only [Pi.zero_apply, zero_add]
    push_cast
    field_simp
    ring

end w439130.w611278
