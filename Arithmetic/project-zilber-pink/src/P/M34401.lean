import P.M77963
import P.M93026

set_option autoImplicit false
set_option synthInstance.maxSize 150150
set_option synthInstance.maxHeartbeats 400000
noncomputable section
namespace w399838.w276988
open w581521 w581521.w063846 K K.P Filter Matrix
open w964983 (w379299 v376252)

theorem w942733 {R : ℕ} (j : ℕ) : A 1 (A j R) = A (j + 1) R := by
  unfold A; rw [← Function.iterate_add_apply, Nat.add_comm]

theorem w422740 {F : ℕ → ℕ} (cn : w964983.w731612) (g : w265480 F) : w731612 (w733626 F) := by
  intro D R b h l
  have := w126738.w975141 v783589.w175094 h.1
  have : w387423 (w975141 h.1) D 0 := ⟨h⟩
  obtain ⟨-, -, -, -, C, c, hC, hg⟩ := cn D
  have B : w524132 (A 200 R) := (w975141 h.1).w774495 200
  have w053395 : A 1 (A 200 R) ≤ b := (w942733 200).trans_le ((w283641 g R (j := 201) (i := 0) (k := 99)).trans (w298627 g l))
  have d1 : w580425 (A 200 R) fun u : ℝ => (∀ y ∈ D.X, ‖y‖ * v376252 D y ≤ u ∧ ‖D.co D.y₀ y‖ ≤ u) ∧
      ∀ g, w379299 D g → ∀ i j, |g i j| ≤ u * (1 + ‖g *ᵥ D.y₀‖) ∧ |g⁻¹ i j| ≤ u * (1 + ‖g *ᵥ D.y₀‖) := w402775 (w975141 h.1) 200
  have d2 : w580425 (A 200 R) fun p : ℝ × ℝ => ∀ y ∈ D.X, ‖y‖ ≤ p.1 → 1 ≤ p.2 * v376252 D y := w402775 (w975141 h.1) 200
  have e1 : ∀ᶠ u in atTop, (∀ y ∈ D.X, ‖y‖ * v376252 D y ≤ u ∧ ‖D.co D.y₀ y‖ ≤ u) ∧
      ∀ g, w379299 D g → ∀ i j, |g i j| ≤ u * (1 + ‖g *ᵥ D.y₀‖) ∧ |g⁻¹ i j| ≤ u * (1 + ‖g *ᵥ D.y₀‖) := by
    filter_upwards [eventually_ge_atTop C] with u hu
    refine ⟨fun y hy => ⟨(hC y hy).2.2.1.trans hu, (hC y hy).2.2.2.2.trans hu⟩, fun g' hg' i j => ?_⟩
    have p : (0 : ℝ) ≤ 1 + ‖g' *ᵥ D.y₀‖ := by positivity
    exact ⟨(hg g' hg' i j).1.trans (mul_le_mul_of_nonneg_right hu p), (hg g' hg' i j).2.trans (mul_le_mul_of_nonneg_right hu p)⟩
  have e2 : ∀ t : ℝ, ∀ᶠ u in atTop, ∀ y ∈ D.X, ‖y‖ ≤ t → 1 ≤ u * v376252 D y := by
    intro t
    filter_upwards [eventually_ge_atTop (max C 1 * (1 + t) ^ c)] with u hu y hy w500833
    obtain ⟨w586492, -, -, h1, -⟩ := hC y hy
    have q : (1 + ‖y‖) ^ c ≤ (1 + t) ^ c := pow_le_pow_left₀ (by positivity) (by linarith) c
    have q' : (0 : ℝ) ≤ (1 + ‖y‖) ^ c := by positivity
    calc (1 : ℝ) ≤ C * (1 + ‖y‖) ^ c * v376252 D y := h1
      _ ≤ max C 1 * (1 + ‖y‖) ^ c * v376252 D y := by gcongr; exact le_max_left _ _
      _ ≤ max C 1 * (1 + t) ^ c * v376252 D y := by gcongr
      _ ≤ u * v376252 D y := by gcongr
  have r1 := w765904 B d1 e1 w053395 (u := (b : ℝ))
  refine ⟨fun y hy => ⟨(r1.1 y hy).1, ?_, (r1.1 y hy).2⟩, r1.2⟩
  exact w258362 B d2 e2 (fun _ _ _ _ tt s y hy w500833 => s y hy (w500833.trans tt)) w053395 (norm_nonneg y) le_rfl y hy le_rfl

end w399838.w276988
