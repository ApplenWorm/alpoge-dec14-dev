module

public import P.M64312
public import P.M76334
public import P.M96174

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

noncomputable section
open scoped NNReal
namespace w883580
open w357961 w357961.w080701 w903466 w904492

variable {A : v746865} {d : v622112 A}

theorem w729544 (hA : d.w339979 2000) {Γ : Type} {Z : w131897 → Γ} (w512847 : Loc Z) {σ t : ℝ} (hσ : 1 ≤ σ)
    (hH : w357961.w080701.H Z ≤ σ ^ 2) (ht : 1 ≤ t) {R₀ : ℕ}
    (hR₀ : t * 20 * σ * (1 + Real.log (σ * t)) + 3 ≤ R₀) :
    ∃ y : A.M.F, A.w152852 y ∧ w327685 y R₀ ∧ d.D y ≤ 2000 * (t * σ + t + 1) ∧
      dist y (t.toNNReal • w851296 A.tow058570 Z) ≤ 3 ∧
      ∀ P : Nat.Primes, dist (A.w420401 P y) (t.toNNReal • w851296 (A.res P) Z) ≤ 3 := by
  have w846707 : (0 : ℝ) < t := by linarith
  have hδ : (0 : ℝ) < 1 / t := by positivity
  have hδ₁ : 1 / t ≤ 1 := by rw [div_le_one w846707]; exact ht
  obtain ⟨y₀, hy₀, hd₀, hP₀⟩ := w254753 (A := A) hA w512847 hσ hδ hδ₁ hH
  obtain ⟨z, N, hf, hN, w729679, -, hD, w441784⟩ := w746688 hA hy₀ ht
  have w463900 : σ / (1 / t) = σ * t := by field_simp
  rw [w463900] at w729679
  have w751008 : N ≤ R₀ := by
    have : (N : ℝ) ≤ R₀ := by nlinarith
    exact_mod_cast this
  have w654578 : (t.toNNReal : ℝ) = t := Real.coe_toNNReal _ w846707.le
  have w313712 : t * (1 / t) = 1 := by field_simp
  have w082701 : dist (t.toNNReal • y₀) (t.toNNReal • w851296 A.tow058570 Z) ≤ 1 := by
    rw [w903466.v039638, w654578]
    calc t * dist y₀ (w851296 A.tow058570 Z) ≤ t * (1 / t) := mul_le_mul_of_nonneg_left hd₀ w846707.le
      _ = 1 := w313712
  refine ⟨z, hf, hN.mono w751008, ?_, ?_, fun P => ?_⟩
  · nlinarith
  · calc dist z (t.toNNReal • w851296 A.tow058570 Z)
          ≤ dist z (t.toNNReal • y₀) + dist (t.toNNReal • y₀) (t.toNNReal • w851296 A.tow058570 Z) :=
            dist_triangle _ _ _
      _ ≤ 2 + 1 := add_le_add w441784 w082701
      _ = 3 := by norm_num
  · have h1 : dist (A.w420401 P z) (A.w420401 P (t.toNNReal • y₀)) ≤ 2 := by
      have := (v746865.w586893 P).dist_le_mul z (t.toNNReal • y₀)
      simp only [NNReal.coe_one, one_mul] at this
      linarith
    have h2 : dist (A.w420401 P (t.toNNReal • y₀)) (t.toNNReal • w851296 (A.res P) Z) ≤ 1 := by
      rw [v746865.w817772, w903466.v039638, w654578]
      calc t * dist (A.w420401 P y₀) (w851296 (A.res P) Z) ≤ t * (1 / t) := mul_le_mul_of_nonneg_left (hP₀ P) w846707.le
        _ = 1 := w313712
    calc dist (A.w420401 P z) (t.toNNReal • w851296 (A.res P) Z)
          ≤ dist (A.w420401 P z) (A.w420401 P (t.toNNReal • y₀)) +
            dist (A.w420401 P (t.toNNReal • y₀)) (t.toNNReal • w851296 (A.res P) Z) := dist_triangle _ _ _
      _ ≤ 2 + 1 := add_le_add h1 h2
      _ = 3 := by norm_num

end w883580
