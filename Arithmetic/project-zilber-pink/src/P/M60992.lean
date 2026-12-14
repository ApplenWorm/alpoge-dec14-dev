module
public import P.M88502
public import P.M82896
public import P.M97998
public import P.M42796
public import P.M56492

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

noncomputable section
open scoped NNReal
namespace w883580.Field.v690086
open w357961 w357961.w080701 w903466 w904492 w883580.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem w729544 (w : w178017 L) {Γ : Type} {Z : w131897 → Γ} (w512847 : Loc Z) {σ t : ℝ} (hσ : 1 ≤ σ)
    (hH : w357961.w080701.H Z ≤ σ ^ 2) (ht : 1 ≤ t) {R₀ : ℕ}
    (hR₀ : t * 20 * σ * (1 + Real.log (σ * t)) + 3 ≤ R₀) :
    ∃ y : w.W.M.F, w.w152852 y ∧ w327685 y R₀ ∧ w.v319926 y ≤ w.w809109 * (t * σ + t + 1) ∧
      dist y (t.toNNReal • w851296 w.W Z) ≤ 3 ∧
      (∀ p : v921748 L, dist (w.w420401 p y) (t.toNNReal • w851296 (w.A.res p.1.P) Z) ≤ 3) ∧
      ∀ P ∈ w.w467740, dist (w.v040221 P y) (t.toNNReal • w851296 (w.A.res P) Z) ≤ 3 := by
  have w846707 : (0 : ℝ) < t := by linarith
  have hδ : (0 : ℝ) < 1 / t := by positivity
  have hδ₁ : 1 / t ≤ 1 := by rw [div_le_one w846707]; exact ht
  obtain ⟨y₀, hy₀, hd₀, -⟩ := w254753 w w512847 hσ hδ hδ₁ hH
  obtain ⟨z, N, hf, hN, w729679, -, hD, w441784⟩ := w746688 w hy₀ ht
  have w463900 : σ / (1 / t) = σ * t := by field_simp
  rw [w463900] at w729679
  have w751008 : N ≤ R₀ := by
    have : (N : ℝ) ≤ R₀ := by nlinarith
    exact_mod_cast this
  have w654578 : (t.toNNReal : ℝ) = t := Real.coe_toNNReal _ w846707.le
  have w313712 : t * (1 / t) = 1 := by field_simp
  have w916902 : (0 : ℝ) ≤ w.w809109 := le_trans (Nat.cast_nonneg _) w.w949725.w242273
  have w082701 : dist (t.toNNReal • y₀) (t.toNNReal • w851296 w.W Z) ≤ 1 := by
    rw [w903466.v039638, w654578]
    calc t * dist y₀ (w851296 w.W Z) ≤ t * (1 / t) := mul_le_mul_of_nonneg_left hd₀ w846707.le
      _ = 1 := w313712
  have w286148 : ∀ p : v921748 L, dist (w.w420401 p z) (t.toNNReal • w851296 (w.A.res p.1.P) Z) ≤ 3 := by
    intro p
    have h1 : dist (w.w420401 p z) (w.w420401 p (t.toNNReal • y₀)) ≤ 2 :=
      (w883580.Field.v166225.w586893 w.tov166225 p z (t.toNNReal • y₀)).trans w441784
    have hF : w.w420401 p (w851296 w.W Z) = w851296 (w.A.res p.1.P) Z :=
      w883580.Field.v166225.w576876 w.tov166225 p _ (w437213 w512847)
    have h2 : dist (w.w420401 p (t.toNNReal • y₀)) (t.toNNReal • w851296 (w.A.res p.1.P) Z) ≤ 1 := by
      have hs : w.w420401 p (t.toNNReal • y₀) = t.toNNReal • w.w420401 p y₀ := w507421.w817772 _ _ _
      rw [hs, ← hF, w903466.v039638, w654578]
      calc t * dist (w.w420401 p y₀) (w.w420401 p (w851296 w.W Z)) ≤ t * (1 / t) :=
            mul_le_mul_of_nonneg_left ((w883580.Field.v166225.w586893 w.tov166225 p _ _).trans hd₀) w846707.le
        _ = 1 := w313712
    calc dist (w.w420401 p z) (t.toNNReal • w851296 (w.A.res p.1.P) Z)
          ≤ dist (w.w420401 p z) (w.w420401 p (t.toNNReal • y₀)) +
            dist (w.w420401 p (t.toNNReal • y₀)) (t.toNNReal • w851296 (w.A.res p.1.P) Z) := dist_triangle _ _ _
      _ ≤ 2 + 1 := add_le_add h1 h2
      _ = 3 := by norm_num
  refine ⟨z, hf, hN.mono w751008, ?_, ?_, w286148, fun P hP => ?_⟩
  · calc w.v319926 z ≤ t * (w.w809109 * (σ + 1)) := hD
      _ ≤ w.w809109 * (t * σ + t + 1) := by nlinarith
  · calc dist z (t.toNNReal • w851296 w.W Z)
          ≤ dist z (t.toNNReal • y₀) + dist (t.toNNReal • y₀) (t.toNNReal • w851296 w.W Z) :=
            dist_triangle _ _ _
      _ ≤ 2 + 1 := add_le_add w441784 w082701
      _ = 3 := by norm_num
  · rw [w178017.w374367 w hP]
    exact w286148 (w.w526876 P hP)

end w883580.Field.v690086
