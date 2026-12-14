module
public import P.M33057
public import P.M64312

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace w883580.Field.v690086
open w357961 w357961.w080701 w903466 w883580.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

private theorem w142986 {σ δ : ℝ} (hσ : 1 ≤ σ) (hδ : 0 < δ) (hδ₁ : δ ≤ 1) :
    ∃ (a : ℝ) (k : ℕ), 0 < a ∧ 1 ≤ k ∧ a ^ 2 * (2 * k * σ ^ 2 / a ^ 2) ^ k ≤ (δ / 2) ^ 2 ∧
      a + 1 ≤ 20 * σ * (1 + Real.log (σ / δ)) := by
  obtain ⟨L, w546845⟩ : ∃ L, L = Real.log (σ / δ) := ⟨_, rfl⟩
  obtain ⟨k, w453312⟩ : ∃ k : ℕ, k = ⌈2 * L⌉₊ + 20 := ⟨_, rfl⟩
  obtain ⟨a, w437290⟩ : ∃ a : ℝ, a = Real.exp 1 * σ * Real.sqrt (2 * k) := ⟨_, rfl⟩
  refine ⟨a, k, ?_⟩
  rw [← w546845]
  have w732630 : 0 < σ := by linarith
  have w038255 : 1 ≤ σ / δ := by rw [le_div_iff₀ hδ]; linarith
  have w262360 : 0 ≤ L := w546845 ▸ Real.log_nonneg w038255
  have w242677 : Real.exp L = σ / δ := w546845 ▸ Real.exp_log (by positivity)
  have w578897 : 1 ≤ k := by omega
  have w394241 : 2 * L + 20 ≤ (k : ℝ) := by
    have := Nat.le_ceil (2 * L)
    rw [w453312]; push_cast; linarith
  have w545186 : (k : ℝ) ≤ 2 * L + 21 := by
    have := Nat.ceil_lt_add_one (by linarith : (0 : ℝ) ≤ 2 * L)
    rw [w453312]; push_cast; linarith
  have he0 : 0 < Real.exp 1 := Real.exp_pos 1
  have w532320 : (0 : ℝ) < k := by exact_mod_cast w578897
  have ha0 : 0 < a := by rw [w437290]; positivity
  have w158765 : a ^ 2 = Real.exp 1 ^ 2 * σ ^ 2 * (2 * k) := by
    rw [w437290, mul_pow, mul_pow, Real.sq_sqrt (by positivity)]
  refine ⟨ha0, w578897, ?_, ?_⟩
  · have hr : 2 * k * σ ^ 2 / a ^ 2 = (Real.exp 1 ^ 2)⁻¹ := by
      rw [w158765]; field_simp
    rw [hr, inv_pow, ← pow_mul]
    have hE : Real.exp 1 ^ (2 * k) = Real.exp (2 * k) := by
      rw [← Real.exp_nat_mul]; push_cast; ring_nf
    rw [hE, w158765]
    have w640264 : 2 * L + 1 ≤ (σ / δ) ^ 2 := by
      have := Real.add_one_le_exp (2 * L)
      rw [show 2 * L = L + L by ring, Real.exp_add, w242677] at this
      nlinarith
    have w666504 : (k : ℝ) ≤ 21 * (σ / δ) ^ 2 := by nlinarith
    have w832285 : (σ / δ) ^ 4 * Real.exp 40 ≤ Real.exp (2 * k) := by
      have h1 : Real.exp (4 * L + 40) ≤ Real.exp (2 * k) := Real.exp_le_exp.2 (by linarith)
      have h2 : Real.exp (4 * L + 40) = (σ / δ) ^ 4 * Real.exp 40 := by
        rw [Real.exp_add, show 4 * L = L + L + L + L by ring, Real.exp_add, Real.exp_add, Real.exp_add, w242677]
        ring
      linarith
    have w959454 : (168 : ℝ) ≤ Real.exp 38 := by
      have := Real.quadratic_le_exp_of_nonneg (show (0 : ℝ) ≤ 38 by norm_num)
      nlinarith
    have w560937 : 168 * Real.exp 1 ^ 2 ≤ Real.exp 40 := by
      have : Real.exp 40 = Real.exp 1 ^ 2 * Real.exp 38 := by
        rw [← Real.exp_nat_mul, ← Real.exp_add]; norm_num
      rw [this]; nlinarith [sq_nonneg (Real.exp 1)]
    have hpos : 0 < Real.exp (2 * (k : ℝ)) := Real.exp_pos _
    have w713722 : σ = δ * (σ / δ) := by field_simp
    rw [show Real.exp 1 ^ 2 * σ ^ 2 * (2 * (k : ℝ)) * (Real.exp (2 * k))⁻¹ =
      Real.exp 1 ^ 2 * σ ^ 2 * (2 * k) / Real.exp (2 * k) by ring, div_le_iff₀ hpos]
    set t := σ / δ with ht
    have w846707 : 0 < t := by positivity
    have w795788 : σ ^ 2 = δ ^ 2 * t ^ 2 := by rw [w713722]; ring
    rw [w795788]
    have w238992 : 0 ≤ Real.exp 1 ^ 2 := by positivity
    calc Real.exp 1 ^ 2 * (δ ^ 2 * t ^ 2) * (2 * k)
        ≤ Real.exp 1 ^ 2 * (δ ^ 2 * t ^ 2) * (2 * (21 * t ^ 2)) := by gcongr
      _ = δ ^ 2 * t ^ 4 * (168 * Real.exp 1 ^ 2) / 4 := by ring
      _ ≤ δ ^ 2 * t ^ 4 * Real.exp 40 / 4 := by gcongr
      _ = (δ / 2) ^ 2 * (t ^ 4 * Real.exp 40) := by ring
      _ ≤ (δ / 2) ^ 2 * Real.exp (2 * k) := by gcongr
  · have he : Real.exp 1 < 2.7182818286 := Real.exp_one_lt_d9
    have hsq : Real.sqrt (2 * k) ≤ (19 / Real.exp 1) * (1 + L) := by
      rw [Real.sqrt_le_left (by positivity)]
      rw [div_mul_eq_mul_div, div_pow, le_div_iff₀ (by positivity)]
      have w441559 : Real.exp 1 ^ 2 ≤ 7.39 := by nlinarith
      have h1 : 2 * (k : ℝ) * Real.exp 1 ^ 2 ≤ 2 * (2 * L + 21) * 7.39 := by gcongr
      nlinarith [sq_nonneg L]
    have : a ≤ 19 * σ * (1 + L) := by
      rw [w437290]
      calc Real.exp 1 * σ * Real.sqrt (2 * k) ≤ Real.exp 1 * σ * ((19 / Real.exp 1) * (1 + L)) := by gcongr
        _ = 19 * σ * (1 + L) := by field_simp
    have : 1 ≤ σ * (1 + L) := by nlinarith
    linarith


theorem w525120 (w : w178017 L) {x : w142571 v642603} (hx : x.v818032) {σ δ : ℝ} (hσ : 1 ≤ σ)
    (hδ : 0 < δ) (hδ₁ : δ ≤ 1) (hn : w225675 (w.W.F x) ≤ σ) :
    ∃ y, w.IsRat y (20 * σ * (1 + Real.log (σ / δ))) (w.w809109 * (σ + 1)) ∧ dist y (w.W.F x) ≤ δ ∧
      ∀ P ∈ w.w467740, dist (w.v040221 P y) ((w.A.res P).F x) ≤ δ := by
  obtain ⟨a, k, ha0, w578897, w005232, hra⟩ := w142986 hσ hδ hδ₁
  have w628739 : 0 ≤ w.w809109 := by have := w.w949725.hundred; linarith
  have hm : v296260 (w.W.M.Sub Unit) = 1 := w.W.mass
  have w850081 : (w.W.F x).v463997 = 0 := w521195.v463997 (w090610 hx)
  have w174466 : 0 < δ / 3 := by positivity
  set a' : ℝ≥0 := ⟨a, ha0.le⟩ with ha'
  have w113095 : (a' : ℝ) = a := rfl
  have w916769 : 0 < a' := by rw [← NNReal.coe_pos, w113095]; exact ha0
  obtain ⟨hfin, hD⟩ := w.w949725.w780036 x (δ / 3) 0 w174466 a' hx
  set z := ((w.W.F x).v189190 (δ / 3) 0 w174466).v311397 a' with hz
  have hR : w032032 z (a' : ℝ) := w199992 a' _
  have w775088 := w883580.Field.Ext.IsRat.w219048 hfin hR
  have w409173 : dist (w.W.F x) ((w.W.F x).v311397 a') ≤ δ / 2 := by
    have h := w523772.w386026 (w407632 hx) hn w916769 w578897
    rw [w113095] at h
    have h2 : dist (w.W.F x) ((w.W.F x).v311397 a') ^ 2 ≤ (δ / 2) ^ 2 := le_trans h w005232
    nlinarith [dist_nonneg (x := w.W.F x) (y := (w.W.F x).v311397 a')]
  have w764905 : dist ((w.W.F x).v189190 (δ / 3) 0 w174466) (w.W.F x) ≤ δ / 3 := by
    rw [dist_comm]
    have := w560912.w756577 (θ := 0) w174466 (w.W.F x)
    rwa [hm, Real.sqrt_one, mul_one] at this
  have hzx : dist z (w.W.F x) ≤ 5 * δ / 6 := by
    have h1 : dist z ((w.W.F x).v311397 a') ≤ δ / 3 := by
      have := (w560912.w743507 a').dist_le_mul ((w.W.F x).v189190 (δ / 3) 0 w174466) (w.W.F x)
      simp only [NNReal.coe_one, one_mul] at this
      exact this.trans w764905
    have h2 := dist_triangle z ((w.W.F x).v311397 a') (w.W.F x)
    rw [dist_comm ((w.W.F x).v311397 a')] at h2
    linarith
  obtain ⟨hc1, w009678⟩ := w080701.w473092 hm z w850081
  have hyx : dist z.w219048 (w.W.F x) ≤ δ := by linarith
  refine ⟨z.w219048, w775088.mono ?_ ?_, hyx, fun P hP => ?_⟩
  · rw [w113095]; linarith
  · have : w225675 (w.W.F x) + δ / 3 ≤ σ + 1 := by linarith
    exact hD.trans (mul_le_mul_of_nonneg_left this  w628739)
  · have h1 : w.v040221 P z.w219048 = w.tov166225.w420401 (w.w526876 P hP) z.w219048 := by
      rw [w178017.v040221, dif_pos hP] <;> rfl
    have h2 : w.tov166225.w420401 (w.w526876 P hP) (w.W.F x) = (w.A.res P).F x :=
      w883580.Field.v166225.w576876 w.tov166225 (w.w526876 P hP) x hx
    rw [h1, ← h2]
    exact (w883580.Field.v166225.w586893 w.tov166225 _ _ _).trans hyx

theorem w254753 (w : w178017 L) {Γ : Type} {Z : w131897 → Γ} (w512847 : Loc Z) {σ δ : ℝ} (hσ : 1 ≤ σ)
    (hδ : 0 < δ) (hδ₁ : δ ≤ 1) (hH : w357961.w080701.H Z ≤ σ ^ 2) :
    ∃ y, w.IsRat y (20 * σ * (1 + Real.log (σ / δ))) (w.w809109 * (σ + 1)) ∧ dist y (w851296 w.W Z) ≤ δ ∧
      ∀ P ∈ w.w467740, dist (w.v040221 P y) (w851296 (w.A.res P) Z) ≤ δ := by
  have hn : w225675 (w851296 w.W Z) ≤ σ := by
    have h2 : w225675 (w851296 w.W Z) ^ 2 ≤ σ ^ 2 := by rw [w761826 w512847]; exact hH
    have h3 := sq_le_sq.mp h2
    rw [abs_of_nonneg (by linarith : (0 : ℝ) ≤ σ)] at h3
    exact (le_abs_self _).trans h3
  exact w525120 w (w437213 w512847) hσ hδ hδ₁ hn

theorem w970986 (w : w178017 L) (I : Finset v642603) {σ δ : ℝ} (hσ : 1 ≤ σ) (hδ : 0 < δ)
    (hδ₁ : δ ≤ 1) (hn : w225675 (w457746 w.W I) ≤ σ) :
    ∃ y, w.IsRat y (20 * σ * (1 + Real.log (σ / δ))) (w.w809109 * (σ + 1)) ∧ dist y (w457746 w.W I) ≤ δ ∧
      ∀ P ∈ w.w467740, dist (w.v040221 P y) (w457746 (w.A.res P) I) ≤ δ := by
  exact w525120 w (w497121 I) hσ hδ hδ₁ hn

end w883580.Field.v690086
