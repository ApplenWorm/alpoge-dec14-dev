module

public import P.M65838

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w357961

theorem w814509 (f : ℤ → ℝ) (m : ℤ) (N : ℕ) :
    ∑ i ∈ Finset.Ioc m (m + (N + 1 : ℕ)), f i = ∑ i ∈ Finset.Ioc m (m + N), f i + f (m + N + 1) := by
  have : Finset.Ioc m (m + (N + 1 : ℕ)) = insert (m + N + 1) (Finset.Ioc m (m + N)) := by
    ext i
    simp only [Finset.mem_Ioc, Finset.mem_insert]
    omega
  rw [this, Finset.sum_insert (by simp), add_comm]

theorem w188149 (f : ℤ → ℝ) (m : ℤ) (N : ℕ) :
    ∑ i ∈ Finset.Ioc m (m + N), (f i - f (i + 1)) = f (m + 1) - f (m + N + 1) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [w814509, ih]
    push_cast
    ring_nf

theorem w832597 {g h : ℝ → ℝ} {φ ε δ : ℝ} (hδ : 0 < δ) (hφ : 0 ≤ φ)
    (int : ∀ a b, IntervalIntegrable g volume a b) (anti : Antitone h)
    (w994276 : ∀ a b, a ≤ b → |g a - g b| ≤ φ * (h a - h b) + ε) (m : ℤ) (N : ℕ) :
    |(∫ a in (m * δ)..((m + N) * δ), g a) - δ * ∑ i ∈ Finset.Ioc m (m + N), g (i * δ)| ≤
      δ * (φ * (h (m * δ) - h ((m + N) * δ)) + N * ε) := by
  induction N with
  | zero => simp
  | succ N ih =>
    set a : ℝ := (m + N) * δ with ha
    have e : ((m : ℝ) + (N + 1 : ℕ)) * δ = a + δ := by push_cast; ring
    have e' : ((m + N + 1 : ℤ) : ℝ) * δ = a + δ := by push_cast; ring
    have last : |(∫ s in a..(a + δ), g s) - δ * g (a + δ)| ≤ δ * (φ * (h a - h (a + δ)) + ε) := by
      have : (∫ s in a..(a + δ), g s) - δ * g (a + δ) = ∫ s in a..(a + δ), (g s - g (a + δ)) := by
        rw [intervalIntegral.integral_sub (int _ _) intervalIntegrable_const, intervalIntegral.integral_const]
        simp
      rw [this]
      have bound := intervalIntegral.norm_integral_le_of_norm_le_const (a := a) (b := a + δ)
        (f := fun s => g s - g (a + δ)) (C := φ * (h a - h (a + δ)) + ε) fun s hs => by
          rw [uIoc_of_le (by linarith)] at hs
          have := mul_le_mul_of_nonneg_left (anti hs.1.le) hφ
          exact (w994276 s _ hs.2).trans (by linarith)
      rwa [add_sub_cancel_left, abs_of_pos hδ, mul_comm] at bound
    rw [w814509, e, e', ← intervalIntegral.integral_add_adjacent_intervals (int _ a) (int a _)]
    have := abs_add_le _ _ |>.trans (add_le_add ih last)
    convert this using 2
    · ring
    · push_cast; ring

namespace w560912
open w903466 w919496
variable {L : Type*} [w694147 L]

theorem v804745.mono {x : w560912 L} {R R' : ℝ} (h : v804745 x R) (le : R ≤ R') : v804745 x R' :=
  ⟨fun a ha => h.low a (by linarith), fun a ha => h.high a (by linarith)⟩

theorem v804745.smul {x : w560912 L} {R : ℝ} (h : v804745 x R) (ξ : ℝ≥0) : v804745 (ξ • x) (ξ * R) := by
  rcases eq_or_ne ξ 0 with rfl | hξ
  · rw [w903466.v720974, NNReal.coe_zero, zero_mul]
    exact ⟨fun a ha => w747297 (by simpa using ha), fun a ha => w185575 ha⟩
  · have hpos : (0 : ℝ) < ξ := NNReal.coe_pos.2 (pos_iff_ne_zero.2 hξ)
    refine ⟨fun a ha => ?_, fun a ha => ?_⟩ <;> rw [w927538 hξ]
    · exact h.low _ (by rw [div_le_iff₀ hpos]; linarith)
    · exact h.high _ (by rw [gt_iff_lt, lt_div_iff₀ hpos]; linarith)

theorem v804745.w630759 {x : w560912 L} {R : ℝ≥0} (h : v804745 x R) : x.v311397 R = x := by
  ext a
  rw [w664324]
  split_ifs with h₁ h₂
  exacts [(h.low a h₁).symm, rfl, (h.high a (not_le.1 h₂)).symm]

theorem v804745.w847700 {x : w560912 L} {R : ℝ} (h : v804745 x R) (hR : 0 ≤ R) (hm : v296260 L ≤ 1) : w225675 x ≤ R :=
  (sq_le_sq₀ (w603083 x) hR).1 <| (w757145 (h.low _ le_rfl) h.high).trans <|
    mul_le_of_le_one_right (sq_nonneg R) hm

theorem w299680 (x : w560912 L) {δ : ℝ} (hδ : 0 < δ) (a : ℝ) : (x.v189190 δ 0 hδ).step a ≤ x.step a := by
  refine x.anti ?_
  rw [zero_add, sub_zero, ← div_le_iff₀' hδ]
  exact Int.le_ceil _

theorem v804745.v189190 {x : w560912 L} {R δ : ℝ} (h : v804745 x R) (hδ : 0 < δ) : v804745 (x.v189190 δ 0 hδ) (R + δ) where
  low a ha := h.low _ <| by
    have := mul_lt_mul_of_pos_left (Int.ceil_lt_add_one (a / δ)) hδ
    rw [mul_add, mul_div_cancel₀ _ hδ.ne'] at this
    rw [zero_add, sub_zero]
    linarith
  high a ha := le_bot_iff.1 ((w299680 x hδ a).trans (h.high a (by linarith)).le)

theorem v804745.w375817 {x : w560912 L} {R δ : ℝ} (h : v804745 x R) (hδ : 0 < δ) :
    (range (x.v189190 δ 0 hδ).step).Finite := by
  have := w884666 x 0 hδ (R + δ).toNNReal
  rwa [((h.v189190 hδ).mono (Real.le_coe_toNNReal _)).w630759] at this

theorem v804745.w272237 {x : w560912 L} {R δ : ℝ} (h : v804745 x R) (hδ : 0 < δ) (χ : L → ℝ) (h₀ : χ ⊥ = 0)
    (h₁ : χ ⊤ = 0) {K : ℕ} (hK : R + δ ≤ K * δ) :
    ∫ a, χ ((x.v189190 δ 0 hδ).step a) = δ * ∑ i ∈ Finset.Ioc (-(K : ℤ)) K, χ (x.step (i * δ)) := by
  have w623496 : ∀ i : ℤ, (x.v189190 δ 0 hδ).step (δ * i) = x.step (δ * i) := fun i => by
    rw [w722726, zero_add, sub_zero, mul_div_cancel_left₀ _ hδ.ne', Int.ceil_intCast]
  have hW := (h.v189190 hδ).mono hK
  rw [w095602 hδ (r := K) (fun a => by rw [w623496, w722726, zero_add, sub_zero])
    (fun a ha => by rw [hW.low a ha, h₁]) fun a ha => by rw [hW.high a ha, h₀]]
  simp only [mul_comm _ δ, w623496]

theorem v804745.w786063 {x : w560912 L} {R φ ε δ : ℝ} (h : v804745 x R) (fin : (range x.step).Finite)
    (hδ : 0 < δ) (hφ : 0 ≤ φ) (χ : L → ℝ) (h₀ : χ ⊥ = 0) (h₁ : χ ⊤ = 0)
    (w994276 : ∀ a b, a ≤ b → |χ (x.step a) - χ (x.step b)| ≤ φ * (val (x.step a) - val (x.step b)) + ε)
    {K : ℕ} (hK : R ≤ K * δ) :
    |(∫ a, χ (x.step a)) - δ * ∑ i ∈ Finset.Ioc (-(K : ℤ)) K, χ (x.step (i * δ))| ≤
      δ * (φ * v296260 L + 2 * K * ε) := by
  have int := w517048 fin χ h₀ h₁
  have main := w832597 hδ hφ (fun a b => int.intervalIntegrable)
    (fun a b hab => w472769 (x.anti hab)) w994276 (-K) (2 * K)
  have e₁ : -(K : ℤ) + (2 * K : ℕ) = K := by push_cast; ring
  have e₂ : (((-K : ℤ) : ℝ) + (2 * K : ℕ)) * δ = K * δ := by push_cast; ring
  have e₃ : ((-K : ℤ) : ℝ) * δ = -(K * δ) := by push_cast; ring
  have hW := h.mono hK
  rw [e₁, e₂, e₃, intervalIntegral.integral_eq_integral_of_support_subset] at main
  · refine main.trans (mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left ?_ hφ) (by simp)) hδ.le)
    linarith [w021539 (x.step (-(K * δ))), w919790 (x.step (K * δ))]
  · intro a ha
    by_contra hn
    refine ha (?_ : χ (x.step a) = 0)
    rcases not_and_or.1 hn with h' | h'
    · rw [hW.low a (not_lt.1 h'), h₁]
    · rw [hW.high a (not_le.1 h'), h₀]

theorem w287306 (hm : v296260 L = 1) (x : w560912 L) (c : ℝ) : dist (x.v933416 c) x = |c| := by
  rw [← Real.sqrt_sq dist_nonneg, ← Real.sqrt_sq_eq_abs, v758105, ← w206583, ← w206583, w129695,
    w744319, w129695, w669734, hm]
  congr 1
  ring

theorem w869930 (hm : v296260 L = 1) (x y : w560912 L) : |x.v463997 - y.v463997| ≤ dist x y := by
  have h := w366186 (const 1) x y
  have e : w225675 (const 1 : w560912 L) = 1 := by
    rw [← Real.sqrt_sq (w603083 _), ← w206583, w120078, w727818, hm]
    simp
  rwa [w120078, w120078, e, one_mul, one_mul, one_mul] at h

theorem w937714 (hm : v296260 L = 1) (x y : w560912 L) : dist x.w219048 y.w219048 ≤ 2 * dist x y := by
  have h₁ := dist_triangle x.w219048 (y.v933416 (-x.v463997)) y.w219048
  have h₂ : dist x.w219048 (y.v933416 (-x.v463997)) = dist x y := w600814 x y _
  have h₃ : dist (y.v933416 (-x.v463997)) y.w219048 = |y.v463997 - x.v463997| := by
    rw [← w287306 hm y.w219048, w219048, w028171]
    congr 2
    ring
  have h₄ := w869930 hm y x
  rw [dist_comm] at h₄
  linarith

end w560912
end w357961
