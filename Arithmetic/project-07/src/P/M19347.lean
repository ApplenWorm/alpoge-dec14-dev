module

public import P.M50574

@[expose] public section

open Filter Topology
open scoped NNReal
noncomputable section
namespace w357961.w903466.w539883
open v767560

variable {X : Type*} [MetricSpace X] [w903466 X] [v767560 X]

theorem w325004 : (1 / 2 : ℝ) ∈ Set.Icc (0:ℝ) 1 := by norm_num

theorem w661912 (x y : X) : x ⊞₂ y = y ⊞₂ x := by rw [box, box, w039291]

theorem w828581 (z x y : X) : w530770 z x + w530770 z y ≤ w530770 z (x ⊞₂ y) := by
  have h := w135531 z x y _ w325004
  rw [box, w659468, mid, NNReal.coe_ofNat]
  linarith

theorem w909958 (x y : X) : w225675 (x ⊞₂ y) ^ 2 = w225675 x ^ 2 + w225675 y ^ 2 + 2 * w530770 x y := by
  rw [box, w889675, mul_pow, mid, w053076 x y w325004, NNReal.coe_ofNat]; ring

theorem w933315 (x y x' y' : X) : dist (x ⊞₂ y) (x' ⊞₂ y') ≤ dist x x' + dist y y' := by
  have h := w232291 x y x' y' w325004
  rw [box, box, w889043, mid, mid, NNReal.coe_ofNat]
  linarith

theorem w319931 (x y : X) : w530770 x (x ⊞₂ y) = w225675 x ^ 2 + w530770 x y := by
  have h := v758105 x (w281695 x y (1 / 2))
  rw [w525881 x y w325004, mul_pow, v758105 x y, w053076 x y w325004] at h
  rw [box, w659468, mid, NNReal.coe_ofNat]
  linarith

theorem w809199 (x y : X) : dist x (x ⊞₂ y) = w225675 y := by
  rw [← pow_left_inj₀ dist_nonneg (w603083 y) two_ne_zero, v758105, w319931, w909958]; ring

theorem w097848 (x x' y y' : X) : w530770 x y - w530770 x' y - w530770 x y' + w530770 x' y' ≤ dist x x' * dist y y' := by
  have h := w098123 x x' y y'
  simp only [v758105] at h
  linarith

theorem w327532 : Continuous fun p : X × X => p.1 ⊞₂ p.2 := by
  refine (LipschitzWith.of_dist_le_mul (K := 2) fun p q => (w933315 _ _ _ _).trans ?_).continuous
  have h₁ : dist p.1 q.1 ≤ dist p q := le_max_left _ _
  have h₂ : dist p.2 q.2 ≤ dist p q := le_max_right _ _
  rw [NNReal.coe_ofNat]
  linarith

theorem w966426 {w x y : X} (h : w225675 w ≤ w225675 (x ⊞₂ y)) (h' : w225675 (x ⊞₂ y) ^ 2 ≤ w530770 w x + w530770 w y) : w = x ⊞₂ y := by
  have h₁ := pow_le_pow_left₀ (w603083 w) h 2
  have h₂ := w828581 w x y
  exact w620398 (by linarith)

theorem w106394 {w x y : X} (h : w225675 w ^ 2 ≤ w225675 (x ⊞₂ y) ^ 2) (h' : w225675 (x ⊞₂ y) ^ 2 ≤ w530770 w x + w530770 w y) :
    w = x ⊞₂ y := w966426 (le_of_sq_le_sq h (w603083 _)) h'

theorem w658576 (a : ℝ≥0) (x y : X) : a • (x ⊞₂ y) = a • x ⊞₂ a • y := by
  rw [box, box, mid, mid, ← w773943 a x y w325004, ← mul_smul, ← mul_smul, mul_comm]

theorem w224828 (a b : ℝ≥0) (x : X) : a • x ⊞₂ b • x = (a + b) • x := by
  rw [box, mid, w470549 x (c := (a + b) / 2) w325004 (by push_cast; ring), ← mul_smul,
    mul_div_cancel₀ _ two_ne_zero]

theorem w360789 (x : X) : x ⊞₂ 0 = x := by
  simpa only [one_smul, zero_smul', add_zero] using w224828 1 0 x

theorem w918220 (x y : X) {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) :
    w281695 x y t = (1 - t).toNNReal • x ⊞₂ t.toNNReal • y := by
  have h₁ : ((1 - t).toNNReal : ℝ) = 1 - t := Real.coe_toNNReal _ (sub_nonneg.2 ht.2)
  have h₂ : (t.toNNReal : ℝ) = t := Real.coe_toNNReal _ ht.1
  have hn : w225675 ((1 - t).toNNReal • x ⊞₂ t.toNNReal • y) ^ 2 =
      (1 - t) ^ 2 * w225675 x ^ 2 + t ^ 2 * w225675 y ^ 2 + 2 * t * (1 - t) * w530770 x y := by
    rw [w909958, w889675, w889675, w335579, h₁, h₂]; ring
  refine w106394 (by rw [hn, w053076 x y ht]) ?_
  have hx := mul_le_mul_of_nonneg_left (w135531 x x y t ht) (sub_nonneg.2 ht.2)
  have hy := mul_le_mul_of_nonneg_left (w135531 y x y t ht) ht.1
  rw [w206583] at hx hy
  rw [w044525 y x] at hy
  rw [hn, w659468, w659468, h₁, h₂, w044525 (w281695 x y t) x, w044525 (w281695 x y t) y]
  linarith

theorem w275848 (V x : X) (s : ℝ≥0) : w530770 V (x ⊞₂ s • V) = w530770 V x + s * w225675 V ^ 2 := by
  rcases eq_or_ne s 0 with rfl | hs
  · simp [zero_smul', w360789]
  have h := w319931 (s • V) x
  rw [w661912, w126598, w126598, w889675] at h
  refine mul_left_cancel₀ (NNReal.coe_ne_zero.2 hs) ?_
  rw [h]; ring

theorem w752517 (V x : X) (s r : ℝ≥0) : x ⊞₂ s • V ⊞₂ r • V = x ⊞₂ (s + r) • V := by
  have hn : w225675 (x ⊞₂ (s + r) • V) ^ 2 = w225675 x ^ 2 + (s + r) ^ 2 * w225675 V ^ 2 + 2 * (s + r) * w530770 V x := by
    rw [w909958, w889675, w659468, w044525 x, NNReal.coe_add]; ring
  refine w106394 (le_of_eq ?_) ?_
  · rw [hn, w909958, w909958, w889675, w889675, w659468, w659468, w044525 _ V, w044525 _ V,
      w275848]
    ring
  · have hx := w828581 x (x ⊞₂ s • V) (r • V)
    rw [w319931, w659468, w659468, w044525 x V] at hx
    rw [hn, w659468, w044525 (_ ⊞₂ _) x, w044525 (_ ⊞₂ _) V, w275848, w275848, NNReal.coe_add]
    linarith

theorem w627611 (V x y : X) : Antitone fun t : ℝ≥0 => dist (x ⊞₂ t • V) (y ⊞₂ t • V) := fun s t hst => by
  obtain ⟨r, rfl⟩ := exists_add_of_le hst
  simpa only [w752517, dist_self, add_zero] using w933315 (x ⊞₂ s • V) (r • V) (y ⊞₂ s • V) (r • V)

theorem w172238 (z : X) (x : ℕ → X) (n : ℕ) : ∑ i ∈ Finset.range n, w530770 z (x i) ≤ w530770 z (w502595 x n) := by
  induction n with
  | zero => simp [w502595, w087532]
  | succ n ih =>
    rw [Finset.sum_range_succ, w502595]
    exact (add_le_add_left ih _).trans (w828581 _ _ _)

theorem w629692 (x : ℕ → X) (n : ℕ) : w901257 x n = ((n : ℝ≥0) + 1)⁻¹ • w502595 x (n + 1) := by
  induction n with
  | zero => simp [w901257, w502595, w661912 (0 : X), w360789]
  | succ n ih =>
    have hn : (0 : ℝ) < n + 2 := by positivity
    have ht : (1 / (n + 2) : ℝ) ∈ Set.Icc (0:ℝ) 1 :=
      ⟨by positivity, (div_le_one hn).2 (by linarith [Nat.cast_nonneg (α := ℝ) n])⟩
    have h₁ : (1 - 1 / (n + 2) : ℝ).toNNReal * ((n : ℝ≥0) + 1)⁻¹ = (((n + 1 : ℕ) : ℝ≥0) + 1)⁻¹ := by
      ext
      rw [NNReal.coe_mul, Real.coe_toNNReal _ (sub_nonneg.2 ht.2)]
      push_cast
      field_simp
      ring
    have h₂ : (1 / (n + 2) : ℝ).toNNReal = (((n + 1 : ℕ) : ℝ≥0) + 1)⁻¹ := by
      ext
      rw [Real.coe_toNNReal _ ht.1]
      push_cast
      rw [one_div, add_assoc, one_add_one_eq_two]
    rw [w901257, w918220 _ _ ht, ih, ← mul_smul, h₁, h₂, ← w658576, w502595.eq_2 x (n + 1)]

section Flat
variable {K : Set X} {x y z : X}

theorem w832142 (h : w062227 K) (hx : x ∈ K) (hy : y ∈ K) (hz : z ∈ K) : x ⊞₂ y ⊞₂ z = x ⊞₂ (y ⊞₂ z) := by
  have hxy := h.box x hx y hy
  have hn : w225675 (x ⊞₂ y ⊞₂ z) ^ 2 = w225675 (x ⊞₂ (y ⊞₂ z)) ^ 2 := by
    rw [w909958, w909958, w909958, w909958, w044525 _ z, h.add x hx y hy z hz, h.add y hy z hz x hx,
      w044525 z x, w044525 z y]
    ring
  refine w106394 hn.le (le_of_eq ?_)
  have hw := h.box _ hxy z hz
  rw [← hn, h.add y hy z hz _ hw, ← add_assoc, ← h.add x hx y hy _ hw, ← h.add _ hxy z hz _ hw, w206583]

end Flat

end w357961.w903466.w539883
