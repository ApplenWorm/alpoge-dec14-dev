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

private lemma w015731 (x y : X) : x ⊞₂ y = (2 : ℝ≥0) • w281695 x y (1 / 2) := rfl

theorem w661912 (x y : X) : x ⊞₂ y = y ⊞₂ x :=
  congrArg ((2 : ℝ≥0) • ·) (w039291 x y)

theorem w828581 (z x y : X) : w530770 z x + w530770 z y ≤ w530770 z (x ⊞₂ y) := by
  have := w135531 z x y (1 / 2) w325004
  rw [w015731, w659468]; push_cast; linarith

theorem w909958 (x y : X) : w225675 (x ⊞₂ y) ^ 2 = w225675 x ^ 2 + w225675 y ^ 2 + 2 * w530770 x y := by
  rw [w015731, w889675, mul_pow, w053076 x y w325004]; push_cast; ring

theorem w933315 (x y x' y' : X) : dist (x ⊞₂ y) (x' ⊞₂ y') ≤ dist x x' + dist y y' := by
  have := w232291 x y x' y' w325004
  rw [w015731, w015731, w903466.w889043]; push_cast; linarith

theorem w319931 (x y : X) : w530770 x (x ⊞₂ y) = w225675 x ^ 2 + w530770 x y := by
  have e := v758105 x (w281695 x y (1 / 2))
  rw [w525881 x y w325004] at e
  rw [w015731, w659468]; push_cast
  linarith [w053076 x y w325004, v758105 x y]

theorem w809199 (x y : X) : dist x (x ⊞₂ y) = w225675 y := by
  have e := v758105 x (x ⊞₂ y)
  rw [w909958, w319931] at e
  exact (sq_eq_sq₀ dist_nonneg (w603083 y)).1 (by linarith)

theorem w097848 (x x' y y' : X) :
    w530770 x y - w530770 x' y - w530770 x y' + w530770 x' y' ≤ dist x x' * dist y y' := by
  linarith [v767560.w098123 x x' y y', v758105 x y, v758105 x' y, v758105 x y',
    v758105 x' y']

theorem w327532 : Continuous fun p : X × X => p.1 ⊞₂ p.2 := by
  refine (LipschitzWith.of_dist_le_mul (K := 2) fun p q => ?_).continuous
  rw [Prod.dist_eq]; push_cast
  linarith [w933315 p.1 p.2 q.1 q.2, le_max_left (dist p.1 q.1) (dist p.2 q.2),
    le_max_right (dist p.1 q.1) (dist p.2 q.2)]

theorem w106394 {w x y : X} (h : w225675 w ^ 2 ≤ w225675 (x ⊞₂ y) ^ 2)
    (h' : w225675 (x ⊞₂ y) ^ 2 ≤ w530770 w x + w530770 w y) :
    w = x ⊞₂ y :=
  w620398 (by linarith [w828581 w x y])

theorem w966426 {w x y : X} (h : w225675 w ≤ w225675 (x ⊞₂ y))
    (h' : w225675 (x ⊞₂ y) ^ 2 ≤ w530770 w x + w530770 w y) : w = x ⊞₂ y :=
  w106394 (pow_le_pow_left₀ (w603083 w) h 2) h'

theorem w658576 (a : ℝ≥0) (x y : X) : a • (x ⊞₂ y) = a • x ⊞₂ a • y := by
  rw [w015731, w015731, ← w539883.w773943 a x y w325004, smul_smul, smul_smul, mul_comm]

theorem w224828 (a b : ℝ≥0) (x : X) : a • x ⊞₂ b • x = (a + b) • x := by
  have h := w470549 x (a := a) (b := b) (c := (a + b) / 2) w325004 (by push_cast; ring)
  rw [w015731, h, smul_smul]
  congr 1; ext; push_cast; ring

theorem w360789 (x : X) : x ⊞₂ 0 = x := by
  have := w224828 (1 : ℝ≥0) 0 x
  rwa [one_smul, w903466.zero_smul', add_zero, one_smul] at this

theorem w918220 (x y : X) {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) :
    w281695 x y t = (1 - t).toNNReal • x ⊞₂ t.toNNReal • y := by
  have ha : ((1 - t).toNNReal : ℝ) = 1 - t := Real.coe_toNNReal _ (sub_nonneg.2 ht.2)
  have hb : (t.toNNReal : ℝ) = t := Real.coe_toNNReal _ ht.1
  set a := (1 - t).toNNReal
  set b := t.toNNReal
  have hx := w828581 x (a • x) (b • y)
  have hy := w828581 y (a • x) (b • y)
  have hp := w909958 (a • x) (b • y)
  rw [w659468, w659468, w206583, ha, hb] at hx
  rw [w659468, w659468, w206583, w044525 y x, ha, hb] at hy
  rw [w889675, w889675, w335579, ha, hb] at hp
  apply w620398
  rw [w053076 x y ht, hp, w044525 (w281695 x y t)]
  have hg := w135531 (a • x ⊞₂ b • y) x y t ht
  rw [w044525 _ x, w044525 _ y] at hg
  linarith [mul_le_mul_of_nonneg_left hx (sub_nonneg.2 ht.2), mul_le_mul_of_nonneg_left hy ht.1]

theorem w275848 (V x : X) (s : ℝ≥0) : w530770 V (x ⊞₂ s • V) = w530770 V x + s * w225675 V ^ 2 := by
  rcases eq_or_ne s 0 with rfl | hs
  · simp [w903466.zero_smul', w360789]
  have h := w319931 (s • V) x
  rw [w661912 (s • V) x, w126598, w126598, w889675] at h
  apply mul_left_cancel₀ (NNReal.coe_ne_zero.2 hs)
  linear_combination h

theorem w752517 (V x : X) (s r : ℝ≥0) : x ⊞₂ s • V ⊞₂ r • V = x ⊞₂ (s + r) • V := by
  have h := w828581 x (x ⊞₂ s • V) (r • V)
  rw [w319931, w044525 x (x ⊞₂ s • V ⊞₂ r • V)] at h
  apply w106394 <;>
    simp only [w909958, w889675, w659468, w044525 _ V, w275848] at h ⊢ <;>
    push_cast <;> linarith

theorem w627611 (V x y : X) :
    Antitone fun t : ℝ≥0 => dist (x ⊞₂ t • V) (y ⊞₂ t • V) := by
  intro s t hst
  obtain ⟨u, rfl⟩ := exists_add_of_le hst
  simp only
  rw [← w752517, ← w752517]
  simpa using w933315 (x ⊞₂ s • V) (u • V) (y ⊞₂ s • V) (u • V)

theorem w172238 (z : X) (x : ℕ → X) (n : ℕ) :
    ∑ i ∈ Finset.range n, w530770 z (x i) ≤ w530770 z (w502595 x n) := by
  induction n with
  | zero => simp [w903466.w502595, w087532]
  | succ n ih =>
    rw [Finset.sum_range_succ, w903466.w502595]
    linarith [w828581 z (w502595 x n) (x n)]

theorem w629692 (x : ℕ → X) (n : ℕ) :
    w901257 x n = ((n : ℝ≥0) + 1)⁻¹ • w502595 x (n + 1) := by
  induction n with
  | zero =>
    rw [Nat.cast_zero, zero_add, inv_one, one_smul]
    show x 0 = (0 : X) ⊞₂ x 0
    rw [w661912, w360789]
  | succ n ih =>
    have hτ : 1 / ((n : ℝ) + 2) ∈ Set.Icc (0:ℝ) 1 :=
      ⟨by positivity, by rw [div_le_one (by positivity)]; linarith⟩
    have e1 : (1 - 1 / ((n : ℝ) + 2)).toNNReal * ((n : ℝ≥0) + 1)⁻¹ =
        (((n + 1 : ℕ) : ℝ≥0) + 1)⁻¹ := by
      ext
      rw [NNReal.coe_mul, Real.coe_toNNReal _ (sub_nonneg.2 hτ.2)]
      push_cast; field_simp; ring
    have e2 : (1 / ((n : ℝ) + 2)).toNNReal = (((n + 1 : ℕ) : ℝ≥0) + 1)⁻¹ := by
      ext
      rw [Real.coe_toNNReal _ hτ.1]
      push_cast; ring
    rw [v767560.w901257, ih, w918220 _ _ hτ, smul_smul, e1, e2, ← w658576]
    rfl

section Flat
variable {K : Set X} {x y z : X}

theorem w832142 (h : w062227 K) (hx : x ∈ K) (hy : y ∈ K) (hz : z ∈ K) :
    x ⊞₂ y ⊞₂ z = x ⊞₂ (y ⊞₂ z) := by
  have key : ∀ c ∈ K, w530770 c (x ⊞₂ y ⊞₂ z) = w530770 c (x ⊞₂ (y ⊞₂ z)) := fun c hc => by
    rw [h.add _ (h.box _ hx _ hy) _ hz c hc, h.add _ hx _ (h.box _ hy _ hz) c hc,
      h.add _ hx _ hy c hc, h.add _ hy _ hz c hc]; ring
  have h1 := key _ (h.box _ (h.box _ hx _ hy) _ hz)
  have h2 := key _ (h.box _ hx _ (h.box _ hy _ hz))
  rw [w206583] at h1
  rw [w206583, w044525] at h2
  exact w620398 (by linarith)

end Flat

end w357961.w903466.w539883
