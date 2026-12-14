module

public import P.M51174

@[expose] public section

open Finset Filter Topology

namespace w357961

namespace w668215
variable {P : Type}

theorem w583735 (F : v412880 P) {x y : P} (h : F.d x y = 0) (w : P) : F.d x w = F.d y w := by
  have h1 := F.w707229 x y w
  have h2 := F.w707229 y x w
  rw [F.v866139 y x] at h2
  linarith

theorem w894271 (F : v412880 P) {x y : P} (h : F.d x y = 0) (w : P) : F.d w x = F.d w y := by
  rw [F.v866139 w x, F.v866139 w y, w583735 F h]

theorem w657336 (F : v412880 P) {x y : P} (h : F.d x y ^ 2 ≤ 0) : F.d x y = 0 :=
  pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm h (sq_nonneg _))

theorem w062871 (F : v412880 P) {x y : P} {b : ℝ} (hb : 0 ≤ b) (h : F.d x y ^ 2 ≤ b ^ 2) : F.d x y ≤ b :=
  (pow_le_pow_iff_left₀ (F.w147118 x y) hb two_ne_zero).1 h

theorem w196699 (F : v412880 P) {x v c : P} {r : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 1) (h₁ : F.d x c = r * F.d x v)
    (h₂ : F.d c v = (1 - r) * F.d x v) (z : P) : F.d c z ≤ (1 - r) * F.d x z + r * F.d v z := by
  have h0 : 0 ≤ 1 - r := sub_nonneg.2 hr.2
  have w621878 := F.v990159 hr h₁ h₂ z
  have t1 := F.w707229 x v z
  have t2 := F.w707229 v x z
  rw [F.v866139 v x] at t2
  have hsq : (F.d x z - F.d v z) ^ 2 ≤ F.d x v ^ 2 := sq_le_sq' (by linarith) (by linarith)
  have hmul := mul_le_mul_of_nonneg_left hsq (mul_nonneg hr.1 h0)
  refine w062871 F (add_nonneg (mul_nonneg h0 (F.w147118 ..)) (mul_nonneg hr.1 (F.w147118 ..))) ?_
  nlinarith

variable (G : w615083 P)

theorem w087353 (p q : P) {r : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 1) : G.d p (G.w281695 p q r) = r * G.d p q :=
  (G.w765257 p q r hr).1

theorem w631648 (p q : P) {r : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 1) : G.d (G.w281695 p q r) q = (1 - r) * G.d p q :=
  (G.w765257 p q r hr).2

theorem w132621 (p q : P) : G.d (G.w281695 p q 0) p = 0 := by
  rw [G.v866139, w087353 G p q ⟨le_rfl, zero_le_one⟩, zero_mul]

theorem w339728 (p q : P) {r : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 1) (z : P) :
    G.d (G.w281695 p q r) z ^ 2 ≤ (1 - r) * G.d p z ^ 2 + r * G.d q z ^ 2 - r * (1 - r) * G.d p q ^ 2 :=
  G.v990159 hr (w087353 G p q hr) (w631648 G p q hr) z

theorem w164988 {p q c : P} {r : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 1) (h₁ : G.d p c ≤ r * G.d p q)
    (h₂ : G.d c q ≤ (1 - r) * G.d p q) : G.d c (G.w281695 p q r) = 0 := by
  have h0 : 0 ≤ 1 - r := sub_nonneg.2 hr.2
  have w621878 := w339728 G p q hr c
  rw [G.v866139 q c] at w621878
  have s1 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (G.w147118 ..) h₁ 2) h0
  have s2 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (G.w147118 ..) h₂ 2) hr.1
  rw [G.v866139]
  exact w657336 _ (by nlinarith)

theorem w517370 (p q : P) {r s : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 1) (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    G.d (G.w281695 p q r) (G.w281695 p q s) = |r - s| * G.d p q := by
  have hD := G.w147118 p q
  refine le_antisymm (w062871 _ (mul_nonneg (abs_nonneg _) hD) ?_) ?_
  · have w621878 := w339728 G p q hr (G.w281695 p q s)
    rw [w087353 G p q hs, G.v866139 q, w631648 G p q hs] at w621878
    rw [mul_pow, sq_abs]
    linarith
  · have t1 := G.w707229 p (G.w281695 p q r) (G.w281695 p q s)
    have t2 := G.w707229 p (G.w281695 p q s) (G.w281695 p q r)
    rw [w087353 G p q hs, w087353 G p q hr] at t1 t2
    rw [G.v866139 (G.w281695 p q s)] at t2
    rw [← abs_of_nonneg hD, ← abs_mul, abs_le]
    constructor <;> linarith

theorem w253327 (p q q' : P) {r : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 1) :
    G.d (G.w281695 p q r) (G.w281695 p q' r) ≤ r * G.d q q' := by
  have h1 := w339728 G p q hr (G.w281695 p q' r)
  have h2 := mul_le_mul_of_nonneg_left (w339728 G p q' hr q) hr.1
  rw [w087353 G p q' hr, G.v866139 q] at h1
  rw [G.v866139 q' q] at h2
  exact w062871 _ (mul_nonneg hr.1 (G.w147118 ..)) (by linarith)

theorem w605217 (p p' q : P) {r : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 1) :
    G.d (G.w281695 p q r) (G.w281695 p' q r) ≤ (1 - r) * G.d p p' := by
  have h0 : 0 ≤ 1 - r := sub_nonneg.2 hr.2
  have h1 := w339728 G p q hr (G.w281695 p' q r)
  have h2 := mul_le_mul_of_nonneg_left (w339728 G p' q hr p) h0
  rw [G.v866139 q, w631648 G p' q hr, G.v866139 p] at h1
  rw [G.v866139 p' p, G.v866139 q p] at h2
  exact w062871 _ (mul_nonneg h0 (G.w147118 ..)) (by linarith)

theorem w510065 (p q p' q' : P) {r : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 1) :
    G.d (G.w281695 p q r) (G.w281695 p' q' r) ≤ (1 - r) * G.d p p' + r * G.d q q' := by
  have t := G.w707229 (G.w281695 p q r) (G.w281695 p q' r) (G.w281695 p' q' r)
  linarith [w253327 G p q q' hr, w605217 G p p' q' hr]

theorem w335284 (a b q : P) : ConvexOn ℝ (Set.Icc (0 : ℝ) 1) fun s => G.d q (G.w281695 a b s) := by
  refine ⟨convex_Icc 0 1, fun s hs t ht α β hα hβ hsum => ?_⟩
  have hm : α • s + β • t ∈ Set.Icc (0 : ℝ) 1 := convex_Icc 0 1 hs ht hα hβ hsum
  obtain rfl : α = 1 - β := by linarith
  simp only [smul_eq_mul] at hm ⊢
  rw [G.v866139 q, G.v866139 q, G.v866139 q]
  refine w196699 _ ⟨hβ, by linarith⟩ ?_ ?_ q
  · rw [w517370 G a b hs hm, w517370 G a b hs ht, show s - ((1 - β) * s + β * t) = β * (s - t) by ring,
      abs_mul, abs_of_nonneg hβ, mul_assoc]
  · rw [w517370 G a b hm ht, w517370 G a b hs ht,
      show (1 - β) * s + β * t - t = (1 - β) * (s - t) by ring, abs_mul, abs_of_nonneg hα, mul_assoc]

theorem w973105 (a b q : P) {r₀ r₁ : ℝ} (h0 : 0 ≤ r₀) (h : r₀ < r₁) (h1 : r₁ ≤ 1) :
    ∃ r ∈ Set.Ioo r₀ r₁, DifferentiableAt ℝ (fun s => G.d q (G.w281695 a b s)) r := by
  have hsub : Set.Ioo r₀ r₁ ⊆ Set.Icc (0 : ℝ) 1 := fun s hs => ⟨h0.trans hs.1.le, hs.2.le.trans h1⟩
  have hlip : LipschitzOnWith ⟨G.d a b, G.w147118 a b⟩ (fun s => G.d q (G.w281695 a b s)) (Set.Ioo r₀ r₁) := by
    refine LipschitzOnWith.of_dist_le_mul fun s hs t ht => ?_
    have t1 := G.w707229 q (G.w281695 a b s) (G.w281695 a b t)
    have t2 := G.w707229 q (G.w281695 a b t) (G.w281695 a b s)
    rw [G.v866139 (G.w281695 a b t)] at t2
    rw [w517370 G a b (hsub hs) (hsub ht), mul_comm] at t1 t2
    rw [Real.dist_eq, Real.dist_eq, abs_le]
    exact ⟨(by linarith : -(G.d a b * |s - t|) ≤ _), (by linarith : _ ≤ G.d a b * |s - t|)⟩
  have hpos : MeasureTheory.volume (Set.Ioo r₀ r₁) ≠ 0 := by simpa using h
  obtain ⟨r, hr, hd⟩ := MeasureTheory.Measure.exists_mem_of_measure_ne_zero_of_ae hpos
    (MeasureTheory.ae_restrict_of_ae hlip.ae_differentiableWithinAt_of_mem_real)
  exact ⟨r, hr, (hd hr).differentiableAt (Ioo_mem_nhds hr.1 hr.2)⟩

end w668215

end w357961
