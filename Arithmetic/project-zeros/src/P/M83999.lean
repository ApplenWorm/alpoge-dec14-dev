module

public import P.M51174

@[expose] public section

open Finset Filter Topology

namespace w357961

namespace w668215
variable {P : Type}

theorem w583735 (F : v412880 P) {x y : P} (h : F.d x y = 0) (w : P) : F.d x w = F.d y w := by
  linarith [F.w707229 x y w, F.w707229 y x w, F.v866139 x y]

theorem w894271 (F : v412880 P) {x y : P} (h : F.d x y = 0) (w : P) : F.d w x = F.d w y := by
  rw [F.v866139 w x, F.v866139 w y, w583735 F h]

theorem w062871 (F : v412880 P) {x y : P} {b : ℝ} (hb : 0 ≤ b) (h : F.d x y ^ 2 ≤ b ^ 2) :
    F.d x y ≤ b :=
  (pow_le_pow_iff_left₀ (F.w147118 x y) hb two_ne_zero).1 h

theorem w196699 (F : v412880 P) {x v c : P} {r : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 1)
    (h₁ : F.d x c = r * F.d x v)
    (h₂ : F.d c v = (1 - r) * F.d x v) (z : P) : F.d c z ≤ (1 - r) * F.d x z + r * F.d v z := by
  have h1 := F.w707229 x v z
  have h2 := F.w707229 v x z
  have hab : (F.d x z - F.d v z) ^ 2 ≤ F.d x v ^ 2 := by
    nlinarith [F.v866139 v x, F.w147118 x v]
  have hr' : 0 ≤ 1 - r := sub_nonneg.2 hr.2
  refine w062871 F (by nlinarith [F.w147118 x z, F.w147118 v z, hr.1]) ?_
  nlinarith [F.v990159 hr h₁ h₂ z, mul_nonneg (mul_nonneg hr.1 hr') (sub_nonneg.2 hab)]

variable (G : w615083 P)

theorem w087353 (p q : P) {r : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 1) :
    G.d p (G.w281695 p q r) = r * G.d p q :=
  (G.w765257 p q r hr).1

theorem w631648 (p q : P) {r : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 1) :
    G.d (G.w281695 p q r) q = (1 - r) * G.d p q :=
  (G.w765257 p q r hr).2

theorem w132621 (p q : P) : G.d (G.w281695 p q 0) p = 0 := by
  rw [G.v866139, w087353 G p q ⟨le_rfl, zero_le_one⟩, zero_mul]

theorem w339728 (p q : P) {r : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 1) (z : P) :
    G.d (G.w281695 p q r) z ^ 2 ≤
      (1 - r) * G.d p z ^ 2 + r * G.d q z ^ 2 - r * (1 - r) * G.d p q ^ 2 :=
  G.v990159 hr (w087353 G p q hr) (w631648 G p q hr) z

theorem w164988 {p q c : P} {r : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 1)
    (h₁ : G.d p c ≤ r * G.d p q)
    (h₂ : G.d c q ≤ (1 - r) * G.d p q) : G.d c (G.w281695 p q r) = 0 := by
  have hr' : 0 ≤ 1 - r := sub_nonneg.2 hr.2
  have s₁ := pow_le_pow_left₀ (G.w147118 p c) h₁ 2
  have s₂ := pow_le_pow_left₀ (G.w147118 c q) h₂ 2
  have h := w339728 G p q hr c
  rw [G.v866139 q c] at h
  rw [G.v866139]
  nlinarith [mul_le_mul_of_nonneg_left s₁ hr', mul_le_mul_of_nonneg_left s₂ hr.1,
    G.w147118 (G.w281695 p q r) c]

theorem w517370 (p q : P) {r s : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 1)
    (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    G.d (G.w281695 p q r) (G.w281695 p q s) = |r - s| * G.d p q := by
  have h := w339728 G p q hr (G.w281695 p q s)
  rw [w087353 G p q hs, G.v866139 q, w631648 G p q hs] at h
  refine le_antisymm (w062871 _ (mul_nonneg (abs_nonneg _) (G.w147118 p q)) ?_) ?_
  · rw [mul_pow, sq_abs]
    linarith
  · rw [← abs_of_nonneg (G.w147118 p q), ← abs_mul, sub_mul,
      ← w087353 G p q hr, ← w087353 G p q hs]
    have := G.w707229 p (G.w281695 p q s) (G.w281695 p q r)
    have := G.w707229 p (G.w281695 p q r) (G.w281695 p q s)
    have := G.v866139 (G.w281695 p q s) (G.w281695 p q r)
    exact abs_sub_le_iff.2 ⟨by linarith, by linarith⟩

theorem w253327 (p q q' : P) {r : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 1) :
    G.d (G.w281695 p q r) (G.w281695 p q' r) ≤ r * G.d q q' := by
  have h₁ := w339728 G p q hr (G.w281695 p q' r)
  have h₂ := w339728 G p q' hr q
  rw [w087353 G p q' hr, G.v866139 q] at h₁
  rw [G.v866139 q' q] at h₂
  refine w062871 _ (mul_nonneg hr.1 (G.w147118 q q')) ?_
  nlinarith [mul_le_mul_of_nonneg_left h₂ hr.1]

theorem w605217 (p p' q : P) {r : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 1) :
    G.d (G.w281695 p q r) (G.w281695 p' q r) ≤ (1 - r) * G.d p p' := by
  have hr' : 0 ≤ 1 - r := sub_nonneg.2 hr.2
  have h₁ := w339728 G p q hr (G.w281695 p' q r)
  have h₂ := w339728 G p' q hr p
  rw [G.v866139 q, w631648 G p' q hr, G.v866139 p] at h₁
  rw [G.v866139 p' p, G.v866139 q p] at h₂
  refine w062871 _ (mul_nonneg hr' (G.w147118 p p')) ?_
  nlinarith [mul_le_mul_of_nonneg_left h₂ hr']

theorem w510065 (p q p' q' : P) {r : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 1) :
    G.d (G.w281695 p q r) (G.w281695 p' q' r) ≤ (1 - r) * G.d p p' + r * G.d q q' := by
  linarith [G.w707229 (G.w281695 p q r) (G.w281695 p q' r) (G.w281695 p' q' r), w253327 G p q q' hr,
    w605217 G p p' q' hr]

theorem w335284 (a b q : P) :
    ConvexOn ℝ (Set.Icc (0 : ℝ) 1) fun s => G.d q (G.w281695 a b s) := by
  refine ⟨convex_Icc 0 1, fun x hx y hy α β hα hβ hαβ => ?_⟩
  have ht := convex_Icc (0 : ℝ) 1 hx hy hα hβ hαβ
  simp only [smul_eq_mul] at ht ⊢
  obtain rfl : α = 1 - β := by linarith
  have h := w196699 G.tov412880 (x := G.w281695 a b x) (v := G.w281695 a b y)
    (c := G.w281695 a b ((1 - β) * x + β * y)) ⟨hβ, by linarith⟩ ?_ ?_ q
  · rwa [G.v866139 q, G.v866139 q, G.v866139 q]
  · rw [w517370 G a b hx ht, w517370 G a b hx hy,
      show x - ((1 - β) * x + β * y) = β * (x - y) by ring, abs_mul, abs_of_nonneg hβ, mul_assoc]
  · rw [w517370 G a b ht hy, w517370 G a b hx hy,
      show (1 - β) * x + β * y - y = (1 - β) * (x - y) by ring, abs_mul, abs_of_nonneg hα,
      mul_assoc]

theorem w973105 (a b q : P) {r₀ r₁ : ℝ} (h0 : 0 ≤ r₀) (h : r₀ < r₁)
    (h1 : r₁ ≤ 1) :
    ∃ r ∈ Set.Ioo r₀ r₁, DifferentiableAt ℝ (fun s => G.d q (G.w281695 a b s)) r := by
  have hI : Set.Ioo r₀ r₁ ⊆ Set.Icc (0 : ℝ) 1 := fun s hs => ⟨h0.trans hs.1.le, hs.2.le.trans h1⟩
  have hL : LipschitzOnWith ⟨G.d a b, G.w147118 a b⟩ (fun s => G.d q (G.w281695 a b s))
      (Set.Ioo r₀ r₁) := by
    refine LipschitzOnWith.of_dist_le_mul fun s hs t ht => ?_
    rw [Real.dist_eq, Real.dist_eq]
    change _ ≤ G.d a b * |s - t|
    rw [mul_comm, ← w517370 G a b (hI hs) (hI ht)]
    have := G.w707229 q (G.w281695 a b t) (G.w281695 a b s)
    have := G.w707229 q (G.w281695 a b s) (G.w281695 a b t)
    have := G.v866139 (G.w281695 a b t) (G.w281695 a b s)
    exact abs_sub_le_iff.2 ⟨by linarith, by linarith⟩
  obtain ⟨r, hr, hd⟩ := MeasureTheory.Measure.exists_mem_of_measure_ne_zero_of_ae
    (by simp [h] : MeasureTheory.volume (Set.Ioo r₀ r₁) ≠ 0)
    ((MeasureTheory.ae_restrict_iff' measurableSet_Ioo).2 hL.ae_differentiableWithinAt_of_mem_real)
  exact ⟨r, hr, hd.differentiableAt (isOpen_Ioo.mem_nhds hr)⟩

end w668215

end w357961
