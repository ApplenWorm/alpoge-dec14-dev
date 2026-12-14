module
public import P.M86838
public import P.M69373
public import P.M01645

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace w920300.v359527.w134787
open w883580 w357961 w357961.w080701 w903466 v767560 w920300.w047857 w920300.v795985

variable {p : ℕ} [Fact p.Prime] {W : w630197 p} [W.IsDense] {D : v873289 W}

theorem w728349 (S : w357961.w560388.w911996 D) (hW : w883580.w356041) (hp : 7 ≤ p) {r n : ℕ} (hr : 1 ≤ r)
    (hpr : r < p) (hn : 1 ≤ n) {ϖ : ℝ≥0} (hϖ : 0 < ϖ) {f : ℝ → ℕ} (hf : w533285 p n ϖ f) {δ : ℝ} (hδ : 0 ≤ δ)
    (hδ1 : δ ≤ 1)
    (w248363 : ∀ k ≤ r, w838105 δ (w883580.Cone.v896483 S n (w687120 r k (w313887 r (r - k) k f))) (v475459 S n ϖ r 0 f))
    (h0 : ∀ E : w131897 → Fin (r + 1) → ZMod (p ^ n), w369767 E → w225675 (w962033 (v475459 S n ϖ r 0 f E)) ≤ δ)
    {E : w131897 → Fin (r + 1) → ZMod (p ^ n)} (hE : w369767 E) :
    dist (v475459 S n ϖ r 0 f E) (w883580.Cone.v896483 S n (w229600 r f) E) ≤
      100 * (r + 1) * (δ + √(δ * (r * w225675 (w851296 W E) + r * √((r + 1) * n * Real.log p) + r + 1))) := by
  have hsq := w920300.v359527.w902409 S hW hp hr hpr hn hϖ hf hδ w248363 h0 hE
  have hhk : w225675 (v475459 S n ϖ r 0 f E) ≤ w225675 (w883580.Cone.v896483 S n (w229600 r f) E) +
      dist (v475459 S n ϖ r 0 f E) (w883580.Cone.v896483 S n (w229600 r f) E) := by
    show dist (v475459 S n ϖ r 0 f E) 0 ≤ dist (w883580.Cone.v896483 S n (w229600 r f) E) 0 +
      dist (v475459 S n ϖ r 0 f E) (w883580.Cone.v896483 S n (w229600 r f) E)
    linarith [dist_triangle (v475459 S n ϖ r 0 f E) (w883580.Cone.v896483 S n (w229600 r f) E) 0]
  have w625586 : w225675 (w883580.Cone.v896483 S n (w229600 r f) E) ≤ 6 * r * √((r + 1) * n * Real.log p) := by
    have h := w883580.Cone.w555798 S (A := w229600 r f) (fun α => w920300.v795985.w813479 hf α)
      (ϱ := 6 * (r : ℝ≥0)) ?_ hE
    · simp only [Fintype.card_fin] at h
      push_cast at h
      exact h
    · intro α μ _
      simp only [w229600]
      split_ifs
      · have w911673 : 5 * r + (r - ((α : ℕ) + 0)) - ((α : ℕ) + 0 + 1 - f μ) ≤ 6 * r := by omega
        exact_mod_cast w911673
      · positivity
  set d := dist (v475459 S n ϖ r 0 f E) (w883580.Cone.v896483 S n (w229600 r f) E) with hd
  set M := w225675 (w883580.Cone.v896483 S n (w229600 r f) E) with hM
  set w523590 := w225675 (w851296 W E) with hFn
  set R := √((r + 1) * n * Real.log p) with hR
  set G := (r : ℝ) * w523590 + r * R + r + 1 with hG
  have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  have w575952 : 0 ≤ w523590 := w903466.w603083 _
  have w221876 : 0 ≤ R := Real.sqrt_nonneg _
  have w579870 : 0 ≤ d := dist_nonneg
  have w736210 : 0 ≤ G := by positivity
  have ha0 : 0 ≤ 10 * ((r : ℝ) + 1) * δ := by positivity
  set a := 10 * ((r : ℝ) + 1) * δ with ha
  set b := a * (10 * r * w523590 + 2 * M + (r + 1) * δ) with hb
  have h1 : d ^ 2 ≤ a * d + b := by
    have := mul_le_mul_of_nonneg_left hhk ha0
    nlinarith
  have hs : 10 * r * w523590 + 2 * M + (r + 1) * δ ≤ 12 * G := by
    have : ((r : ℝ) + 1) * δ ≤ (r : ℝ) + 1 := by nlinarith
    have : 10 * (r : ℝ) * w523590 ≤ 12 * (r * w523590) := by nlinarith [mul_nonneg hr0 w575952]
    nlinarith [mul_nonneg hr0 w221876]
  have w055743 : 0 ≤ b := by
    have : 0 ≤ M := w903466.w603083 _
    positivity
  have hq : d ≤ a + √b := by
    by_contra hc
    push_neg at hc
    have w718680 := Real.sqrt_nonneg b
    have w886000 := Real.sq_sqrt w055743
    nlinarith [mul_pos (lt_of_le_of_lt (add_nonneg ha0 w718680) hc) (sub_pos.2 hc),
      mul_nonneg w718680 (sub_nonneg.2 (le_trans (le_add_of_nonneg_left ha0) hc.le))]
  have hb' : b ≤ (100 * ((r : ℝ) + 1)) ^ 2 * (δ * G) := by
    have e1 : b ≤ a * (12 * G) := mul_le_mul_of_nonneg_left hs ha0
    have e2 : 0 ≤ δ * G := mul_nonneg hδ w736210
    have w694113 : 120 * ((r : ℝ) + 1) ≤ (100 * ((r : ℝ) + 1)) ^ 2 := by nlinarith
    calc b ≤ a * (12 * G) := e1
      _ = 120 * ((r : ℝ) + 1) * (δ * G) := by rw [ha]; ring
      _ ≤ (100 * ((r : ℝ) + 1)) ^ 2 * (δ * G) := mul_le_mul_of_nonneg_right w694113 e2
  have w718680 : √b ≤ 100 * ((r : ℝ) + 1) * √(δ * G) := by
    calc √b ≤ √((100 * ((r : ℝ) + 1)) ^ 2 * (δ * G)) := Real.sqrt_le_sqrt hb'
      _ = 100 * ((r : ℝ) + 1) * √(δ * G) := by
        rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
  have w824370 : a ≤ 100 * ((r : ℝ) + 1) * δ := by rw [ha]; nlinarith
  calc d ≤ a + √b := hq
    _ ≤ 100 * ((r : ℝ) + 1) * δ + 100 * ((r : ℝ) + 1) * √(δ * G) := add_le_add w824370 w718680
    _ = 100 * (r + 1) * (δ + √(δ * (r * w523590 + r * R + r + 1))) := by rw [hG]; ring

end w920300.v359527.w134787
