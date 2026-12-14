module

public import P.M40442
public import P.M89592
public import P.M70164
public import P.M15707
public import P.M69447

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace w920300.w614766

open w883580 w357961 w357961.w080701 w903466

private theorem w156876 {Y : Type*} [MetricSpace Y] [w903466 Y] [v767560 Y] (x y : Y) :
    w225675 (x ⊞₂ y) ≤ w225675 x + w225675 y := by
  have h1 := dist_triangle (x ⊞₂ y) x 0
  have h2 : dist (x ⊞₂ y) x = w225675 y := by rw [dist_comm, w809199]
  have h3 : w225675 (x ⊞₂ y) = dist (x ⊞₂ y) 0 := rfl
  have h4 : w225675 x = dist x 0 := rfl
  linarith

private theorem w764980 {Y : Type*} [MetricSpace Y] [w903466 Y] {a b : Y} {δ : ℝ}
    (h : dist a b ≤ δ) : |w225675 a ^ 2 - w225675 b ^ 2| ≤ δ * (2 * w225675 a + δ) := by
  have h1 : |w225675 a - w225675 b| ≤ δ := (abs_dist_sub_le a b 0).trans h
  have ha := w603083 a
  have hb := w603083 b
  have hδ : 0 ≤ δ := (abs_nonneg _).trans h1
  rw [show w225675 a ^ 2 - w225675 b ^ 2 = (w225675 a - w225675 b) * (w225675 a + w225675 b) by ring, abs_mul,
    abs_of_nonneg (by positivity : 0 ≤ w225675 a + w225675 b)]
  have h2 : w225675 a + w225675 b ≤ 2 * w225675 a + δ := by linarith [(abs_le.1 h1).1]
  exact mul_le_mul h1 h2 (by positivity) hδ

private theorem w785066 {T e δ ε : ℝ} (hT : 100 ≤ T) (he : e ≤ (T ^ 4)⁻¹) (w522544 : 0 ≤ δ)
    (hδ : δ ≤ (T ^ 4)⁻¹) (hε : ε ≤ (T ^ 4)⁻¹) :
    100 * e * T + 2 * (ε + 100 * e * T) + δ * (6 * √T + δ) ≤ 1 / T ∧ 200 * e * T + √T * δ ≤ 1 / T := by
  have w404670 : 0 < T := by linarith
  set y := (T ^ 4)⁻¹ with hy
  have hy0 : 0 < y := by positivity
  have hyT : y * T = (T ^ 3)⁻¹ := by
    rw [hy, show T ^ 4 = T ^ 3 * T by ring, mul_inv, mul_assoc, inv_mul_cancel₀ w404670.ne', mul_one]
  have w036682 : 309 * (T ^ 3)⁻¹ ≤ 1 / T := by
    rw [one_div, ← div_eq_mul_inv, div_le_iff₀ (by positivity), show T⁻¹ * T ^ 3 = T ^ 2 by
      field_simp]
    nlinarith
  have w941848 : √T ≤ T := by
    rw [Real.sqrt_le_left (by linarith)]
    nlinarith
  have w234203 := Real.sqrt_nonneg T
  have h1 : e * T ≤ y * T := mul_le_mul_of_nonneg_right he w404670.le
  have hy1 : y ≤ y * T := le_mul_of_one_le_right hy0.le (by linarith)
  have w315725 : y * y ≤ y * T := mul_le_mul_of_nonneg_left (by
    have : y ≤ 1 := by rw [hy]; exact inv_le_one_of_one_le₀ (one_le_pow₀ (by linarith))
    linarith) hy0.le
  have h3 : δ * (6 * √T + δ) ≤ y * (6 * T + y) :=
    mul_le_mul hδ (by linarith) (by positivity) hy0.le
  have h4 : √T * δ ≤ T * y := mul_le_mul w941848 hδ w522544 w404670.le
  constructor <;> nlinarith

private theorem w584179 {w : w883580.w178017} {s : w816080} {Q₀ q : ℕ} [NeZero Q₀] [NeZero q] {a : ℕ → ℝ → ℝ≥0}
    (J₀ : w.w514595 s Q₀ a) (B₀ : w131897 → ZMod Q₀) (X : w131897 → ZMod q) (hBX : w369767 (v908891 B₀ X))
    (w071167 : (q : ℝ) ≤ Q₀) (w463900 : Real.log Q₀ ≤ s.T / 2) {δ ε : ℝ}
    (hd : dist (J₀.Y (v156606 B₀ (w136914 X)) ⊞₂ w851296 w.A.tow058570 B₀)
      (w831599 X (J₀.Y (v156606 B₀ (w136914 X)) ⊞₂ w851296 w.A.tow058570 B₀) ⊞₂ w851296 w.A.tow058570 B₀) ≤ δ)
    (w346592 : w530770 (J₀.Y (v156606 B₀ (w136914 X))) (w851296 w.A.tow058570 B₀) ≤ ε) (hε : 0 ≤ ε) :
    |w225675 (w831599 X (J₀.Y (v156606 B₀ (w136914 X)) ⊞₂ w851296 w.A.tow058570 B₀)) ^ 2 - w081091 s.n a a| ≤
        100 * s.e * s.T + 2 * (ε + 100 * s.e * s.T) + δ * (6 * √s.T + δ) ∧
      w604244 s.n a - 200 * s.e * s.T - √s.T * δ ≤
        w530770 (w831599 X (J₀.Y (v156606 B₀ (w136914 X)) ⊞₂ w851296 w.A.tow058570 B₀)) (w851296 w.A.tow058570 X) ∧
      w530770 (w831599 X (J₀.Y (v156606 B₀ (w136914 X)) ⊞₂ w851296 w.A.tow058570 B₀)) (w851296 w.A.tow058570 X) ≤
        w530770 (J₀.Y (v156606 B₀ (w136914 X)) ⊞₂ w851296 w.A.tow058570 B₀) (w851296 w.A.tow058570 X) + √s.T * δ := by
  obtain ⟨hB, hX, hi⟩ := w250976.1 hBX
  obtain ⟨hV, w693917⟩ : w369767 (v156606 B₀ (w136914 X)) ∧ Indep (v156606 B₀ (w136914 X)) X :=
    Indep.w381272 hB hi fun c => Equiv.addRight (((c.val : ℕ) : ℤ) : ZMod Q₀)
  set V := v156606 B₀ (w136914 X) with w885043
  set u := J₀.Y V ⊞₂ w851296 w.A.tow058570 B₀ with hu
  set ζ := w831599 X u with hζ
  have hT := s.w487912
  have w404670 : 0 < s.T := by linarith
  have w941848 := Real.sqrt_nonneg s.T
  have hsq : √s.T ^ 2 = s.T := Real.sq_sqrt w404670.le
  have he := s.w126749
  have hδ : 0 ≤ δ := dist_nonneg.trans hd
  have w252779 : H B₀ = Real.log Q₀ := by rw [w369767.H hB, ZMod.card]
  have w674471 : H X = Real.log q := by rw [w369767.H hX, ZMod.card]
  have w094685 : (1 : ℝ) ≤ q := by exact_mod_cast NeZero.one_le
  have w563214 : 0 ≤ Real.log q := Real.log_nonneg w094685
  have w246316 : Real.log q ≤ Real.log Q₀ := Real.log_le_log (by linarith) w071167
  have hnB : w225675 (w851296 w.A.tow058570 B₀) ^ 2 = Real.log Q₀ := by rw [w761826 hB.1, w252779]
  have w755849 : w225675 (w851296 w.A.tow058570 X) ^ 2 = Real.log q := by rw [w761826 hX.1, w674471]
  have w597332 : v050344 X ζ := (w304560 (w140289 X).1 (w140289 X).2 u).1
  have w415921 : w530770 (w851296 w.A.tow058570 B₀) ζ = 0 := by
    have h := (w986775 hi (w386961 hB.1) w368836.w019281 (by rw [w360789]; exact w386961 hB.1)
      (w866599 hB.1) ((w140289 B₀).1.zero) ((w140289 X).1.zero) w597332).2.1
    simpa using h
  have hcomm : ζ ⊞₂ w851296 w.A.tow058570 B₀ = w851296 w.A.tow058570 B₀ ⊞₂ ζ := w661912 _ _
  have w854870 : w225675 (w851296 w.A.tow058570 B₀ ⊞₂ ζ) ^ 2 = Real.log Q₀ + w225675 ζ ^ 2 := by
    rw [w909958, w415921, hnB]; ring
  have w247376 : w225675 u ^ 2 = w225675 (J₀.Y V) ^ 2 + Real.log Q₀ + 2 * w530770 (J₀.Y V) (w851296 w.A.tow058570 B₀) := by
    rw [hu, w909958, hnB]
  have hd' : dist u (w851296 w.A.tow058570 B₀ ⊞₂ ζ) ≤ δ := by rw [← hcomm]; exact hd
  have hr := w764980 hd'
  rw [w854870] at hr
  have w513829 := J₀.w099495 w hV
  have w108903 := J₀.w847700 w hV
  have w800715 := J₀.w817524 w hV hB.1 (by rw [w252779]; linarith)
  have w116156 : w225675 (w851296 w.A.tow058570 B₀) ≤ √s.T := by
    rw [← Real.sqrt_sq (w603083 _), hnB]; exact Real.sqrt_le_sqrt (by linarith)
  have w472927 : w225675 (w851296 w.A.tow058570 X) ≤ √s.T := by
    rw [← Real.sqrt_sq (w603083 _), w755849]; exact Real.sqrt_le_sqrt (by linarith)
  have w916552 : w225675 u ≤ 3 * √s.T := by
    have := w156876 (J₀.Y V) (w851296 w.A.tow058570 B₀)
    rw [← hu] at this
    linarith
  have hr' : |w225675 u ^ 2 - (Real.log Q₀ + w225675 ζ ^ 2)| ≤ δ * (6 * √s.T + δ) :=
    hr.trans (mul_le_mul_of_nonneg_left (by linarith) hδ)
  refine ⟨?_, ?_, ?_⟩
  · rw [abs_le] at w513829 hr' ⊢
    constructor <;> linarith
  ·
    have hLP : Loc (v908891 B₀ X) := hBX.1
    have w190408 : w851296 w.A.tow058570 (v908891 B₀ X) = w851296 w.A.tow058570 B₀ ⊞₂ w851296 w.A.tow058570 X := (w878789 hi).1
    have w357872 : w851296 w.A.tow058570 (v908891 B₀ X) = w851296 w.A.tow058570 V ⊞₂ w851296 w.A.tow058570 X := by
      rw [← (w878789 w693917).1]
      refine w715882 (fun ω ω' h => ?_) (fun ω ω' h => ?_)
      · simp only [v908891, Prod.mk.injEq] at h ⊢
        refine ⟨?_, h.2⟩
        have h1 := h.1
        simp only [w885043, v156606, w136914] at h1
        rw [h.2] at h1
        exact add_right_cancel h1
      · simp only [v908891, Prod.mk.injEq] at h ⊢
        refine ⟨?_, h.2⟩
        simp only [w885043, v156606, w136914]
        rw [h.1, h.2]
    have w728137 : w530770 (w851296 w.A.tow058570 B₀ ⊞₂ ζ) (w851296 w.A.tow058570 B₀ ⊞₂ w851296 w.A.tow058570 X) = Real.log Q₀ + w530770 ζ (w851296 w.A.tow058570 X) := by
      have h2 : w521195 (w851296 w.A.tow058570 B₀ ⊞₂ w851296 w.A.tow058570 B₀) := by
        have h2' := (w386961 (W := w.A.tow058570) hB.1).smul 2
        have e2 : (2 : ℝ≥0) • w851296 w.A.tow058570 B₀ = w851296 w.A.tow058570 B₀ ⊞₂ w851296 w.A.tow058570 B₀ := by
          rw [show (2 : ℝ≥0) = 1 + 1 by norm_num, ← w224828, one_smul]
        rwa [e2] at h2'
      have h := (w986775 hi (w386961 hB.1) (w386961 hB.1) h2 (w866599 hB.1) (w866599 hB.1) w597332 (w866599 hX.1)).2.1
      rw [h, w206583, hnB]
    have w982678 : w530770 (w851296 w.A.tow058570 (v908891 B₀ X)) (w851296 w.A.tow058570 B₀) = Real.log Q₀ := by
      rw [w040912 hLP (fun ω ω' h => by simp only [v908891, Prod.mk.injEq] at h; exact h.1), w252779]
    have hsup : w530770 (w851296 w.A.tow058570 (v908891 B₀ X)) (J₀.Y V) + w530770 (w851296 w.A.tow058570 (v908891 B₀ X)) (w851296 w.A.tow058570 B₀) ≤
        w530770 (w851296 w.A.tow058570 (v908891 B₀ X)) u := w828581 _ _ _
    have w991722 := w828581 (J₀.Y V) (w851296 w.A.tow058570 V) (w851296 w.A.tow058570 X)
    have eA : w530770 (w851296 w.A.tow058570 (v908891 B₀ X)) (J₀.Y V) = w530770 (J₀.Y V) (w851296 w.A.tow058570 V ⊞₂ w851296 w.A.tow058570 X) := by rw [w044525, w357872]
    have w749115 := J₀.w535850 w hV
    have hJX := J₀.w817524 w hV hX.1 (by rw [w674471]; linarith)
    have w683593 : w225675 (w851296 w.A.tow058570 (v908891 B₀ X)) ≤ √s.T := by
      rw [w190408, ← Real.sqrt_sq (w603083 _), w909958, hnB, w755849, (w878789 hi).2]
      exact Real.sqrt_le_sqrt (by linarith)
    have w399197 := w366186 (w851296 w.A.tow058570 (v908891 B₀ X)) u (w851296 w.A.tow058570 B₀ ⊞₂ ζ)
    have w714000 : |w530770 (w851296 w.A.tow058570 (v908891 B₀ X)) u - w530770 (w851296 w.A.tow058570 (v908891 B₀ X)) (w851296 w.A.tow058570 B₀ ⊞₂ ζ)| ≤ √s.T * δ :=
      w399197.trans (mul_le_mul w683593 hd' dist_nonneg w941848)
    have w164545 : w530770 (w851296 w.A.tow058570 (v908891 B₀ X)) (w851296 w.A.tow058570 B₀ ⊞₂ ζ) = Real.log Q₀ + w530770 ζ (w851296 w.A.tow058570 X) := by
      rw [w044525, w190408, w728137]
    rw [abs_le] at w749115 w714000
    linarith [w749115.1, w714000.1]
  · have w329077 : w530770 (w851296 w.A.tow058570 B₀ ⊞₂ ζ) (w851296 w.A.tow058570 X) = w530770 ζ (w851296 w.A.tow058570 X) := w352282.w437832 hi (w386961 hB.1) (w866599 hB.1) w597332 (w866599 hX.1)
    have w399197 := w366186 (w851296 w.A.tow058570 X) u (w851296 w.A.tow058570 B₀ ⊞₂ ζ)
    have w714000 : |w530770 (w851296 w.A.tow058570 X) u - w530770 (w851296 w.A.tow058570 X) (w851296 w.A.tow058570 B₀ ⊞₂ ζ)| ≤ √s.T * δ :=
      w399197.trans (mul_le_mul w472927 hd' dist_nonneg w941848)
    rw [w044525 (w851296 w.A.tow058570 X) u, w044525 (w851296 w.A.tow058570 X) (w851296 w.A.tow058570 B₀ ⊞₂ ζ), w329077] at w714000
    rw [abs_le] at w714000
    linarith [w714000.1]

private theorem w502957 {T e δ : ℝ} (hT : 100 ≤ T) (he : e ≤ (T ^ 5)⁻¹) (w522544 : 0 ≤ δ)
    (hδ : δ ≤ (T ^ 4)⁻¹) : 100 * e * T ^ 2 + √T * δ ≤ 1 / T := by
  have w404670 : 0 < T := by linarith
  have w941848 : √T ≤ T := by
    rw [Real.sqrt_le_left (by linarith)]
    nlinarith
  have h1 : 100 * e * T ^ 2 ≤ 100 * (T ^ 5)⁻¹ * T ^ 2 := by gcongr
  have h2 : √T * δ ≤ T * (T ^ 4)⁻¹ := mul_le_mul w941848 hδ w522544 w404670.le
  have e1 : 100 * (T ^ 5)⁻¹ * T ^ 2 = 100 / T ^ 3 := by field_simp
  have e2 : T * (T ^ 4)⁻¹ = 1 / T ^ 3 := by field_simp
  have w694113 : 101 / T ^ 3 ≤ 1 / T := by
    rw [div_le_div_iff₀ (by positivity) w404670]
    nlinarith
  rw [e1] at h1
  rw [e2] at h2
  have : 100 / T ^ 3 + 1 / T ^ 3 = 101 / T ^ 3 := by ring
  linarith

private theorem w944687 (w : w883580.w178017) {s : w816080} {Q₀ q : ℕ} [NeZero Q₀] [NeZero q] {a : ℕ → ℝ → ℝ≥0}
    (J₀ : w.w514595 s Q₀ a) (B₀ : w131897 → ZMod Q₀) (X : w131897 → ZMod q) (hBX : w369767 (v908891 B₀ X))
    (hq : Real.log q ≤ s.T ^ 2) :
    w530770 (J₀.Y (v156606 B₀ (w136914 X)) ⊞₂ w851296 w.A.tow058570 B₀) (w851296 w.A.tow058570 X) ≤
      w604244 s.n a + 100 * s.e * s.T ^ 2 := by
  obtain ⟨hB, hX, hi⟩ := w250976.1 hBX
  obtain ⟨-, -, hi'⟩ := w250976.1 hBX.swap
  have hV : w369767 (v156606 B₀ (w136914 X)) :=
    (Indep.w381272 hB hi fun c => Equiv.addRight (((c.val : ℕ) : ℤ) : ZMod Q₀)).1
  obtain ⟨B, w561386, hoff⟩ := w369767.w503276 hX hi'
  have htop : B.top w.A.tow058570 = w851296 w.A.tow058570 X := w561386.top
  have w254702 : w225675 (B.top w.A.tow058570) ^ 2 ≤ s.T ^ 2 := by
    rw [htop, w761826 hX.1, w369767.H hX, ZMod.card]
    exact hq
  have h1 := J₀.w390090 w hV B w254702
  have w339905 : B.top w.A.tow058570 ⊞₂ B.v480196 w.A.tow058570 = 0 := B.w224517
  have h2 := w828581 (J₀.Y (v156606 B₀ (w136914 X)) ⊞₂ w851296 w.A.tow058570 B₀) (B.top w.A.tow058570)
    (B.v480196 w.A.tow058570)
  rw [w339905, w087532, htop] at h2
  have h3 := w828581 (B.v480196 w.A.tow058570) (J₀.Y (v156606 B₀ (w136914 X))) (w851296 w.A.tow058570 B₀)
  have h4 : w530770 (w851296 w.A.tow058570 B₀) (B.v480196 w.A.tow058570) = 0 := by
    have hk : w560912.w746031 (B.top w.A.tow058570) (B.v480196 w.A.tow058570) (w851296 w.A.tow058570 B₀) :=
      w036615.w043260 (v050344.v187697 (w866599 hB.1) hoff)
    have h5 := (w560912.w880964.w584887 B.w224517 _).1 hk
    have h0 : w530770 (w851296 w.A.tow058570 B₀) (w851296 w.A.tow058570 X) = 0 := (w878789 hi).2
    rw [htop] at h5
    linarith
  rw [w044525 (B.v480196 w.A.tow058570) (J₀.Y (v156606 B₀ (w136914 X))),
    w044525 (B.v480196 w.A.tow058570) (w851296 w.A.tow058570 B₀), h4,
    w044525 (B.v480196 w.A.tow058570)] at h3
  linarith

theorem w958357 (hS : w416668) :
    ∃ c : ℕ, ∀ (w : w883580.w178017) (s : w816080) (g : w566519) (q₀ l L m : ℕ) (a : ℕ → ℝ → ℝ≥0) (q : ℕ) [NeZero q],
      w192698 c s g q₀ l L m a q →
      ∀ (Q₀ : ℕ) [NeZero Q₀], (q : ℝ) * s.T ^ c ≤ Q₀ → Real.log Q₀ ≤ s.T / 2 →
      ∀ (J₀ : w.w514595 s Q₀ a) (B₀ : w131897 → ZMod Q₀) (X : w131897 → ZMod q), w369767 (v908891 B₀ X) →
        |w225675 (w831599 X (J₀.Y (v156606 B₀ (w136914 X)) ⊞₂ w851296 w.A.tow058570 B₀)) ^ 2 - w081091 s.n a a| ≤ 1 / s.T ∧
        |w530770 (w831599 X (J₀.Y (v156606 B₀ (w136914 X)) ⊞₂ w851296 w.A.tow058570 B₀)) (w851296 w.A.tow058570 X) - w604244 s.n a| ≤
          1 / s.T ∧
        w.v090508 (w831599 X (J₀.Y (v156606 B₀ (w136914 X)) ⊞₂ w851296 w.A.tow058570 B₀)) (s.G ^ 10) (s.G ^ 10) (1 / s.T) := by
  obtain ⟨cS, hSt⟩ := w091379 hS 4
  obtain ⟨cF, hFi⟩ := w920300.v476208.w868051 hS 4
  refine ⟨cS + cF + 20, ?_⟩
  intro w s g q₀ l L m a q _ w181343 Q₀ _ hQ w119461 J₀ B₀ X hBX
  have hT := s.w487912
  have w857782 : (1 : ℝ) ≤ s.T := by linarith
  have w462571 : ∀ j, j ≤ cS + cF + 20 → s.T ^ j ≤ s.T ^ (cS + cF + 20) := fun j hj => pow_le_pow_right₀ w857782 hj
  have w190203 : (0 : ℝ) ≤ q := Nat.cast_nonneg _
  have w871645 : ∀ j, j ≤ cS + cF + 20 → (q : ℝ) * s.T ^ j ≤ Q₀ := fun j hj =>
    (mul_le_mul_of_nonneg_left (w462571 j hj) w190203).trans hQ
  have hd := hSt w s g q₀ l L m a q (w181343.mono (by omega)) Q₀ (w871645 cS (by omega)) w119461 J₀ B₀ X hBX
  obtain ⟨hR, hG, hq₀, w474728, w717807, hL, hm, hst, hle, hon, w054873, hq, w142431⟩ := w181343
  have hβ : 1 ≤ g.β := (one_le_pow₀ w857782).trans hR.2.2.2.1
  have w813904 : 1 ≤ g.β * s.T := one_le_mul_of_one_le_of_one_le hβ w857782
  have w346592 := hFi w s g (w111917.mono (by omega) hR) ((pow_le_pow_right₀ w813904 (by omega)).trans hG) q₀ hq₀ w474728
    l L w717807 hL a m hm hst hle hon w054873 q
    ((mul_le_mul_of_nonneg_left (w462571 cF (by omega)) (by positivity)).trans hq) Q₀ (w871645 10 (by omega)) w119461
    J₀ B₀ X hBX
  have he : s.e ≤ (s.T ^ (cS + cF + 20))⁻¹ := hR.1.1
  have w337467 : s.e ≤ (s.T ^ 5)⁻¹ := he.trans (inv_anti₀ (by positivity) (w462571 5 (by omega)))
  have w908112 : s.e ≤ (s.T ^ 4)⁻¹ :=
    w337467.trans (inv_anti₀ (by positivity) (pow_le_pow_right₀ w857782 (by omega)))
  have w071167 : (q : ℝ) ≤ Q₀ := (le_mul_of_one_le_right w190203 (one_le_pow₀ w857782)).trans hQ
  obtain ⟨hn, hlo, w974735⟩ := w584179 J₀ B₀ X hBX w071167 w119461 hd w346592 (by positivity)
  have w796052 : Real.log q ≤ s.T ^ 2 := by nlinarith
  have w952903 := w944687 w J₀ B₀ X hBX w796052
  obtain ⟨w612963, w361049⟩ := w785066 hT w908112 (by positivity) le_rfl le_rfl
  have w169450 := w502957 hT w337467 (by positivity) le_rfl
  refine ⟨hn.trans w612963, abs_le.2 ⟨by linarith, by linarith⟩, ?_⟩
  have w784110 : s.T ^ 20 ≤ s.G :=
    (pow_le_pow_left₀ (by linarith) (le_mul_of_one_le_left (by linarith) hβ) 20).trans
      ((pow_le_pow_right₀ w813904 (by omega)).trans hG)
  have w441559 : s.e ≤ (s.T ^ 2)⁻¹ :=
    w337467.trans (inv_anti₀ (by positivity) (pow_le_pow_right₀ w857782 (by omega)))
  exact w920300.w539263.w218620 w s w784110 w441559 w119461 J₀ B₀ X hBX

end w920300.w614766
