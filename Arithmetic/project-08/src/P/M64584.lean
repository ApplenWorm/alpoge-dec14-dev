module
public import P.M10717

@[expose] public section

namespace w387988.w875162.w683573

open w351061 Real Matrix
open scoped Classical

noncomputable def w873577 (Λ : PeriodPair) (p : ℕ) (t s : ℂ) : Fin 2 → ℂ :=
  ![Λ.ω₁ / 2 + t * Λ.ω₁ / p, Λ.ω₂ / 2 + (t + s) * Λ.ω₂ / p]

def w763298 (Λ : PeriodPair) (p : ℕ) (l Y : ℝ) (ω : ℂ) (S : ℂ → ℂ)
    (G : (Fin 2 → ZMod p) → ℂ → ℂ) : Prop :=
  (∀ t, S (t + 1) = S t) ∧ (∀ t, ‖t‖ ≤ 1 / (8 * l) → (8 * l) ^ (-(12 * l * Y)) ≤ ‖S t‖) ∧ ∀ a,
    AnalyticOnNhd ℂ (G a) {t | |t.im| ≤ Y + 1} ∧ ∀ t : ℂ, |t.im| ≤ Y + 1 →
      ‖G a t‖ ≤ (p / ‖Λ.ω₁‖) ^ 2 * Real.exp (150 * l * Y ^ 2) ∧
      (ω / 2 + t * ω / p + w030968 Λ a ∉ Λ.lattice →
        G a t = S t * Λ.weierstrassP (ω / 2 + t * ω / p + w030968 Λ a))

noncomputable def w257886 {p : ℕ} [NeZero p] (G G' : (Fin 2 → ZMod p) → ℂ → ℂ)
    (c : Matrix (Fin 2) (Fin 2) (ZMod p) → ℂ) (t s : ℂ) : ℂ :=
  ∑ m, c m * (G (m 0) t * G' (m 1) (t + s))

noncomputable def w320787 (l : ℝ) (T : ℕ) : ℕ := 2 * ⌈l ^ 2 * T / l ^ 7⌉₊ + 1

noncomputable def w547258 (p N T : ℕ) (l w : ℝ) : ℝ :=
  p ^ 4 * (N * 2 ^ T * Real.exp l) * ((p / w) ^ 2 * Real.exp (150 * l * (l ^ 7) ^ 2)) ^ 2 + 1

noncomputable def w778386 (p N T : ℕ) (l w : ℝ) : ℝ :=
  5 * (2 * T : ℕ) * (60 * w320787 l T * Real.exp (-(3 * l ^ 2 * T)) +
      30 * w547258 p N T l w * Real.exp (-π * w320787 l T * l ^ 7)) +
    4 * w547258 p N T l w * Real.exp (-l ^ 2) ^ (2 * T)

noncomputable def w094463 (p T : ℕ) (l : ℝ) : ℝ := Real.exp (-l ^ 2) / (p * (T + 1) * Real.exp (l / 100))

def w716615 : Prop :=
  ∀ (F : (Fin 2 → ℂ) → ℂ) (x : Fin 2 → ℂ) (k : ℕ), AnalyticAt ℂ F x →
    (∀ a ≤ k, iteratedDeriv k (fun t : ℂ => F (x + t • (![1, (a : ℂ)] : Fin 2 → ℂ))) 0 = 0) →
      ∀ v, iteratedDeriv k (fun t : ℂ => F (x + t • v)) 0 = 0

def w028707 : Prop :=
  ∀ (p : ℕ) [NeZero p] (Λ : PeriodPair) (c : Matrix (Fin 2) (Fin 2) (ZMod p) → ℂ) (z : Fin 2 → ℂ),
    (∀ (i : Fin 2) (a : Fin 2 → ZMod p), z i + w030968 Λ a ∉ Λ.lattice) → AnalyticAt ℂ (w233411 Λ c) z

def w596284 : Prop :=
  ∀ (p : ℕ) [NeZero p] (Λ : PeriodPair) (i : Fin 2) (u : ℂ) (a : Fin 2 → ZMod p), Odd p →
    w707386 Λ → ‖u‖ ≤ 1 / 4 →
      ![Λ.ω₁, Λ.ω₂] i / 2 + u * ![Λ.ω₁, Λ.ω₂] i / p + w030968 Λ a ∉ Λ.lattice

def w562031 : Prop :=
  ∀ (f : ℂ → ℂ) (R B : ℝ) (k : ℕ), 0 < R → DifferentiableOn ℂ f (Metric.closedBall 0 R) →
    (∀ z ∈ Metric.closedBall (0 : ℂ) R, ‖f z‖ ≤ B) → ‖iteratedDeriv k f 0‖ ≤ k.factorial * B / R ^ k

def w675278 : Prop :=
  ∀ (Φ : ℂ → ℂ → ℂ) (Y M ε r : ℝ) (n₁ n₂ : ℕ), Odd n₁ → 1 ≤ Y → 1 ≤ n₂ → 0 < r → r ≤ 1 / 2 →
    (∀ s : ℂ, ‖s‖ ≤ 1 → AnalyticOnNhd ℂ (fun t => Φ t s) {t | |t.im| ≤ Y}) →
    (∀ t : ℂ, |t.im| ≤ Y → AnalyticOnNhd ℂ (Φ t) (Metric.closedBall 0 1)) →
    (∀ t s : ℂ, |t.im| ≤ Y → ‖s‖ ≤ 1 → Φ (t + 1) s = Φ t s ∧ ‖Φ t s‖ ≤ M) →
    (∀ i < n₁, ∀ j < n₂,
      ‖Φ ((i : ℕ) / n₁) (r * Complex.exp (2 * π * Complex.I * (j : ℕ) / n₂))‖ ≤ ε) →
    ∀ t s : ℂ, |t.im| ≤ 1 / n₁ → ‖s‖ ≤ r →
      ‖Φ t s‖ ≤ 5 * n₂ * (60 * n₁ * ε + 30 * M * Real.exp (-π * n₁ * Y)) + 4 * M * r ^ n₂

def w417892 : Prop := w955934 → w680348 → w675278

def w558164 : Prop :=
  ∀ (p : ℕ) [NeZero p] (Λ : PeriodPair) (l Y : ℝ) (S : ℂ → ℂ) (G : (Fin 2 → ZMod p) → ℂ → ℂ)
    (i : Fin 2), 0 ≤ Y → w763298 Λ p l Y (![Λ.ω₁, Λ.ω₂] i) S G →
      ∀ a (t : ℂ), |t.im| ≤ Y + 1 → G a (t + 1) = G (a + Pi.single i 1) t

def w059002 : Prop :=
  ∀ (p : ℕ) [NeZero p] (Λ : PeriodPair) (l Y B : ℝ) (S S' : ℂ → ℂ)
    (G G' : (Fin 2 → ZMod p) → ℂ → ℂ) (c : Matrix (Fin 2) (Fin 2) (ZMod p) → ℂ), 0 ≤ Y →
    w763298 Λ p l Y Λ.ω₁ S G → w763298 Λ p l Y Λ.ω₂ S' G' → (∀ m, c (m + 1) = c m) →
    (∀ m, ‖c m‖ ≤ B) →
    (∀ s : ℂ, ‖s‖ ≤ 1 → AnalyticOnNhd ℂ (fun t => w257886 G G' c t s) {t | |t.im| ≤ Y}) ∧
    (∀ t : ℂ, |t.im| ≤ Y → AnalyticOnNhd ℂ (w257886 G G' c t) (Metric.closedBall 0 1)) ∧
    ∀ t s : ℂ, |t.im| ≤ Y → ‖s‖ ≤ 1 → w257886 G G' c (t + 1) s = w257886 G G' c t s ∧
      ‖w257886 G G' c t s‖ ≤ p ^ 4 * B * ((p / ‖Λ.ω₁‖) ^ 2 * Real.exp (150 * l * Y ^ 2)) ^ 2

def w020986 : Prop := w558164 → w059002

def w060992 : Prop :=
  ∀ (p : ℕ) [NeZero p] (Λ : PeriodPair) (l Y : ℝ) (S S' : ℂ → ℂ) (G G' : (Fin 2 → ZMod p) → ℂ → ℂ)
    (c : Matrix (Fin 2) (Fin 2) (ZMod p) → ℂ) (t s : ℂ), Odd p → w707386 Λ → 0 ≤ Y →
    w763298 Λ p l Y Λ.ω₁ S G → w763298 Λ p l Y Λ.ω₂ S' G' → ‖t‖ ≤ 1 / 4 → ‖t + s‖ ≤ 1 / 4 →
      w257886 G G' c t s = S t * S' (t + s) * w233411 Λ c (w873577 Λ p t s)

def w755515 : Prop := w596284 → w060992

def w062456 : Prop :=
  ∀ (p : ℕ) [NeZero p] (Λ : PeriodPair) (c : Matrix (Fin 2) (Fin 2) (ZMod p) → ℂ) (S S' : ℂ → ℂ)
    (Φ : ℂ → ℂ → ℂ) (a k n : ℕ) (r R E σ : ℝ), Odd p → w707386 Λ → 1 ≤ n → 0 < R → 0 < σ →
    r ≤ 1 / n → r ≤ 1 / 4 → p * (a + 1) * R ≤ r * ‖Λ.ω₁‖ →
    (∀ t : ℂ, ‖t‖ ≤ r → σ ≤ ‖S t‖ ∧ σ ≤ ‖S' t‖) →
    (∀ t s : ℂ, |t.im| ≤ 1 / n → ‖s‖ ≤ r → ‖Φ t s‖ ≤ E) →
    (∀ t s : ℂ, ‖t‖ ≤ 1 / 4 → ‖t + s‖ ≤ 1 / 4 →
      Φ t s = S t * S' (t + s) * w233411 Λ c (w873577 Λ p t s)) →
      ‖w919860 Λ c ![1, (a : ℕ)] k‖ ≤ k.factorial * E / (σ ^ 2 * R ^ k)

def w229251 : Prop := w028707 → w596284 → w562031 → w062456

def w861475 : Prop :=
  ∀ (p N T : ℕ) (l w : ℝ), 3 ≤ p → 10 ^ 8 ≤ l → 0 < w → w⁻¹ ≤ Real.exp (l / 100) →
    (p : ℝ) ≤ Real.exp (l / 100) → l ^ 15 ≤ T → T ≤ p ^ 2 → N ≤ p ^ 4 → T ^ 2 ≤ 10 ^ 13 * N →
      (5 * w547258 p N T l w / Real.exp (-(3 * l ^ 2 * T))) ^ (2 * (w320787 l T * (2 * T))) <
        ((2 ^ T : ℕ) + 1 : ℝ) ^ N

def w044407 : Prop :=
  ∀ (p N T : ℕ) (l w : ℝ), 3 ≤ p → 10 ^ 8 ≤ l → 0 < w → w⁻¹ ≤ Real.exp (l / 100) →
    (p : ℝ) ≤ Real.exp (l / 100) → l ^ 15 ≤ T → T ≤ p ^ 2 → N ≤ p ^ 4 →
      Real.exp (-l ^ 2) ≤ 1 / w320787 l T ∧ Real.exp (-l ^ 2) ≤ 1 / (8 * l) ∧ ∀ k < T,
        k.factorial * w778386 p N T l w /
            (((8 * l) ^ (-(12 * l * l ^ 7))) ^ 2 * w094463 p T l ^ k) < Real.exp (-(l ^ 2 * T / 10))

def w048146 : Prop :=
  ∀ (p : ℕ) [NeZero p] (Λ : PeriodPair) (N T : ℕ) (l : ℝ) (S S' : ℂ → ℂ)
    (G G' : (Fin 2 → ZMod p) → ℂ → ℂ) (c : Matrix (Fin 2) (Fin 2) (ZMod p) → ℂ),
    3 ≤ p → Odd p → 10 ^ 8 ≤ l → w707386 Λ → ‖Λ.ω₁‖⁻¹ ≤ Real.exp (l / 100) →
    (p : ℝ) ≤ Real.exp (l / 100) → l ^ 15 ≤ T → T ≤ p ^ 2 → N ≤ p ^ 4 →
    w763298 Λ p l (l ^ 7) Λ.ω₁ S G → w763298 Λ p l (l ^ 7) Λ.ω₂ S' G' →
    (∀ m, c (m + 1) = c m) → (∀ m, ‖c m‖ ≤ N * 2 ^ T * Real.exp l) →
    (∀ i < w320787 l T, ∀ j < 2 * T, ‖w257886 G G' c ((i : ℕ) / w320787 l T)
        (Real.exp (-l ^ 2) * Complex.exp (2 * π * Complex.I * (j : ℕ) / (2 * T : ℕ)))‖ ≤
          Real.exp (-(3 * l ^ 2 * T))) →
    ∀ a ≤ T, ∀ k < T, ‖w919860 Λ c ![1, (a : ℕ)] k‖ < Real.exp (-(l ^ 2 * T / 10))

def w333632 : Prop :=
  w675278 → w059002 → w060992 → w062456 → w044407 → w048146

def w220389 : Prop :=
  w716615 → w028707 → w596284 → w596909 → w059002 →
    w861475 → w048146 → w344697 → w970739

end w387988.w875162.w683573
