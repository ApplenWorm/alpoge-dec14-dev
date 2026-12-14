module

public import P.M64211
import P.M58648
import P.M86073
import P.M14695

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w357961
universe u

namespace v767560
variable {X : Type*} [MetricSpace X] [v767560 X]

theorem w265641 (q : ℕ) (x : (Fin q → Bool) → X) :
    ∑ s, dist (x s) (x fun i => !s i) ^ 2 ≤
      ∑ s, ∑ i, dist (x s) (x (Function.update s i (!s i))) ^ 2 :=
  w555814 x
theorem w837217 {G : Type} [Group G] [Fintype G] [MulAction G X] [IsIsometricSMul G X] (y : X)
    (n : ℕ) :
    (∑ g : Fin (n + 1) → G, dist (w901257 (fun k => if h : k < n + 1 then g ⟨k, h⟩ • y else y) n)
      (proj (MulAction.fixedPoints G X) y) ^ 2) / (Fintype.card G : ℝ) ^ (n + 1)
      ≤ dist y (proj (MulAction.fixedPoints G X) y) ^ 2 / (n + 1) :=
  w885225 y n
theorem w813468 {K : Set X} (h : w248633 K) (u y : X) :
    dist u (proj K y) ^ 2 ≤ dist u (proj K u) ^ 2 + dist u y ^ 2 := by
  have hq := (w158376 h y).2 (proj K u) (w441289 h u)
  have w540136 := w098123 u y (proj K u) (proj K y)
  have hb : dist (proj K u) (proj K y) ≤ dist u y := by
    simpa [dist_comm] using (w576907 h).dist_le_mul u y
  rw [dist_comm (proj K y) (proj K u)] at hq
  nlinarith [sq_nonneg (dist u y - dist (proj K u) (proj K y)), dist_comm y (proj K u)]
theorem w820849 {r : Type} [DecidableEq r] {K : Finset r → Set X} (h : w063982 K) (y : X)
    (S T : Finset r) :
    dist y (proj (K (S ∩ T)) y) ^ 2 ≤ dist y (proj (K S) y) ^ 2 + dist y (proj (K T) y) ^ 2 := by
  have hb := h.w441289 S T (proj (K T) y) (w441289 (h.cc T) y)
  have h1 := w655158 (h.cc (S ∩ T)) y hb
  have h2 := w813468 (h.cc S) y (proj (K T) y)
  exact (pow_le_pow_left₀ dist_nonneg h1 2).trans h2
theorem w561878 {γ : ℝ≥0 → X} {c : ℝ} (h : w375085 γ c) : w496661 (w427330 γ) :=
  h.w472059
theorem w042361 {x y : ℕ → X} {r : ℝ} (n : ℕ) (h : ∀ i ≤ n, dist (x i) (y i) ≤ r) :
    dist (w901257 x n) (w901257 y n) ≤ r := by
  induction n with
  | zero => exact h 0 le_rfl
  | succ n ih =>
    rw [w562676, w562676]
    have hm := w260941 n
    refine (w232291 _ _ _ _ hm).trans ?_
    have a := ih fun i hi => h i (by omega)
    have b := h (n + 1) le_rfl
    nlinarith [hm.1, hm.2]
theorem w134811 {K : Set X} (hK : w258758 K) {x : ℕ → X} (n : ℕ) (h : ∀ i ≤ n, x i ∈ K) :
    w901257 x n ∈ K := by
  induction n with
  | zero => exact h 0 le_rfl
  | succ n ih =>
    rw [w562676]
    exact hK _ (ih fun i hi => h i (by omega)) _ (h (n + 1) le_rfl) _ (w260941 n)
theorem w724632 {Y : Type*} [MetricSpace Y] [v767560 Y] {f : X → Y} (hf : Isometry f)
    (x : ℕ → X) (n : ℕ) :
    f (w901257 x n) = w901257 (fun i => f (x i)) n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [w562676, w562676, w318740 hf _ _ (w260941 n), ih]
theorem w474567 {x : ℕ → X} {p : X} {r : ℝ} (n : ℕ) (hr : ∀ i ≤ n, dist (x i) p ≤ r)
    (h : ∀ i < n, dist (w901257 x i) p ^ 2 + dist p (x (i + 1)) ^ 2 ≤
      dist (w901257 x i) (x (i + 1)) ^ 2) :
    dist (w901257 x n) p ^ 2 ≤ r ^ 2 / (n + 1) := by
  induction n with
  | zero =>
    simpa [w901257] using pow_le_pow_left₀ dist_nonneg (hr 0 le_rfl) 2
  | succ n ih =>
    have hD := ih (fun i hi => hr i (by omega)) fun i hi => h i (by omega)
    have hs := w860143 (w260941 n) (h n (by omega))
    have hu := pow_le_pow_left₀ dist_nonneg (hr (n + 1) le_rfl) 2
    rw [w562676]
    have := w052058 n hD (hs.trans (by gcongr))
    simpa using this
end v767560

end w357961
