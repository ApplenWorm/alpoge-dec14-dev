module

public import P.M82827
import P.M01877
import P.M41432

@[expose] public section

open Finset Filter Topology

namespace w357961

namespace Flat
open v174784 v174784.w826420 v816579.v601317 Real
variable {V : Type} [Fintype V] [Nonempty V]

omit [Nonempty V] in
private theorem w873811 (y : V → v297605) : w844658 y = w772680 (Set.range y) := by
  simp only [w844658, w772680, w963258]

private theorem w428859 (y : V → v297605) (θ : ℝ) :
    v928440 (Set.range fun v => -y v) θ = v928440 (Set.range y) (θ + π) := by
  have h : ∀ v, w295566 θ (-y v) = w295566 (θ + π) (y v) := fun v => by
    rw [w579733, ← zero_sub, w491865, w525639, zero_sub]
  exact le_antisymm (w275308 fun v => h v ▸ w859311 y v _)
    (w275308 fun v => h v ▸ w859311 (fun v => -y v) v θ)

theorem w975064 (y : V → v297605) : w844658 (fun v => -y v) = w844658 y := by
  have h := w795693 (v192681 y) π
  have hc := w738403 y
  rw [intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable _ _) (hc.intervalIntegrable _ _)] at h
  rw [w873811, w873811, w772680]
  simp only [w428859]
  rw [intervalIntegral.integral_comp_add_right (v928440 (Set.range y)), zero_add,
    show 2 * π + π = π + π + π by ring, ← h]
  ring

private noncomputable def w717044 (y : V → v297605) (δ : ℝ) (q : V × Bool × Bool) : v297605 :=
  y q.1 + !₂[if q.2.1 then δ else -δ, if q.2.2 then δ else -δ]

omit [Nonempty V] in
private theorem w217187 (y : V → v297605) {δ : ℝ} (hδ : 0 ≤ δ) (v : V) (θ : ℝ) :
    w295566 θ (y v) + δ ≤ v928440 (Set.range (w717044 y δ)) θ := by
  refine le_trans ?_ (w859311 (w717044 y δ) (v, decide (0 ≤ cos θ), decide (0 ≤ sin θ)) θ)
  have habs : ∀ x : ℝ, (if decide (0 ≤ x) then δ else -δ) * x = δ * |x| := fun x => by
    by_cases hx : 0 ≤ x
    · simp [hx, abs_of_nonneg hx]
    · simp [hx, abs_of_neg (not_le.1 hx)]
  have w313712 : 1 ≤ |cos θ| + |sin θ| := by
    have h1 : cos θ ^ 2 ≤ |cos θ| := by
      rw [← sq_abs, sq]
      exact mul_le_of_le_one_left (abs_nonneg _) (abs_cos_le_one θ)
    have h2 : sin θ ^ 2 ≤ |sin θ| := by
      rw [← sq_abs, sq]
      exact mul_le_of_le_one_left (abs_nonneg _) (abs_sin_le_one θ)
    linarith [cos_sq_add_sin_sq θ]
  rw [w717044, w781505, w731891, habs, habs]
  linarith [mul_le_mul_of_nonneg_left w313712 hδ]

private theorem w245630 (y : V → v297605) {δ : ℝ} (hδ : 0 ≤ δ) :
    w772680 (Set.range (w717044 y δ)) ≤ w772680 (Set.range y) + π * (2 * δ) := by
  have hle : ∀ (b : Bool) (x : ℝ), |x| ≤ 1 → (if b then δ else -δ) * x ≤ δ := fun b x hx => by
    have h1 := mul_le_mul_of_nonneg_left (abs_le.1 hx).1 hδ
    have h2 := mul_le_mul_of_nonneg_left (abs_le.1 hx).2 hδ
    split_ifs <;> linarith
  refine w350755 (v192681 _) (v192681 y) 0 _ fun θ => w275308 fun q => ?_
  rw [w717044, w781505, w731891, w525639]
  linarith [w859311 y q.1 θ, hle q.2.1 _ (abs_cos_le_one θ), hle q.2.2 _ (abs_sin_le_one θ)]

theorem w330497 (y : V → v297605) {ε : ℝ} (hε : 0 < ε) : ∃ (n : ℕ) (v : ℕ → v297605),
    Set.range y ⊆ convexHull ℝ (v '' Set.Iic n) ∧
    ∑ i ∈ range n, dist (v i) (v (i + 1)) + dist (v n) (v 0) ≤ 2 * (w844658 y + ε) := by
  have hδ : 0 < ε / (2 * π) := div_pos hε two_pi_pos
  obtain ⟨n, p, hclosed, w329077, w752278⟩ := w353478 (w717044 y (ε / (2 * π))) hδ
  refine ⟨n, p, ?_, ?_⟩
  · rintro _ ⟨v, rfl⟩
    refine w995838 ((Set.finite_Iic n).image p) fun θ => ?_
    obtain ⟨i, hi, h⟩ := w752278 θ
    exact ⟨p i, ⟨i, hi, rfl⟩, by linarith [w217187 y hδ.le v θ]⟩
  · have h1 := w299327 (v192681 _) w329077
    have h2 := w245630 y hδ.le
    rw [show π * (2 * (ε / (2 * π))) = ε by field_simp] at h2
    simp only [dist_comm (p _) (p (_ + 1)), dist_eq_norm (p (_ + 1))]
    rw [hclosed, dist_self, w873811]
    linarith

private theorem w252509 (y : V → v297605) (θ : ℝ) : ∃ q : V × V,
    v928440 (Set.range y) θ + v928440 (Set.range y) (θ + π) = 2 * w295566 θ (midpoint ℝ (y q.1) (-y q.2)) := by
  obtain ⟨P, hP, -⟩ := w084357 y
  obtain ⟨u, hu⟩ := (hP θ).1
  obtain ⟨v, w573381⟩ := (hP (θ + π)).1
  refine ⟨(u, v), ?_⟩
  rw [(hP θ).v576076, (hP (θ + π)).v576076, ← hu, ← w573381, w579733, midpoint_eq_smul_add, w477001,
    ← sub_eq_add_neg (y u), w491865, invOf_eq_inv]
  ring

omit [Fintype V] [Nonempty V] in
private theorem w457872 {n : ℕ} (e : Fin n → v297605) (b : Fin n → Bool) (θ : ℝ) :
    4 * w295566 θ (-(∑ i, (1 / 4 : ℝ) • e i) + ∑ i, (if b i then (1 / 2 : ℝ) • e i else 0)) ≤
      ∑ i, |w295566 θ (e i)| := by
  have hsum : ∀ f : Fin n → v297605, w295566 θ (∑ i, f i) = ∑ i, w295566 θ (f i) := fun f =>
    map_sum (⟨⟨w295566 θ, w525639 θ⟩, w781505 θ⟩ : v297605 →+ ℝ) f univ
  rw [neg_add_eq_sub, w491865, hsum, hsum, ← sum_sub_distrib, mul_sum]
  refine sum_le_sum fun i _ => ?_
  split_ifs
  · rw [w477001, w477001]
    linarith [le_abs_self (w295566 θ (e i))]
  · rw [w477001, w525639]
    linarith [neg_le_abs (w295566 θ (e i))]

theorem w751588 (y : V → v297605) {ε : ℝ} (hε : 0 < ε) : ∃ (n : ℕ) (c : v297605) (s : Fin n → v297605),
    (∀ b : Fin n → Bool, c + ∑ i, (if b i then s i else 0) ∈
      convexHull ℝ (Set.range fun p : V × V => midpoint ℝ (y p.1) (-y p.2))) ∧ w844658 y - ε ≤ ∑ i, ‖s i‖ := by
  obtain ⟨n, p, hclosed, w329077, w752278⟩ := w353478 y (div_pos hε pi_pos)
  let e : ℕ → v297605 := fun i => p (i + 1) - p i
  refine ⟨n, -(∑ i : Fin n, (1 / 4 : ℝ) • e i), fun i => (1 / 2 : ℝ) • e i, fun b => ?_, ?_⟩
  · refine w995838 (Set.finite_range _) fun θ => ?_
    obtain ⟨q, hq⟩ := w252509 y θ
    have h1 := w457872 (fun i : Fin n => e i) b θ
    rw [Fin.sum_univ_eq_sum_range (fun i => |w295566 θ (e i)|)] at h1
    exact ⟨_, ⟨q, rfl⟩, by linarith [w329077 θ]⟩
  · have hlen := w419640 (v192681 y) (n := n) (e := e) (δ := 4 * (ε / π)) fun φ => by
      obtain ⟨i, hi, h1⟩ := w752278 φ
      obtain ⟨j, hj, h2⟩ := w752278 (φ + π)
      have h3 := w403559 (fun i => w295566 φ (p i)) (congrArg _ hclosed) hi hj
      rw [w579733] at h2
      simp only [e, w491865]
      linarith [le_abs_self (w295566 φ (p i) - w295566 φ (p j))]
    rw [show π * (4 * (ε / π)) / 2 = 2 * ε by field_simp; ring] at hlen
    simp only [norm_smul, Real.norm_eq_abs, abs_one_div, abs_two, ← mul_sum]
    rw [Fin.sum_univ_eq_sum_range (fun i => ‖e i‖), w873811]
    linarith

end Flat

end w357961
