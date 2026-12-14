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
  simp [w844658, w772680, w963258]

theorem w975064 (y : V → v297605) : w844658 (fun v => -y v) = w844658 y := by
  have h θ : v928440 (Set.range fun v => -y v) θ = v928440 (Set.range y) (θ + π) := by
    simp [w963258, cos_add_pi, sin_add_pi]
  rw [w873811, w873811, w772680, w772680]
  simp_rw [h]
  rw [intervalIntegral.integral_comp_add_right (v928440 (Set.range y)), zero_add, add_comm (2 * π),
    (w073624 _).intervalIntegral_add_eq π 0, zero_add]

private noncomputable def w717044 (y : V → v297605) (δ : ℝ) (q : V × Bool × Bool) : v297605 :=
  y q.1 + !₂[if q.2.1 then δ else -δ, if q.2.2 then δ else -δ]

omit [Nonempty V] in
private theorem w217187 (y : V → v297605) {δ : ℝ} (hδ : 0 ≤ δ) (v : V) (θ : ℝ) :
    w295566 θ (y v) + δ ≤ v928440 (Set.range (w717044 y δ)) θ := by
  have key (x : ℝ) : (if decide (0 ≤ x) then δ else -δ) * x = δ * |x| := by
    by_cases h : 0 ≤ x
    · simp [h, abs_of_nonneg h]
    · simp [h, abs_of_neg (not_le.mp h)]
  have h1 : 1 ≤ |cos θ| + |sin θ| := by
    nlinarith [sq_abs (cos θ), sq_abs (sin θ), sin_sq_add_cos_sq θ, abs_nonneg (cos θ),
      abs_nonneg (sin θ)]
  have := w859311 (w717044 y δ) (v, decide (0 ≤ cos θ), decide (0 ≤ sin θ)) θ
  simp only [w717044, w781505, w731891, key] at this
  nlinarith

private theorem w245630 (y : V → v297605) {δ : ℝ} (hδ : 0 ≤ δ) :
    w772680 (Set.range (w717044 y δ)) ≤ w772680 (Set.range y) + π * (2 * δ) := by
  refine w350755 (v192681 _) (v192681 y) 0 (2 * δ) fun θ => ?_
  have hb (b : Bool) (x : ℝ) (hx : |x| ≤ 1) : (if b then δ else -δ) * x ≤ δ := by
    cases b <;> simp <;> nlinarith [(abs_le.mp hx).1, (abs_le.mp hx).2]
  refine w275308 fun q => ?_
  simp only [w717044, w781505, w731891, w525639]
  linarith [w859311 y q.1 θ, hb q.2.1 _ (abs_cos_le_one θ), hb q.2.2 _ (abs_sin_le_one θ)]

theorem w330497 (y : V → v297605) {ε : ℝ} (hε : 0 < ε) : ∃ (n : ℕ) (v : ℕ → v297605),
    Set.range y ⊆ convexHull ℝ (v '' Set.Iic n) ∧
    ∑ i ∈ range n, dist (v i) (v (i + 1)) + dist (v n) (v 0) ≤ 2 * (w844658 y + ε) := by
  have hδ : 0 ≤ ε / (2 * π) := by positivity
  obtain ⟨n, p, hpn, w329077, w752278⟩ :=
    w353478 (w717044 y (ε / (2 * π))) (by positivity : 0 < ε / (2 * π))
  refine ⟨n, p, ?_, ?_⟩
  · rintro _ ⟨v, rfl⟩
    refine w995838 ((Set.finite_Iic n).image p) fun θ => ?_
    obtain ⟨i, hi, h⟩ := w752278 θ
    exact ⟨p i, ⟨i, hi, rfl⟩, by linarith [w217187 y hδ v θ]⟩
  · have hs : ∑ i ∈ range n, dist (p i) (p (i + 1)) = ∑ i ∈ range n, ‖p (i + 1) - p i‖ :=
      sum_congr rfl fun i _ => by rw [dist_comm, dist_eq_norm]
    have e : π * (2 * (ε / (2 * π))) = ε := by field_simp
    rw [hpn, dist_self, add_zero, w873811, hs]
    linarith [w245630 y hδ, w299327 (v192681 _) w329077]

private theorem w252509 (y : V → v297605) (θ : ℝ) : ∃ q : V × V,
    v928440 (Set.range y) θ + v928440 (Set.range y) (θ + π) =
      2 * w295566 θ (midpoint ℝ (y q.1) (-y q.2)) := by
  obtain ⟨P, hP, -⟩ := w084357 y
  obtain ⟨⟨u, hu⟩, -⟩ := hP θ
  obtain ⟨⟨w, hw⟩, -⟩ := hP (θ + π)
  refine ⟨(u, w), ?_⟩
  rw [(hP θ).v576076, (hP (θ + π)).v576076, ← hu, ← hw, w579733]
  simp [w295566, midpoint_eq_smul_add]
  ring

omit [Fintype V] [Nonempty V] in
private theorem w457872 {n : ℕ} (e : Fin n → v297605) (b : Fin n → Bool) (θ : ℝ) :
    4 * w295566 θ (-(∑ i, (1 / 4 : ℝ) • e i) + ∑ i, (if b i then (1 / 2 : ℝ) • e i else 0)) ≤
      ∑ i, |w295566 θ (e i)| := by
  let L : v297605 →+ ℝ := AddMonoidHom.mk' (w295566 θ) (w781505 θ)
  have hL (p : v297605) : w295566 θ p = L p := rfl
  have h (i : Fin n) : 4 * w295566 θ (if b i then (1 / 2 : ℝ) • e i else 0) -
      4 * w295566 θ ((1 / 4 : ℝ) • e i) ≤ |w295566 θ (e i)| := by
    split_ifs <;> simp only [w477001, w525639] <;>
      linarith [le_abs_self (w295566 θ (e i)), neg_le_abs (w295566 θ (e i))]
  refine le_trans (le_of_eq ?_) (sum_le_sum fun i _ => h i)
  simp only [hL, map_add, map_neg, map_sum]
  rw [sum_sub_distrib, ← mul_sum, ← mul_sum]
  ring

theorem w751588 (y : V → v297605) {ε : ℝ} (hε : 0 < ε) :
    ∃ (n : ℕ) (c : v297605) (s : Fin n → v297605),
    (∀ b : Fin n → Bool, c + ∑ i, (if b i then s i else 0) ∈
      convexHull ℝ (Set.range fun p : V × V => midpoint ℝ (y p.1) (-y p.2))) ∧
      w844658 y - ε ≤ ∑ i, ‖s i‖ := by
  obtain ⟨n, p, hpn, w329077, w752278⟩ := w353478 y (by positivity : 0 < ε / π)
  set e : Fin n → v297605 := fun i => p (i + 1) - p i
  have hsum (f : v297605 → ℝ) : ∑ i, f (e i) = ∑ i ∈ range n, f (p (i + 1) - p i) :=
    Fin.sum_univ_eq_sum_range (fun i => f (p (i + 1) - p i)) n
  refine ⟨n, -(∑ i, (1 / 4 : ℝ) • e i), fun i => (1 / 2 : ℝ) • e i, fun b => ?_, ?_⟩
  · refine w995838 (Set.finite_range _) fun θ => ?_
    obtain ⟨q, hq⟩ := w252509 y θ
    refine ⟨_, ⟨q, rfl⟩, ?_⟩
    have := w457872 e b θ
    rw [hsum fun x => |w295566 θ x|] at this
    linarith [w329077 θ]
  · have hw (φ : ℝ) : 2 * (v928440 (Set.range y) φ + v928440 (Set.range y) (φ + π)) ≤
        ∑ i ∈ range n, |w295566 φ (p (i + 1) - p i)| + 4 * (ε / π) := by
      obtain ⟨i, hi, h1⟩ := w752278 φ
      obtain ⟨j, hj, h2⟩ := w752278 (φ + π)
      have := w403559 (fun k => w295566 φ (p k)) (congrArg (w295566 φ) hpn) hi hj
      simp only [← w491865, w579733] at this h2
      linarith [le_abs_self (w295566 φ (p i - p j)), w491865 φ (p i) (p j)]
    have e2 : π * (4 * (ε / π)) / 2 = 2 * ε := by field_simp; ring
    simp only [norm_smul, ← mul_sum, hsum (‖·‖), w873811]
    norm_num
    linarith [w419640 (v192681 y) hw]

end Flat

end w357961
