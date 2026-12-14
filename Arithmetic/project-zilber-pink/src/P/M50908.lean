module

public import P.M24947
import P.M18710

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w357961.w080701
open w903466 w936444
variable {K : Type} [Field K] [Infinite K] {M : w322504.{0} K} {ι : Type} [Fintype ι]
variable [Nonempty ι] (hM : M.v296260 = 1) {ν : ι → K} {ϑ : ℝ≥0} {r : ℕ} {π : ℝ} {z : ι → M.F}
omit [Nonempty ι] in
theorem w624974 (σ) : 0 ≤ w180564 hM ν ϑ r z σ := by
  by_cases h : Function.Injective (ν ∘ σ)
  · rw [w483694 hM h]; exact mul_nonneg (sq_nonneg _) (w523666 _)
  · rw [w250438 hM h]
omit [Nonempty ι] in
theorem w498170 (σ s) : w032032 (w784210 hM ν ϑ r z σ s) (r * ϑ) := w885450 hM σ s
omit [Nonempty ι] in
theorem w889539 (σ s s') : w225675 (w784210 hM ν ϑ r z σ s) = w225675 (w784210 hM ν ϑ r z σ s') := by
  by_cases h : Function.Injective (ν ∘ σ)
  · refine (pow_left_inj₀ (w603083 _) (w603083 _) two_ne_zero).1 ?_
    rw [w518840 hM h, w518840 hM h, w690643 hM h, w690643 hM h, w427783,
      w427783]
  · rw [w798093 hM h, w798093 hM h]
omit [Nonempty ι] in
theorem w537885 (w370961 : 0 < ϑ) {σ : Fin (2 * r) → ι} (h : Function.Injective (ν ∘ σ))
    (z₀ u : M.F) (h₀ : w322661 z₀ ϑ (r * ϑ))
    (hu : ∀ i a, w530770 (w560912.v777704 ((z i).step a)) u = w530770 (w560912.v777704 (z₀.step a)) u) (s : K) :
    w530770 z₀ u ≤ w530770 (w784210 hM ν ϑ r z σ s) u := by
  have key : ∑ v : Fin (2 * r), w530770 (w560912.v777704 (z₀.step (((v : ℕ) + 1 - r) * ϑ))) u ≤
      w530770 ((v539520 hM h (w501155 ϑ r z σ)).v892529 (s, 1)) u :=
    (Finset.sum_congr rfl fun v _ => (hu (σ v) _).symm).trans_le
      (w904492.v585129 (w609962 (ν ∘ σ) h (w501155 ϑ r z σ)) (s, 1) (w420380 s) u)
  have := mul_le_mul_of_nonneg_left key ϑ.coe_nonneg
  rw [w880064 w370961 h₀ u, w044525 _ u, w116472 hM h, w044525 u]
  exact (add_le_add_iff_left _).2 this
omit [Nonempty ι] in
theorem w592073 (w370961 : 0 < ϑ) {σ : Fin (2 * r) → ι} (h : Function.Injective (ν ∘ σ))
    (z₀ : M.F) (h₀ : w322661 z₀ ϑ (r * ϑ)) (hu : ∀ i a, val ((z i).step a) = val (z₀.step a))
    (s : K) : (w784210 hM ν ϑ r z σ s).v463997 = z₀.v463997 := by
  have w326395 : val (⊤ : M.Sub Unit) = 1 := hM
  have e := w880064 w370961 h₀ (w560912.v777704 ⊤)
  simp only [w560912.w229852, inf_top_eq, w560912.w489059, w326395] at e
  rw [w044525, w560912.w226703, w560912.w120078, one_mul] at e
  rw [w690643 hM h, e, mul_one]
  exact congrArg _ (congrArg _ (Finset.sum_congr rfl fun v _ => hu (σ v) _))
private theorem w949211 {c : ℝ} (hc : c ≤ 80) (hπ₀ : 0 ≤ π) (hπ : 80 * r ^ 3 * π ≤ 1) :
    4 * r * (ϑ : ℝ) ^ 2 + c * r ^ 4 * π * ϑ ^ 2 ≤ 5 * r * ϑ ^ 2 := by
  have := Nat.cast_nonneg (α := ℝ) r
  nlinarith [mul_nonneg (mul_nonneg (sub_nonneg.2 hc) (mul_nonneg (pow_nonneg this 4) hπ₀))
    (sq_nonneg (ϑ : ℝ)), mul_nonneg (mul_nonneg this (sub_nonneg.2 hπ)) (sq_nonneg (ϑ : ℝ))]
private theorem w303803 {m : ℕ} (hm₀ : m ≠ 0) (hm : m ≤ 3) (hπ₀ : 0 ≤ π)
    (hπ : 80 * r ^ 3 * π ≤ 1) : 80 * r ^ m * π ≤ 1 := by
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · simp [hm₀]
  · have : (r : ℝ) ^ m ≤ r ^ 3 := pow_le_pow_right₀ (by exact_mod_cast hr) hm
    nlinarith
private theorem w028071 (hπ₀ : 0 ≤ π) (hπ : 80 * r ^ 3 * π ≤ 1) : 2 * r * π ≤ 1 := by
  have := w303803 one_ne_zero (by norm_num) hπ₀ hπ
  rw [pow_one] at this
  nlinarith [mul_nonneg (Nat.cast_nonneg r) hπ₀]
theorem w417896 (w370961 : 0 < ϑ) (hν : v234420 ν π) (hπ : 80 * r ^ 3 * π ≤ 1)
    (hz : ∀ i, w322661 (z i) ϑ (r * ϑ)) :
    (𝔼 σ : Fin (2 * r) → ι, (w225675 (w784210 hM ν ϑ r z σ 0) ^ 2 -
      (𝔼 i, w530770 (z i) (w784210 hM ν ϑ r z σ (ν i))) + w180564 hM ν ϑ r z σ)) ≤ 5 * r * ϑ ^ 2 :=
  (w209186 hM w370961 hν hz).trans (w949211 (by norm_num) (w501337 hν) hπ)
theorem w148281 (L : w326873 M hM) (w370961 : 0 < ϑ) (hν : v234420 ν π) (hπ : 80 * r ^ 3 * π ≤ 1)
    (hz : ∀ i, w322661 (z i) ϑ (r * ϑ)) {ξ : w560912 L.S} (hξ : L.v210510 ν ϑ z ξ) :
    ∃ err : (Fin (2 * r) → ι) → ℝ, (∀ σ, 0 ≤ err σ) ∧ (𝔼 σ, err σ) ≤ 5 * r * ϑ ^ 2 ∧
      ∀ σ, Function.Injective (ν ∘ σ) → ∀ s,
        dist (w784210 hM ν ϑ r z σ s) (L.w649606 s ξ) ^ 2 ≤ err σ := by
  have hπ₀ := w501337 hν
  obtain ⟨err, p, m, d⟩ := w106504 w370961 hν (w028071 hπ₀ hπ) hz hξ
  exact ⟨err, p, m.trans (w949211 (by norm_num) hπ₀ hπ), d⟩
section Compare
variable {N : w322504.{0} K} (hN : N.v296260 = 1) (φ : M.tov747052.Hom N.tov747052)
  (hφ : ∀ A : M.Sub Unit, w322504.w553964 (M := N) (φ.app Unit A) = w322504.w553964 A)
omit [Infinite K] in
private theorem w265018 (x y : M.F) :
    dist (w322504.w842033 φ hφ x) (w322504.w842033 φ hφ y) = dist x y :=
  (w322504.w483992 φ hφ).dist_eq x y
omit [Fintype ι] [Nonempty ι] in
private theorem w488499 (w370961 : 0 < ϑ) {σ : Fin (2 * r) → ι} (h : Function.Injective (ν ∘ σ))
    (s : K) : w784210 hN ν ϑ r (fun i => w322504.w842033 φ hφ (z i)) σ s =
      w322504.w842033 φ hφ (w784210 hM ν ϑ r z σ s) := by
  rw [w619757 hN h, w619757 hM h, v539520,
    w904492.w052004 φ hφ (w609962 (ν ∘ σ) h (w501155 ϑ r z σ)) _ rfl
      (fun v => (w560912.w051598 _ _ _ _).symm), ← w322504.w919229]
  exact w560912.ext (funext fun a => rfl)
omit [Field K] [Infinite K] in
private theorem w284972 (hν : v234420 ν π) (hπ : 80 * r ^ 3 * π ≤ 1)
    {f : (Fin (2 * r) → ι) → ℝ} {B : ℝ} (hB : 0 < B) (h₀ : ∀ σ, 0 ≤ f σ) (hf : (𝔼 σ, f σ) ≤ B) :
    ∃ σ, Function.Injective (ν ∘ σ) ∧ f σ ≤ 2 * B := by
  by_contra! w713276
  have low : ∀ σ, 2 * B - 2 * B * w757149 ν σ ≤ f σ := fun σ => by
    by_cases h : Function.Injective (ν ∘ σ)
    · simp [w757149, h, (w713276 σ h).le]
    · simp [w757149, h, h₀ σ]
  have e := Finset.expect_le_expect (s := Finset.univ) fun σ _ => low σ
  simp only [Finset.expect_sub_distrib, ← Finset.mul_expect, Fintype.expect_const] at e
  have b := mul_le_mul_of_nonneg_left (w494879 (r := r) hν) hB.le
  have c := mul_le_mul_of_nonneg_left (w303803 two_ne_zero (by norm_num) (w501337 hν) hπ)
    hB.le
  nlinarith
private theorem w963020 (L : w326873 M hM) (L' : w326873 N hN) (w370961 : 0 < ϑ)
    (hν : v234420 ν π) (hπ : 80 * r ^ 3 * π ≤ 1) (hr : 0 < r) (hz : ∀ i, w322661 (z i) ϑ (r * ϑ))
    (hz' : ∀ i, w322661 (w322504.w842033 φ hφ (z i)) ϑ (r * ϑ)) {ξ : w560912 L.S} {w005195 : w560912 L'.S}
    (hξ : L.v210510 ν ϑ z ξ) (w474137 : L'.v210510 ν ϑ (fun i => w322504.w842033 φ hφ (z i)) w005195) (s : K) :
    dist (w322504.w842033 φ hφ (L.w649606 s ξ)) (L'.w649606 s w005195) ≤ 7 * √r * ϑ := by
  obtain ⟨e₁, p₁, m₁, d₁⟩ := w148281 hM L w370961 hν hπ hz hξ
  obtain ⟨e₂, p₂, m₂, d₂⟩ := w148281 hN L' w370961 hν hπ hz' w474137
  have hB : (0 : ℝ) < 10 * r * ϑ ^ 2 := by
    have : (0 : ℝ) < ϑ := w370961
    have : (0 : ℝ) < r := by exact_mod_cast hr
    positivity
  obtain ⟨σ, hσ, hf⟩ := w284972 hν hπ hB (f := fun σ => e₁ σ + e₂ σ)
    (fun σ => add_nonneg (p₁ σ) (p₂ σ)) (by simp only [Finset.expect_add_distrib]; linarith)
  have a₁ := d₁ σ hσ s
  have a₂ := d₂ σ hσ s
  rw [w488499 hM hN φ hφ w370961 hσ s] at a₂
  have w881442 := dist_triangle (w322504.w842033 φ hφ (L.w649606 s ξ))
    (w322504.w842033 φ hφ (w784210 hM ν ϑ r z σ s)) (L'.w649606 s w005195)
  rw [w265018, dist_comm (L.w649606 s ξ)] at w881442
  have hS : (7 * √(r : ℝ) * ϑ) ^ 2 = 49 * r * ϑ ^ 2 := by
    rw [mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]; ring
  refine w881442.trans (abs_le_of_sq_le_sq' ?_
    (mul_nonneg (mul_nonneg (by norm_num) (Real.sqrt_nonneg _)) ϑ.coe_nonneg)).2
  rw [hS]
  nlinarith [sq_nonneg (dist (w784210 hM ν ϑ r z σ s) (L.w649606 s ξ) -
    dist (w322504.w842033 φ hφ (w784210 hM ν ϑ r z σ s)) (L'.w649606 s w005195))]
end Compare
omit hM in
private theorem w689704 {hM : M.v296260 = 1} (L : w326873 M hM) (w370961 : (0 : ℝ) < ϑ)
    (hν : v234420 ν π) (hπ : 80 * r ^ 3 * π ≤ 1) {R : ℝ} (hr : R ≤ r * ϑ)
    (hz : ∀ i, w032032 (z i) R) {ξ : w560912 L.S} (hξ : L.v210510 ν ϑ z ξ) :
    ∃ ζ, L.v210510 ν ϑ (fun i => (z i).v189190 ϑ 0 w370961) ζ ∧ dist ξ ζ ≤ ϑ := by
  have hm : v296260 (M.Sub Unit) = 1 := hM
  have h₂ := w028071 (w501337 hν) hπ
  obtain ⟨ζ, hζ, -⟩ := L.v413367 hν w370961 (R := r * ϑ) (by positivity)
    (by nlinarith [mul_le_mul_of_nonneg_right h₂ w370961.le]) _
    fun i => (w433358 w370961 (hz i) hr).2
  refine ⟨ζ, hζ, (hξ.w994276 hζ).trans (Finset.expect_le Finset.univ_nonempty fun i _ => ?_)⟩
  simpa [hm] using w560912.w756577 w370961 (z i) (θ := 0)
theorem w248799 {N : w322504.{0} K} (hN : N.v296260 = 1) (φ : M.tov747052.Hom N.tov747052)
    (hφ : ∀ A : M.Sub Unit, w322504.w553964 (M := N) (φ.app Unit A) = w322504.w553964 A) (L : w326873 M hM)
    (L' : w326873 N hN) (w370961 : 0 < ϑ) (hν : v234420 ν π) (hπ : 80 * r ^ 3 * π ≤ 1) {R : ℝ}
    (hR : 0 ≤ R) (hr : R + ϑ ≤ r * ϑ) (hz : ∀ i, w032032 (z i) R) {ξ : w560912 L.S}
    {w005195 : w560912 L'.S} (hξ : L.v210510 ν ϑ z ξ)
    (w474137 : L'.v210510 ν ϑ (fun i => w322504.w842033 φ hφ (z i)) w005195) (s : K) :
    dist (w322504.w842033 φ hφ (L.w649606 s ξ)) (L'.w649606 s w005195) ≤ 9 * √r * ϑ := by
  have w208193 : (0 : ℝ) < ϑ := w370961
  have r₁ : (1 : ℝ) ≤ r := le_of_mul_le_mul_right (by linarith : 1 * (ϑ : ℝ) ≤ r * ϑ) w208193
  have hR' : R ≤ r * ϑ := by linarith
  have w015269 : ∀ x : M.F, w032032 x R → w032032 (w322504.w842033 φ hφ x) R := fun x hx =>
    ⟨(congrArg (φ.app Unit) hx.1).trans φ.w922136,
      fun a ha => (congrArg (φ.app Unit) (hx.2 a ha)).trans φ.w696044⟩
  obtain ⟨ζ, hζ, w644371⟩ := w689704 L w208193 hν hπ hR' hz hξ
  obtain ⟨ζ', hζ', w420412⟩ := w689704 L' w208193 hν hπ hR'
    (z := fun i => w322504.w842033 φ hφ (z i)) (fun i => w015269 _ (hz i)) w474137
  have c := w963020 hM hN φ hφ L L' w370961 hν hπ ((Nat.cast_pos (α := ℝ)).1 (by linarith))
    (fun i => w433358 w208193 (hz i) hR')
    (fun i => w433358 w208193 (w015269 _ (hz i)) hR') hζ hζ' s
  have t := dist_triangle4 (w322504.w842033 φ hφ (L.w649606 s ξ)) (w322504.w842033 φ hφ (L.w649606 s ζ))
    (L'.w649606 s ζ') (L'.w649606 s w005195)
  rw [w265018] at t
  have e₁ := (L.w536773 s ξ ζ).trans w644371
  have e₂ := (L'.w536773 s ζ' w005195).trans ((dist_comm ζ' w005195).trans_le w420412)
  have := mul_le_mul_of_nonneg_right (Real.one_le_sqrt.2 r₁) w208193.le
  linarith
end w357961.w080701
