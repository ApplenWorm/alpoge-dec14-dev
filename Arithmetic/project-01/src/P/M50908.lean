module

public import P.M24947
import P.M18710

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w357961.w080701
open w903466 w936444
set_option linter.unusedSectionVars false

variable {K : Type} [Field K] [Infinite K] {M : w322504.{0} K} {ι : Type} [Fintype ι]

variable [Nonempty ι] (hM : M.v296260 = 1) {ν : ι → K} {ϑ : ℝ≥0} {r : ℕ} {π : ℝ} {z : ι → M.F}
omit [Nonempty ι] in
theorem w624974 (σ) : 0 ≤ w180564 hM ν ϑ r z σ := by
  by_cases h : Function.Injective (ν ∘ σ)
  · rw [w483694 hM h]
    exact mul_nonneg (sq_nonneg _) (w523666 _)
  · rw [w250438 hM h]
omit [Nonempty ι] in
theorem w498170 (σ s) : w032032 (w784210 hM ν ϑ r z σ s) (r * ϑ) := w885450 hM σ s
omit [Nonempty ι] in
theorem w889539 (σ s s') : w225675 (w784210 hM ν ϑ r z σ s) = w225675 (w784210 hM ν ϑ r z σ s') := by
  by_cases h : Function.Injective (ν ∘ σ)
  · rw [← sq_eq_sq₀ (w603083 _) (w603083 _)]
    simp only [w518840 hM h, w690643 hM h, w427783]
  · rw [w798093 hM h, w798093 hM h]
omit [Nonempty ι] in
theorem w537885 (w370961 : 0 < ϑ) {σ : Fin (2 * r) → ι} (h : Function.Injective (ν ∘ σ)) (z₀ u : M.F)
    (h₀ : w322661 z₀ ϑ (r * ϑ)) (hu : ∀ i a, w530770 (w560912.v777704 ((z i).step a)) u = w530770 (w560912.v777704 (z₀.step a)) u) (s : K) :
    w530770 z₀ u ≤ w530770 (w784210 hM ν ϑ r z σ s) u := by
  have pos := w904492.v585129 (w609962 _ h (w501155 ϑ r z σ)) _ (w420380 s) u
  rw [w880064 w370961 h₀, w044525 (w784210 hM ν ϑ r z σ s), w116472 hM h, w044525 u]
  refine add_le_add_right (mul_le_mul_of_nonneg_left (le_of_eq_of_le ?_ pos) ϑ.coe_nonneg) _
  exact Finset.sum_congr rfl fun v _ => (hu (σ v) _).symm
omit [Nonempty ι] in
theorem w592073 (w370961 : 0 < ϑ) {σ : Fin (2 * r) → ι} (h : Function.Injective (ν ∘ σ)) (z₀ : M.F)
    (h₀ : w322661 z₀ ϑ (r * ϑ)) (hu : ∀ i a, val ((z i).step a) = val (z₀.step a)) (s : K) :
    (w784210 hM ν ϑ r z σ s).v463997 = z₀.v463997 := by
  have hm : v296260 (M.Sub Unit) = 1 := hM
  have w484530 := w880064 w370961 h₀ (w560912.const 1)
  simp only [w560912.w727818, w044525 _ (w560912.const 1), w560912.w120078, w560912.w489059, hm, one_mul, mul_one] at w484530
  rw [w690643 hM h, w484530]
  simp only [w501155, w582719, hu]
  rfl

private theorem w949211 {c : ℝ} (hc : c ≤ 80) (hπ₀ : 0 ≤ π) (hπ : 80 * r ^ 3 * π ≤ 1) :
    4 * r * (ϑ : ℝ) ^ 2 + c * r ^ 4 * π * ϑ ^ 2 ≤ 5 * r * ϑ ^ 2 := by
  have h₁ : c * r ^ 3 * π ≤ 1 := le_trans (by gcongr) hπ
  have h₂ := mul_le_mul_of_nonneg_right h₁ (show (0 : ℝ) ≤ r * ϑ ^ 2 by positivity)
  linarith

private theorem w303803 {m : ℕ} (hm₀ : m ≠ 0) (hm : m ≤ 3) (hπ₀ : 0 ≤ π) (hπ : 80 * r ^ 3 * π ≤ 1) :
    80 * r ^ m * π ≤ 1 := by
  have : (r : ℝ) ^ m ≤ r ^ 3 := by
    rcases r.eq_zero_or_pos with rfl | hr
    · simp [hm₀]
    · exact pow_le_pow_right₀ (Nat.one_le_cast.2 hr) hm
  exact le_trans (by gcongr) hπ

theorem w417896 (w370961 : 0 < ϑ) (hν : v234420 ν π) (hπ : 80 * r ^ 3 * π ≤ 1) (hz : ∀ i, w322661 (z i) ϑ (r * ϑ)) :
    (𝔼 σ : Fin (2 * r) → ι, (w225675 (w784210 hM ν ϑ r z σ 0) ^ 2 -
      (𝔼 i, w530770 (z i) (w784210 hM ν ϑ r z σ (ν i))) + w180564 hM ν ϑ r z σ)) ≤ 5 * r * ϑ ^ 2 :=
  (w209186 hM w370961 hν hz).trans (w949211 (by norm_num) (w501337 hν) hπ)
theorem w148281 (L : w326873 M hM) (w370961 : 0 < ϑ) (hν : v234420 ν π) (hπ : 80 * r ^ 3 * π ≤ 1)
    (hz : ∀ i, w322661 (z i) ϑ (r * ϑ)) {ξ : w560912 L.S} (hξ : L.v210510 ν ϑ z ξ) :
    ∃ err : (Fin (2 * r) → ι) → ℝ, (∀ σ, 0 ≤ err σ) ∧ (𝔼 σ, err σ) ≤ 5 * r * ϑ ^ 2 ∧
      ∀ σ, Function.Injective (ν ∘ σ) → ∀ s, dist (w784210 hM ν ϑ r z σ s) (L.w649606 s ξ) ^ 2 ≤ err σ := by
  have hπ₀ := w501337 hν
  have hπ₁ := w303803 one_ne_zero (by norm_num) hπ₀ hπ
  have : 0 ≤ r * π := by positivity
  obtain ⟨err, h₀, h₁, h₂⟩ := w106504 w370961 hν (by linarith) hz hξ
  exact ⟨err, h₀, h₁.trans (w949211 (by norm_num) hπ₀ hπ), h₂⟩

section Compare
variable {N : w322504.{0} K} (hN : N.v296260 = 1) (φ : M.tov747052.Hom N.tov747052)
  (hφ : ∀ A : M.Sub Unit, w322504.w553964 (M := N) (φ.app Unit A) = w322504.w553964 A)

omit [Infinite K] in
private theorem w265018 (x y : M.F) : dist (w322504.w842033 φ hφ x) (w322504.w842033 φ hφ y) = dist x y :=
  w560912.w269363 _ _ _ (map_inf (φ.app Unit)) x y

omit [Fintype ι] [Nonempty ι] in
private theorem w488499 (w370961 : 0 < ϑ) {σ : Fin (2 * r) → ι} (h : Function.Injective (ν ∘ σ)) (s : K) :
    w784210 hN ν ϑ r (fun i => w322504.w842033 φ hφ (z i)) σ s = w322504.w842033 φ hφ (w784210 hM ν ϑ r z σ s) := by
  have hom := w904492.w052004 φ hφ (w609962 _ h (w501155 ϑ r z σ))
    (w609962 _ h (w501155 ϑ r (fun i => w322504.w842033 φ hφ (z i)) σ)) rfl (fun v => ?_) (s, 1)
  · rw [w619757 hN h, w619757 hM h, hom]
    ext1
    funext a
    simp only [w322504.w842033, w560912.w328518, w560912.w927538 w370961.ne', w560912.w040377]
  · ext1
    funext a
    change (w560912.v777704 (φ.app Unit (w501155 ϑ r z σ v))).step a = φ.app Unit ((w560912.v777704 (w501155 ϑ r z σ v)).step a)
    simp only [w560912.w340612]
    split_ifs
    exacts [(φ.app Unit).map_top'.symm, rfl, (φ.app Unit).map_bot'.symm]

omit [Field K] [Infinite K] in
private theorem w284972 (hν : v234420 ν π) (hπ : 80 * r ^ 3 * π ≤ 1) {f : (Fin (2 * r) → ι) → ℝ} {B : ℝ}
    (hB : 0 < B) (h₀ : ∀ σ, 0 ≤ f σ) (hf : (𝔼 σ, f σ) ≤ B) : ∃ σ, Function.Injective (ν ∘ σ) ∧ f σ ≤ 2 * B := by
  have hπ₂ := w303803 two_ne_zero (by norm_num) (w501337 hν) hπ
  have mean : (𝔼 σ, (f σ + 4 * B * w757149 ν σ)) ≤ 2 * B := by
    rw [Finset.expect_add_distrib, ← Finset.mul_expect]
    have : (𝔼 σ : Fin (2 * r) → ι, w757149 ν σ) ≤ 1 / 4 := (w494879 hν).trans (by linarith)
    nlinarith
  obtain ⟨σ, -, hσ⟩ := Finset.exists_le_of_expect_le Finset.univ_nonempty mean
  by_cases h : Function.Injective (ν ∘ σ)
  · exact ⟨σ, h, by simpa [w757149, h] using hσ⟩
  · simp only [w757149, h, ite_false] at hσ
    linarith [h₀ σ]

private theorem w963020 (L : w326873 M hM) (L' : w326873 N hN) (w370961 : 0 < ϑ) (hν : v234420 ν π)
    (hπ : 80 * r ^ 3 * π ≤ 1) (hr : 0 < r) (hz : ∀ i, w322661 (z i) ϑ (r * ϑ))
    (hz' : ∀ i, w322661 (w322504.w842033 φ hφ (z i)) ϑ (r * ϑ)) {ξ : w560912 L.S} {w005195 : w560912 L'.S} (hξ : L.v210510 ν ϑ z ξ)
    (w474137 : L'.v210510 ν ϑ (fun i => w322504.w842033 φ hφ (z i)) w005195) (s : K) :
    dist (w322504.w842033 φ hφ (L.w649606 s ξ)) (L'.w649606 s w005195) ≤ 7 * √r * ϑ := by
  obtain ⟨e, e₀, e₁, e₂⟩ := w148281 hM L w370961 hν hπ hz hξ
  obtain ⟨e', w052785, e₁', e₂'⟩ := w148281 hN L' w370961 hν hπ hz' w474137
  obtain ⟨σ, h, hσ⟩ := w284972 hν hπ (f := fun σ => e σ + e' σ) (B := 10 * r * ϑ ^ 2) (by positivity)
    (fun σ => add_nonneg (e₀ σ) (w052785 σ)) (by rw [Finset.expect_add_distrib]; linarith)
  have h₁ := e₂ σ h s
  have h₂ := e₂' σ h s
  rw [← w265018 φ hφ] at h₁
  rw [w488499 hM hN φ hφ w370961 h] at h₂
  refine (dist_triangle_left _ _ (w322504.w842033 φ hφ (w784210 hM ν ϑ r z σ s))).trans ?_
  refine (abs_le_of_sq_le_sq' ?_ (by positivity)).2
  rw [mul_pow, mul_pow, Real.sq_sqrt r.cast_nonneg]
  have : (0 : ℝ) ≤ r * ϑ ^ 2 := by positivity
  nlinarith [sq_nonneg (dist (w322504.w842033 φ hφ (w784210 hM ν ϑ r z σ s)) (w322504.w842033 φ hφ (L.w649606 s ξ)) -
    dist (w322504.w842033 φ hφ (w784210 hM ν ϑ r z σ s)) (L'.w649606 s w005195))]
end Compare

omit hM in
private theorem w689704 {hM : M.v296260 = 1} (L : w326873 M hM) (w370961 : (0 : ℝ) < ϑ) (hν : v234420 ν π)
    (hπ : 80 * r ^ 3 * π ≤ 1) {R : ℝ} (hr : R ≤ r * ϑ) (hz : ∀ i, w032032 (z i) R) {ξ : w560912 L.S}
    (hξ : L.v210510 ν ϑ z ξ) : ∃ ζ, L.v210510 ν ϑ (fun i => (z i).v189190 ϑ 0 w370961) ζ ∧ dist ξ ζ ≤ ϑ := by
  have hm : v296260 (M.Sub Unit) = 1 := hM
  have hπ₀ := w501337 hν
  have hπ₁ := w303803 one_ne_zero (by norm_num) hπ₀ hπ
  have : 0 ≤ r * π := by positivity
  obtain ⟨ζ, hζ, -⟩ := L.v413367 hν w370961 (R := r * ϑ) (by positivity) (by nlinarith) _
    fun i => (w433358 w370961 (hz i) hr).2
  refine ⟨ζ, hζ, (hξ.w994276 hζ).trans (Finset.expect_le Finset.univ_nonempty fun i _ => ?_)⟩
  simpa [hm] using w560912.w756577 (θ := 0) w370961 (z i)

theorem w248799 {N : w322504.{0} K} (hN : N.v296260 = 1) (φ : M.tov747052.Hom N.tov747052)
    (hφ : ∀ A : M.Sub Unit, w322504.w553964 (M := N) (φ.app Unit A) = w322504.w553964 A) (L : w326873 M hM) (L' : w326873 N hN)
    (w370961 : 0 < ϑ) (hν : v234420 ν π) (hπ : 80 * r ^ 3 * π ≤ 1) {R : ℝ} (hR : 0 ≤ R) (hr : R + ϑ ≤ r * ϑ)
    (hz : ∀ i, w032032 (z i) R) {ξ : w560912 L.S} {w005195 : w560912 L'.S} (hξ : L.v210510 ν ϑ z ξ)
    (w474137 : L'.v210510 ν ϑ (fun i => w322504.w842033 φ hφ (z i)) w005195) (s : K) :
    dist (w322504.w842033 φ hφ (L.w649606 s ξ)) (L'.w649606 s w005195) ≤ 9 * √r * ϑ := by
  have pos : (0 : ℝ) < ϑ := w370961
  have hr₁ : (1 : ℝ) ≤ r := le_of_mul_le_mul_right (by linarith) pos
  have hr' : R ≤ r * ϑ := by linarith
  have hz' : ∀ i, w032032 (w322504.w842033 φ hφ (z i)) R := fun i =>
    ⟨(congrArg (φ.app Unit) (hz i).1).trans (map_top _), fun a ha =>
      (congrArg (φ.app Unit) ((hz i).2 a ha)).trans (map_bot _)⟩
  obtain ⟨ζ, hζ, d⟩ := w689704 L pos hν hπ hr' hz hξ
  obtain ⟨ζ', hζ', d'⟩ := w689704 L' pos hν hπ hr' hz' w474137
  have w484530 := w963020 hM hN φ hφ L L' w370961 hν hπ (by exact_mod_cast hr₁)
    (fun i => w433358 pos (hz i) hr') (fun i => w433358 pos (hz' i) hr') hζ hζ' s
  have h₁ := (w265018 φ hφ _ _).trans_le ((L.w536773 s ξ ζ).trans d)
  have h₂ := (L'.w536773 s w005195 ζ').trans d'
  have h₃ := dist_triangle4_right (w322504.w842033 φ hφ (L.w649606 s ξ)) (L'.w649606 s w005195) (w322504.w842033 φ hφ (L.w649606 s ζ)) (L'.w649606 s ζ')
  have h₄ : (ϑ : ℝ) ≤ √r * ϑ := le_mul_of_one_le_left pos.le (Real.one_le_sqrt.2 hr₁)
  linarith

end w357961.w080701
