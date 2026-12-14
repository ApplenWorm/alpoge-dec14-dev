module

public import P.M31256
public import P.M51599

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace w357961.w080701.w936444
open w903466 Finset

variable {K : Type} [Field K] [Infinite K] {M : w322504.{0} K} {ι : Type} [Fintype ι]
variable (hM : M.v296260 = 1) {ν : ι → K} {ϑ : ℝ≥0} {r : ℕ} {π : ℝ} {z : ι → M.F} {σ : Fin (2 * r) → ι}

abbrev w501155 (ϑ : ℝ) (r : ℕ) (z : ι → M.F) (σ : Fin (2 * r) → ι) (v : Fin (2 * r)) : M.Sub Unit :=
  w582719 ϑ r (z (σ v)) v

omit [Fintype ι] in
theorem w619757 (h : Function.Injective (ν ∘ σ)) (s : K) :
    w784210 hM ν ϑ r z σ s = (ϑ • (v539520 hM h (w501155 ϑ r z σ)).v892529 (s, 1)).v933416 (-(r * ϑ)) := dite_eq_left h
omit [Fintype ι] in
theorem w798093 (h : ¬ Function.Injective (ν ∘ σ)) (s : K) : w784210 hM ν ϑ r z σ s = 0 := dite_eq_right h
omit [Fintype ι] in
theorem w483694 (h : Function.Injective (ν ∘ σ)) : w180564 hM ν ϑ r z σ = ϑ ^ 2 * (v539520 hM h (w501155 ϑ r z σ)).v201174 :=
  dite_eq_left h
omit [Fintype ι] in
theorem w250438 (h : ¬ Function.Injective (ν ∘ σ)) : w180564 hM ν ϑ r z σ = 0 := dite_eq_right h

omit [Fintype ι] in
theorem w116472 (h : Function.Injective (ν ∘ σ)) (s : K) (u : M.F) :
    w530770 u (w784210 hM ν ϑ r z σ s) = -(r * ϑ) * u.v463997 + ϑ * w530770 u ((v539520 hM h (w501155 ϑ r z σ)).v892529 (s, 1)) := by
  rw [w619757 hM h, w560912.w744319, w659468, add_comm]

omit [Fintype ι] in
theorem w690643 (h : Function.Injective (ν ∘ σ)) (s : K) :
    (w784210 hM ν ϑ r z σ s).v463997 = -(r * ϑ) + ϑ * ∑ v, val (w501155 ϑ r z σ v) := by
  have : v296260 (M.Sub Unit) = 1 := hM
  rw [w619757 hM h, w560912.w669734, w560912.w064075, w636762, this, mul_one, add_comm]

omit [Fintype ι] in
theorem w518840 (h : Function.Injective (ν ∘ σ)) (s : K) : w225675 (w784210 hM ν ϑ r z σ s) ^ 2 =
    -(r * ϑ) * (w784210 hM ν ϑ r z σ s).v463997 +
      ϑ * (-(r * ϑ) * ∑ v, val (w501155 ϑ r z σ v) + ϑ * w225675 ((v539520 hM h (w501155 ϑ r z σ)).v892529 (s, 1)) ^ 2) := by
  rw [← w206583, w116472 hM h, w044525, w116472 hM h, w636762, w206583]

omit [Fintype ι] in
theorem w885450 (σ : Fin (2 * r) → ι) (s : K) : w032032 (w784210 hM ν ϑ r z σ s) (r * ϑ) := by
  by_cases h : Function.Injective (ν ∘ σ)
  swap
  · rw [w798093 hM h]
    exact w624076 (by positivity)
  rw [w619757 hM h]
  rcases eq_or_ne ϑ 0 with rfl | w370961
  · simpa [w903466.zero_smul'] using w624076 (L := M.Sub Unit) le_rfl
  have pos : (0 : ℝ) < ϑ := by positivity
  refine ⟨?_, fun a ha => ?_⟩
  · rw [w560912.w328518, w560912.w927538 w370961, sub_self, zero_div, w368312]
  · rw [w560912.w328518, w560912.w927538 w370961, w566821]
    rw [lt_div_iff₀ pos]
    push_cast
    linarith

omit [Fintype ι] in
theorem w722616 (σ : Fin (2 * r) → ι) (s : K) : w225675 (w784210 hM ν ϑ r z σ s) ≤ r * ϑ :=
  w152656 hM (by positivity) (w885450 hM σ s)

omit [Fintype ι] in
theorem w892109 (h : Function.Injective (ν ∘ σ)) (s : K) :
    w225675 (w784210 hM ν ϑ r z σ s) ^ 2 + w180564 hM ν ϑ r z σ ≤ -(r * ϑ) * (w784210 hM ν ϑ r z σ s).v463997 +
      ϑ * ∑ v, w530770 (w560912.v777704 (w501155 ϑ r z σ v)) (w784210 hM ν ϑ r z σ (ν (σ v))) := by
  have := mul_le_mul_of_nonneg_left (w513293 hM h (w501155 ϑ r z σ) s) (sq_nonneg (ϑ : ℝ))
  simp only [w518840 hM h, w483694 hM h, w116472 hM h, w560912.w489059, sum_add_distrib, ← mul_sum]
  simp only [Function.comp] at this ⊢
  linarith

omit [Fintype ι] in
theorem w715192 (v : Fin (2 * r)) (i : ι) (h : Function.Injective (ν ∘ σ))
    (h' : Function.Injective (ν ∘ Function.update σ v i)) (s : K) :
    dist (w784210 hM ν ϑ r z (Function.update σ v i) s) (w784210 hM ν ϑ r z σ s) ≤ 2 * ϑ := by
  rw [w619757 hM h, w619757 hM h', w560912.w600814, w903466.w889043, mul_comm]
  refine mul_le_mul_of_nonneg_right (w757304 hM h' _ h _ v (fun w hw => ?_) s) ϑ.2
  simp [w501155, Function.update_of_ne hw]

open Classical in
def w757149 (ν : ι → K) {k : ℕ} (σ : Fin k → ι) : ℝ := if Function.Injective (ν ∘ σ) then 0 else 1

omit [Fintype ι] in
theorem w179597 (v : Fin (2 * r)) (i : ι) (U : M.Sub Unit) (s : K) :
    w530770 (w560912.v777704 U) (w784210 hM ν ϑ r z (Function.update σ v i) s) - w530770 (w560912.v777704 U) (w784210 hM ν ϑ r z σ s) ≤
      2 * ϑ + r * ϑ * w757149 ν (Function.update σ v i) + r * ϑ * w757149 ν σ := by
  have hm : v296260 (M.Sub Unit) = 1 := hM
  have b₁ := (abs_le.1 ((w188553 hm U _).trans (w722616 hM (ν := ν) (ϑ := ϑ) (z := z) σ s))).1
  have b₂ := (abs_le.1 ((w188553 hm U _).trans
    (w722616 hM (ν := ν) (ϑ := ϑ) (z := z) (Function.update σ v i) s))).2
  have h₀ : (0 : ℝ) ≤ ϑ := ϑ.2
  have h₁ : (0 : ℝ) ≤ r * ϑ := by positivity
  by_cases h : Function.Injective (ν ∘ σ) <;> by_cases h' : Function.Injective (ν ∘ Function.update σ v i) <;>
    simp only [w757149, h, h', ite_true, ite_false, mul_zero, mul_one, add_zero]
  · exact (w000746 _ _ _).trans ((mul_le_of_le_one_left dist_nonneg (w345654 hm U)).trans
      (w715192 hM v i h h' s))
  · rw [w798093 hM h', w087532]; linarith
  · rw [w798093 hM h, w087532]; linarith
  · rw [w798093 hM h, w798093 hM h', w087532]; linarith

variable [Nonempty ι]

omit [Field K] [Infinite K] in
theorem w494879 (hν : v234420 ν π) : (𝔼 σ : Fin (2 * r) → ι, w757149 ν σ) ≤ 2 * r ^ 2 * π := by
  refine (w415260 hν (2 * r)).trans_eq ?_
  push_cast
  ring

theorem w571881 (hν : v234420 ν π) (v : Fin (2 * r)) :
    (𝔼 σ : Fin (2 * r) → ι, (w530770 (w560912.v777704 (w501155 ϑ r z σ v)) (w784210 hM ν ϑ r z σ (ν (σ v))) -
      𝔼 i, w530770 (w560912.v777704 (w582719 ϑ r (z i) v)) (w784210 hM ν ϑ r z σ (ν i)))) ≤ 2 * ϑ + 4 * r ^ 3 * π * ϑ := by
  have step : (𝔼 σ : Fin (2 * r) → ι, 𝔼 i,
      (w530770 (w560912.v777704 (w582719 ϑ r (z i) v)) (w784210 hM ν ϑ r z (Function.update σ v i) (ν i)) -
        w530770 (w560912.v777704 (w582719 ϑ r (z i) v)) (w784210 hM ν ϑ r z σ (ν i)))) ≤
      𝔼 σ : Fin (2 * r) → ι, 𝔼 i, (2 * ϑ + r * ϑ * w757149 ν (Function.update σ v i) + r * ϑ * w757149 ν σ) :=
    expect_le_expect fun σ _ => expect_le_expect fun i _ => w179597 hM v i _ _
  simp only [expect_add_distrib, expect_sub_distrib, ← mul_expect, Fintype.expect_const,
    w839927 (w757149 ν) v] at step
  rw [expect_sub_distrib, ← w839927 _ v]
  simp only [w501155, Function.update_self]
  have := mul_le_mul_of_nonneg_left (w494879 (r := r) hν) (show (0 : ℝ) ≤ r * ϑ by positivity)
  linarith

def w481695 (ν : ι → K) (ϑ : ℝ≥0) (r : ℕ) (z : ι → M.F) (σ : Fin (2 * r) → ι) : ℝ :=
  w225675 (w784210 hM ν ϑ r z σ 0) ^ 2 - (𝔼 i, w530770 (z i) (w784210 hM ν ϑ r z σ (ν i))) + w180564 hM ν ϑ r z σ

omit [Nonempty ι] in
theorem w099517 (h : ¬ Function.Injective (ν ∘ σ)) : w481695 hM ν ϑ r z σ = 0 := by
  simp [w481695, w798093 hM h, w250438 hM h, w087532, w986523]

theorem w822332 (w370961 : 0 < ϑ) (hz : ∀ i, w322661 (z i) ϑ (r * ϑ)) (σ : Fin (2 * r) → ι) :
    w481695 hM ν ϑ r z σ ≤ ϑ * ∑ v, (w530770 (w560912.v777704 (w501155 ϑ r z σ v)) (w784210 hM ν ϑ r z σ (ν (σ v))) -
      𝔼 i, w530770 (w560912.v777704 (w582719 ϑ r (z i) v)) (w784210 hM ν ϑ r z σ (ν i))) := by
  by_cases h : Function.Injective (ν ∘ σ)
  swap
  · simp [w099517 hM h, w798093 hM h, w087532]
  have key := w892109 hM (ϑ := ϑ) (z := z) h 0
  have w484530 : ∀ i, w530770 (z i) (w784210 hM ν ϑ r z σ (ν i)) = -(r * ϑ) * (w784210 hM ν ϑ r z σ 0).v463997 +
      ϑ * ∑ v, w530770 (w560912.v777704 (w582719 ϑ r (z i) v)) (w784210 hM ν ϑ r z σ (ν i)) := fun i => by
    rw [w880064 w370961 (hz i), w690643 hM h, w690643 hM h]
    rfl
  simp only [w481695, w484530, expect_add_distrib, ← mul_expect, Fintype.expect_const, expect_sum_comm,
    sum_sub_distrib]
  linarith

theorem w209186 (w370961 : 0 < ϑ) (hν : v234420 ν π) (hz : ∀ i, w322661 (z i) ϑ (r * ϑ)) :
    (𝔼 σ : Fin (2 * r) → ι, w481695 hM ν ϑ r z σ) ≤ 4 * r * ϑ ^ 2 + 8 * r ^ 4 * π * ϑ ^ 2 := by
  refine (expect_le_expect fun σ _ => w822332 hM w370961 hz σ).trans ?_
  rw [← mul_expect, expect_sum_comm]
  have := sum_le_card_nsmul univ _ _ fun v _ => w571881 hM (ϑ := ϑ) (r := r) (z := z) hν v
  refine (mul_le_mul_of_nonneg_left this ϑ.2).trans_eq ?_
  simp only [card_fin, nsmul_eq_mul, NNReal.val_eq_coe]
  push_cast
  ring

end w357961.w080701.w936444
