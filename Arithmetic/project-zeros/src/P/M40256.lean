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
    w784210 hM ν ϑ r z σ s = (ϑ • (v539520 hM h (w501155 ϑ r z σ)).v892529 (s, 1)).v933416 (-(r * ϑ)) :=
  dite_eq_left h

omit [Fintype ι] in
theorem w798093 (h : ¬ Function.Injective (ν ∘ σ)) (s : K) : w784210 hM ν ϑ r z σ s = 0 :=
  dite_eq_right h

omit [Fintype ι] in
theorem w483694 (h : Function.Injective (ν ∘ σ)) :
    w180564 hM ν ϑ r z σ = ϑ ^ 2 * (v539520 hM h (w501155 ϑ r z σ)).v201174 := dite_eq_left h

omit [Fintype ι] in
theorem w250438 (h : ¬ Function.Injective (ν ∘ σ)) : w180564 hM ν ϑ r z σ = 0 := dite_eq_right h

omit [Fintype ι] in
theorem w116472 (h : Function.Injective (ν ∘ σ)) (s : K) (u : M.F) :
    w530770 u (w784210 hM ν ϑ r z σ s) =
      -(r * ϑ) * u.v463997 + ϑ * w530770 u ((v539520 hM h (w501155 ϑ r z σ)).v892529 (s, 1)) := by
  rw [w619757 hM h, w560912.w744319, w659468]
  ring

omit [Fintype ι] in
theorem w690643 (h : Function.Injective (ν ∘ σ)) (s : K) :
    (w784210 hM ν ϑ r z σ s).v463997 = -(r * ϑ) + ϑ * ∑ v, val (w501155 ϑ r z σ v) := by
  have m : v296260 (M.Sub Unit) = 1 := hM
  rw [w619757 hM h, w560912.w669734, w560912.w064075, w636762, m]
  ring

omit [Fintype ι] in
theorem w518840 (h : Function.Injective (ν ∘ σ)) (s : K) :
    w225675 (w784210 hM ν ϑ r z σ s) ^ 2 =
      -(r * ϑ) * (w784210 hM ν ϑ r z σ s).v463997 +
        ϑ * (-(r * ϑ) * ∑ v, val (w501155 ϑ r z σ v) +
          ϑ * w225675 ((v539520 hM h (w501155 ϑ r z σ)).v892529 (s, 1)) ^ 2) := by
  have m : v296260 (M.Sub Unit) = 1 := hM
  rw [w690643 hM h, ← w206583 (w784210 hM ν ϑ r z σ s), w619757 hM h, w560912.w129695,
    w560912.w744319, w206583, w889675, w560912.w669734, w560912.w064075, w636762, m]
  ring

omit [Fintype ι] in
theorem w885450 (σ : Fin (2 * r) → ι) (s : K) : w032032 (w784210 hM ν ϑ r z σ s) (r * ϑ) := by
  by_cases h : Function.Injective (ν ∘ σ)
  · rw [w619757 hM h]
    rcases eq_or_ne ϑ 0 with rfl | w370961
    · simpa using (w624076 le_rfl : w032032 (0 : M.F) 0)
    have w208193 : (0 : ℝ) < ϑ := NNReal.coe_pos.2 (pos_iff_ne_zero.2 w370961)
    refine ⟨?_, fun a ha => ?_⟩
    · rw [w560912.w328518, sub_self, w560912.w927538 w370961, zero_div]
      exact w368312 hM h _ s
    · rw [w560912.w328518, w560912.w927538 w370961]
      refine w566821 hM h _ s ?_
      rw [lt_div_iff₀ w208193]
      push_cast
      linarith
  · rw [w798093 hM h]
    exact w624076 (by positivity)

omit [Fintype ι] in
theorem w722616 (σ : Fin (2 * r) → ι) (s : K) : w225675 (w784210 hM ν ϑ r z σ s) ≤ r * ϑ :=
  w152656 hM (by positivity) (w885450 hM σ s)

omit [Fintype ι] in
theorem w892109 (h : Function.Injective (ν ∘ σ)) (s : K) :
    w225675 (w784210 hM ν ϑ r z σ s) ^ 2 + w180564 hM ν ϑ r z σ ≤
      -(r * ϑ) * (w784210 hM ν ϑ r z σ s).v463997 +
        ϑ * ∑ v, w530770 (w560912.v777704 (w501155 ϑ r z σ v)) (w784210 hM ν ϑ r z σ (ν (σ v))) := by
  have key := mul_le_mul_of_nonneg_left (w513293 hM h (w501155 ϑ r z σ) s)
    (sq_nonneg (ϑ : ℝ))
  simp only [Function.comp_apply] at key
  simp only [w518840 hM h, w483694 hM h, w116472 hM h, w560912.w489059, sum_add_distrib,
    ← mul_sum]
  nlinarith

omit [Fintype ι] in
theorem w715192 (v : Fin (2 * r)) (i : ι) (h : Function.Injective (ν ∘ σ))
    (h' : Function.Injective (ν ∘ Function.update σ v i)) (s : K) :
    dist (w784210 hM ν ϑ r z (Function.update σ v i) s) (w784210 hM ν ϑ r z σ s) ≤ 2 * ϑ := by
  have d := w757304 hM h' (w501155 ϑ r z (Function.update σ v i)) h (w501155 ϑ r z σ) v
    (fun w hw => by simp [w501155, Function.update_of_ne hw]) s
  rw [w619757 hM h', w619757 hM h, w560912.w600814, w903466.v039638]
  nlinarith [ϑ.2]

open Classical in
def w757149 (ν : ι → K) {k : ℕ} (σ : Fin k → ι) : ℝ := if Function.Injective (ν ∘ σ) then 0 else 1

omit [Fintype ι] in
theorem w179597 (v : Fin (2 * r)) (i : ι) (U : M.Sub Unit) (s : K) :
    w530770 (w560912.v777704 U) (w784210 hM ν ϑ r z (Function.update σ v i) s) -
             w530770 (w560912.v777704 U) (w784210 hM ν ϑ r z σ s) ≤
      2 * ϑ + r * ϑ * w757149 ν (Function.update σ v i) + r * ϑ * w757149 ν σ := by
  have bv (τ : Fin (2 * r) → ι) : (Function.Injective (ν ∘ τ) → w757149 ν τ = 0) ∧
      (¬ Function.Injective (ν ∘ τ) → w757149 ν τ = 1) :=
    ⟨fun h => ite_eq_left h, fun h => ite_eq_right h⟩
  have hn (τ : Fin (2 * r) → ι) := abs_le.1 ((w188553 (L := M.Sub Unit) hM U _).trans
    (w722616 (ν := ν) (ϑ := ϑ) (z := z) hM τ s))
  have hA := hn (Function.update σ v i)
  have hB := hn σ
  have h0 : (0 : ℝ) ≤ ϑ := ϑ.2
  by_cases h' : Function.Injective (ν ∘ Function.update σ v i) <;>
    by_cases h : Function.Injective (ν ∘ σ)
  · have q := w097848 (w560912.v777704 U) (0 : M.F) (w784210 hM ν ϑ r z (Function.update σ v i) s)
      (w784210 hM ν ϑ r z σ s)
    have e := mul_le_mul (w345654 (L := M.Sub Unit) hM U)
      (w715192 (ϑ := ϑ) (z := z) hM v i h h' s) dist_nonneg zero_le_one
    rw [w468558, w468558] at q
    change _ ≤ w225675 (w560912.v777704 U) * _ at q
    rw [(bv _).1 h', (bv _).1 h]
    linarith
  · rw [w798093 hM h, w087532, (bv _).1 h', (bv _).2 h]
    nlinarith
  · rw [w798093 hM h', w087532, (bv _).2 h', (bv _).1 h]
    nlinarith
  · rw [w798093 hM h', w798093 hM h, w087532, (bv _).2 h', (bv _).2 h]
    nlinarith

variable [Nonempty ι]

omit [Field K] [Infinite K] in
theorem w494879 (hν : v234420 ν π) : (𝔼 σ : Fin (2 * r) → ι, w757149 ν σ) ≤ 2 * r ^ 2 * π := by
  refine (w415260 hν (2 * r)).trans_eq ?_
  push_cast
  ring

theorem w571881 (hν : v234420 ν π) (v : Fin (2 * r)) :
    (𝔼 σ : Fin (2 * r) → ι, (w530770 (w560912.v777704 (w501155 ϑ r z σ v)) (w784210 hM ν ϑ r z σ (ν (σ v))) -
      𝔼 i, w530770 (w560912.v777704 (w582719 ϑ r (z i) v)) (w784210 hM ν ϑ r z σ (ν i)))) ≤
        2 * ϑ + 4 * r ^ 3 * π * ϑ := by
  have first := w839927
    (fun σ => w530770 (w560912.v777704 (w501155 ϑ r z σ v)) (w784210 hM ν ϑ r z σ (ν (σ v)))) v
  simp only [w501155, Function.update_self] at first
  rw [expect_sub_distrib, ← first, ← expect_sub_distrib]
  simp only [← expect_sub_distrib]
  have h0 : (0 : ℝ) ≤ r * ϑ := by positivity
  refine (expect_le_expect fun σ _ => expect_le_expect fun i _ =>
    w179597 hM v i (w582719 ϑ r (z i) v) (ν i)).trans ?_
  simp only [expect_add_distrib, Fintype.expect_const, ← mul_expect, w839927 (w757149 ν) v]
  nlinarith [mul_le_mul_of_nonneg_left (w494879 (r := r) hν) h0]

def w481695 (ν : ι → K) (ϑ : ℝ≥0) (r : ℕ) (z : ι → M.F) (σ : Fin (2 * r) → ι) : ℝ :=
  w225675 (w784210 hM ν ϑ r z σ 0) ^ 2 - (𝔼 i, w530770 (z i) (w784210 hM ν ϑ r z σ (ν i))) + w180564 hM ν ϑ r z σ

omit [Nonempty ι] in
theorem w099517 (h : ¬ Function.Injective (ν ∘ σ)) : w481695 hM ν ϑ r z σ = 0 := by
  simp [w481695, w798093 hM h, w250438 hM h, w986523, w087532]

theorem w822332 (w370961 : 0 < ϑ) (hz : ∀ i, w322661 (z i) ϑ (r * ϑ)) (σ : Fin (2 * r) → ι) :
    w481695 hM ν ϑ r z σ ≤
      ϑ * ∑ v, (w530770 (w560912.v777704 (w501155 ϑ r z σ v)) (w784210 hM ν ϑ r z σ (ν (σ v))) -
        𝔼 i, w530770 (w560912.v777704 (w582719 ϑ r (z i) v)) (w784210 hM ν ϑ r z σ (ν i))) := by
  by_cases h : Function.Injective (ν ∘ σ)
  · have key := w892109 (ϑ := ϑ) (z := z) hM h 0
    have e : (𝔼 i, w530770 (z i) (w784210 hM ν ϑ r z σ (ν i))) =
        -(r * ϑ) * (w784210 hM ν ϑ r z σ 0).v463997 +
          ϑ * ∑ v, 𝔼 i, w530770 (w560912.v777704 (w582719 ϑ r (z i) v)) (w784210 hM ν ϑ r z σ (ν i)) := by
      simp only [w880064 (NNReal.coe_pos.2 w370961) (hz _), w690643 hM h, expect_add_distrib,
        Fintype.expect_const, ← mul_expect, expect_sum_comm]
      rfl
    rw [w481695, e, sum_sub_distrib, mul_sub]
    linarith
  · rw [w099517 hM h]
    simp [w798093 hM h, w087532]

theorem w209186 (w370961 : 0 < ϑ) (hν : v234420 ν π) (hz : ∀ i, w322661 (z i) ϑ (r * ϑ)) :
    (𝔼 σ : Fin (2 * r) → ι, w481695 hM ν ϑ r z σ) ≤ 4 * r * ϑ ^ 2 + 8 * r ^ 4 * π * ϑ ^ 2 := by
  refine (expect_le_expect fun σ _ => w822332 hM w370961 hz σ).trans ?_
  rw [← mul_expect, expect_sum_comm]
  refine (mul_le_mul_of_nonneg_left (sum_le_sum fun v _ => w571881 hM hν v) ϑ.2).trans_eq ?_
  simp
  ring

end w357961.w080701.w936444
