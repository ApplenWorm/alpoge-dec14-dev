module

public import P.M40256

@[expose] public section

open MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w357961.w080701.w936444
open w903466 Finset

theorem w442964 {a b : ℝ} (hab : a ≤ b) {f : ℝ → ℝ}
    (hf : IntervalIntegrable f volume a b) {g : ℝ → ℝ≥0∞} (hg : ∫⁻ t, g t ≠ ∞)
    (h : ∀ t, ENNReal.ofReal (f t) ≤ g t) : ∫ t in a..b, f t ≤ (∫⁻ t, g t).toReal := by
  rw [intervalIntegral.integral_of_le hab, integral_eq_lintegral_pos_part_sub_lintegral_neg_part
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le hab).1 hf)]
  refine (sub_le_self _ ENNReal.toReal_nonneg).trans (ENNReal.toReal_mono hg ?_)
  exact (lintegral_mono fun t => h t).trans (setLIntegral_le_lintegral _ _)

variable {K : Type} [Field K] [Infinite K] {M : w322504.{0} K} {hM : M.v296260 = 1} (L : w326873 M hM)

theorem w281732 (s : K) (ξ : w560912 L.S) : (L.w649606 s ξ).v463997 = ξ.v463997 := w560912.w274516 _ _ _ ξ

theorem v768555 {k : ℕ} {c : Fin k → K} (hc : Function.Injective c) (U : Fin k → M.Sub Unit) :
    ∃ H : w560912 L.S, (∀ s, L.w649606 s H = (v539520 hM hc U).v892529 (s, 1)) ∧
      L.w991640 H ≤ ENNReal.ofReal (v539520 hM hc U).v201174 ∧
      ∀ (ξ : w560912 L.S) (R : ℝ), 0 ≤ R → w032032 ξ R → L.w991640 ξ ≠ ∞ →
        ∑ v, w530770 (w560912.v777704 (U v)) (L.w649606 (c v) ξ) - (L.w991640 ξ).toReal ≤ w530770 ξ H := by
  obtain ⟨H, w000881, w375690, hip⟩ := L.hn (w609962 c hc U)
  have ev : ∀ s, L.w649606 s H = (v539520 hM hc U).v892529 (s, 1) := fun s => w560912.ext (funext (w000881 s))
  refine ⟨H, ev, w375690, fun ξ R hR hξ fin => ?_⟩
  have w170518 : ∀ v, w530770 (w560912.v777704 (U v)) (L.w649606 (c v) ξ) = -R * val (U v) +
      ∫ a in -R..R, w530770 (w560912.v777704 ((L.w649606 (c v) ξ).step a)) (w560912.v777704 (U v)) := fun v => by
    have hr := (L.w380536 (c v)).2 hξ
    rw [w044525, w560912.w727992 hR hr.1 hr.2, w560912.w489059]
  have i₁ : ∀ v, IntervalIntegrable (fun a => w530770 (w560912.v777704 ((L.w649606 (c v) ξ).step a)) (w560912.v777704 (U v)))
      volume (-R) R := fun v => w560912.w864124 _ _ _ _
  have i₂ : IntervalIntegrable (fun a => ∑ v, w530770 (w560912.v777704 ((L.w649606 (c v) ξ).step a)) (w560912.v777704 (U v)))
      volume (-R) R := (IntervalIntegrable.sum univ fun v _ => i₁ v).congr fun a _ => by simp
  have i₃ := w560912.w864124 ξ H (-R) R
  have key := w442964 (by linarith : -R ≤ R) (g := fun a => L.dg (ξ.step a))
    (f := fun a => ∑ v, w530770 (w560912.v777704 ((L.w649606 (c v) ξ).step a)) (w560912.v777704 (U v)) -
      w530770 (w560912.v777704 (ξ.step a)) H) (i₂.sub i₃) fin fun a => by
    by_cases hx : L.dg (ξ.step a) = ∞
    · simp [hx]
    refine ENNReal.ofReal_le_of_le_toReal ?_
    have := hip U c (fun _ => rfl) (fun _ => rfl) (ξ.step a) hx
    simp only [w560912.w229852, inf_comm] at this ⊢
    exact sub_le_comm.1 this
  rw [intervalIntegral.integral_sub i₂ i₃,
    intervalIntegral.integral_finsetSum fun v _ => i₁ v] at key
  change _ ≤ (L.w991640 ξ).toReal at key
  rw [w560912.w727992 hR hξ.1 hξ.2, ← w281732 L 0, ev, w636762]
  simp only [w170518, sum_add_distrib, ← mul_sum]
  exact sub_le_iff_le_add'.2 (by linarith [key])

variable {L} {ι : Type} [Fintype ι] [Nonempty ι] {ν : ι → K} {ϑ : ℝ≥0} {r : ℕ} {π : ℝ}
  {z : ι → M.F} {ξ : w560912 L.S}

def w835303 (L : w326873 M hM) (ν : ι → K) (ϑ : ℝ≥0) (r : ℕ) (z : ι → M.F) (ξ : w560912 L.S)
    (σ : Fin (2 * r) → ι) : ℝ :=
  -(r * ϑ) * ξ.v463997 + ϑ * (∑ v, w530770 (w560912.v777704 (w501155 ϑ r z σ v)) (L.w649606 (ν (σ v)) ξ) - (L.w991640 ξ).toReal)

theorem w751741 (w370961 : 0 < ϑ) (hz : ∀ i, w322661 (z i) ϑ (r * ϑ)) (ξ : w560912 L.S) :
    (𝔼 σ : Fin (2 * r) → ι, w835303 L ν ϑ r z ξ σ) = L.w357619 ν ϑ z ξ := by
  have w484530 : ∀ i, w530770 (z i) (L.w649606 (ν i) ξ) = -(r * ϑ) * ξ.v463997 +
      ϑ * ∑ v, w530770 (w560912.v777704 (w582719 ϑ r (z i) v)) (L.w649606 (ν i) ξ) := fun i => by
    rw [w880064 w370961 (hz i), w281732]; rfl
  have node : ∀ v : Fin (2 * r), (𝔼 σ : Fin (2 * r) → ι, w530770 (w560912.v777704 (w501155 ϑ r z σ v))
      (L.w649606 (ν (σ v)) ξ)) = 𝔼 i, w530770 (w560912.v777704 (w582719 ϑ r (z i) v)) (L.w649606 (ν i) ξ) :=
    fun v => w351378 (fun i => w530770 (w560912.v777704 (w582719 ϑ r (z i) v)) (L.w649606 (ν i) ξ)) v
  simp only [w835303, w326873.w357619, w484530, mul_sub, expect_add_distrib, expect_sub_distrib,
    ← mul_expect, Fintype.expect_const, expect_sum_comm, node]
  ring

omit [Fintype ι] [Nonempty ι] in
theorem w944540 (hξ : w032032 ξ (r * ϑ)) (σ : Fin (2 * r) → ι) :
    w835303 L ν ϑ r z ξ σ ≤ 3 * (r * ϑ) ^ 2 := by
  have hm : v296260 (M.Sub Unit) = 1 := hM
  have hn : w225675 ξ ≤ r * ϑ := w152656 L.w263693 (by positivity) hξ
  have h₁ := (abs_le.1 ((w491130 L.w263693 ξ).trans hn)).1
  have h₂ : ∑ v, w530770 (w560912.v777704 (w501155 ϑ r z σ v)) (L.w649606 (ν (σ v)) ξ) ≤ 2 * r * (r * ϑ) := by
    refine (Finset.sum_le_sum fun v _ => (le_abs_self _).trans ((w188553 hm _ _).trans
      ((L.w650982 _ ξ).le.trans hn))).trans_eq ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast; ring
  have h₃ := mul_le_mul_of_nonneg_left (by linarith [(L.w991640 ξ).toReal_nonneg] :
    _ - (L.w991640 ξ).toReal ≤ 2 * r * (r * ϑ)) ϑ.coe_nonneg
  have h₄ := mul_le_mul_of_nonneg_left h₁ (by positivity : (0 : ℝ) ≤ r * ϑ)
  have h₅ : -(r * ϑ) * ξ.v463997 ≤ ((r : ℝ) * ϑ) ^ 2 := by nlinarith [h₄]
  have h₆ : (ϑ : ℝ) * (2 * r * (r * ϑ)) = 2 * ((r : ℝ) * ϑ) ^ 2 := by ring
  rw [w835303]
  linarith

theorem w756993 (w370961 : 0 < ϑ) (hν : v234420 ν π) (hπ : 2 * r * π ≤ 1)
    (hz : ∀ i, w032032 (z i) (r * ϑ)) (hξ : L.v210510 ν ϑ z ξ) : w032032 ξ (r * ϑ) := by
  have w208193 : (0 : ℝ) < ϑ := w370961
  obtain ⟨ζ, hζ, hr⟩ := L.v413367 hν w208193 (by positivity)
    (by nlinarith [mul_le_mul_of_nonneg_left hπ w208193.le]) z hz
  have := hξ.w994276 hζ
  simp only [dist_self, expect_const_zero] at this
  rwa [dist_le_zero.1 this]

theorem w842053 (hξ : L.v210510 ν ϑ z ξ) (range : w032032 ξ (r * ϑ)) {σ : Fin (2 * r) → ι}
    (h : Function.Injective (ν ∘ σ)) : ∃ Ξ : w560912 L.S, (∀ s, L.w649606 s Ξ = w784210 hM ν ϑ r z σ s) ∧
      dist Ξ ξ ^ 2 ≤ w481695 hM ν ϑ r z σ + w225675 ξ ^ 2 - w835303 L ν ϑ r z ξ σ := by
  obtain ⟨H, w000881, w375690, hip⟩ := v768555 L h (w501155 ϑ r z σ)
  have ev : ∀ s, L.w649606 s ((ϑ • H).v933416 (-(r * ϑ))) = w784210 hM ν ϑ r z σ s := fun s => by
    rw [w326873.w873261, w326873.w587058, w000881, w619757 hM h]
  refine ⟨_, ev, ?_⟩
  have hH : L.w991640 H ≠ ∞ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top w375690
  have A := hξ.w812521 (ζ := (ϑ • H).v933416 (-(r * ϑ))) (by
    rw [w326873.w343406, w326873.w094596]; exact ENNReal.mul_ne_top ENNReal.coe_ne_top hH)
  have lift := mul_le_mul_of_nonneg_left (hip ξ _ (by positivity) range hξ.1) ϑ.coe_nonneg
  have deg := mul_le_mul_of_nonneg_left (ENNReal.toReal_le_of_le_ofReal (w523666 _) w375690)
    (sq_nonneg (ϑ : ℝ))
  simp only [w326873.w357619, ev, w326873.w343406, w326873.w094596, ENNReal.toReal_mul,
    ENNReal.coe_toReal, w560912.w129695, w126598] at A
  rw [v758105, w560912.w129695, w126598, ← L.w650982 0, ev, w481695, w835303,
    w483694 hM h, w044525 H]
  rw [w044525 H] at A
  simp only [Function.comp] at lift
  nlinarith

theorem w106504 (w370961 : 0 < ϑ) (hν : v234420 ν π) (hπ : 2 * r * π ≤ 1)
    (hz : ∀ i, w322661 (z i) ϑ (r * ϑ)) (hξ : L.v210510 ν ϑ z ξ) :
    ∃ err : (Fin (2 * r) → ι) → ℝ, (∀ σ, 0 ≤ err σ) ∧
      (𝔼 σ, err σ) ≤ 4 * r * ϑ ^ 2 + 14 * r ^ 4 * π * ϑ ^ 2 ∧
      ∀ σ, Function.Injective (ν ∘ σ) → ∀ s,
        dist (w784210 hM ν ϑ r z σ s) (L.w649606 s ξ) ^ 2 ≤ err σ := by
  have range := w756993 w370961 hν hπ (fun i => (hz i).2) hξ
  refine ⟨fun σ => w481695 hM ν ϑ r z σ + w225675 ξ ^ 2 - w835303 L ν ϑ r z ξ σ + 3 * (r * ϑ) ^ 2 * w757149 ν σ,
    fun σ => ?_, ?_, fun σ h s => ?_⟩
  · by_cases h : Function.Injective (ν ∘ σ)
    · obtain ⟨Ξ, -, hd⟩ := w842053 hξ range h
      simp only [w757149, h, ite_true, mul_zero, add_zero]
      exact (sq_nonneg _).trans hd
    · simp only [w757149, h, ite_false, mul_one, w099517 hM h]
      nlinarith [w944540 (ν := ν) (z := z) range σ, sq_nonneg (w225675 ξ)]
  · have e := mul_le_mul_of_nonneg_left (w494879 (r := r) hν)
      (by positivity : (0 : ℝ) ≤ 3 * (r * ϑ) ^ 2)
    simp only [expect_add_distrib, expect_sub_distrib, ← mul_expect, Fintype.expect_const,
      w751741 w370961 hz, hξ.w304582]
    nlinarith [w209186 hM w370961 hν hz]
  · obtain ⟨Ξ, w000881, hd⟩ := w842053 hξ range h
    rw [← w000881 s]
    refine (pow_le_pow_left₀ dist_nonneg (L.w536773 s Ξ ξ) 2).trans (hd.trans_eq ?_)
    simp [w757149, h]

end w357961.w080701.w936444
