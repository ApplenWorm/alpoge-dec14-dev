module
public import P.M37907
public import P.M22506
public import P.M32979
public import P.M67410

@[expose] public section

noncomputable section
namespace w883580.v088177

open w883580.w825613 MeasureTheory Set w883580.w334753
open scoped ENNReal

def w070083 (B₁ A a : ℕ) : ℝ := a * w039292 B₁ / A

theorem w230210 {B₁ A : ℕ} (hB₁ : 2 ≤ B₁) (hA : 0 < A) {μ : ℝ} (hμ : 0 < μ) :
    |w039292 B₁ / A * ∑ a ∈ Finset.Icc 1 A, depth (w985889 B₁) (w070083 B₁ A a) μ / μ -
        w985889 B₁ / 96 * w155627 μ| ≤
      (1 + w985889 B₁ * w039292 B₁ / A) * min 1 (1 / μ) := by
  have hA' : (0 : ℝ) < A := by exact_mod_cast hA
  have w462342 : (12 : ℝ) ≤ (w985889 B₁ : ℝ) := by
    have : (2 : ℝ) ≤ B₁ := by exact_mod_cast hB₁
    simp only [w985889]; push_cast; linarith
  have hm : (0 : ℝ) < w985889 B₁ := by linarith
  have w463900 : 0 < Real.log (w985889 B₁ : ℝ) := Real.log_pos (by linarith)
  have w976298 : 0 < w039292 B₁ := by unfold w039292; positivity
  have w718249 : Real.log (w985889 B₁ : ℝ) ≤ w039292 B₁ := by unfold w039292; linarith
  have hf : Antitone fun c => depth (w985889 B₁) c μ := w818531 hm μ
  have w029106 : ∀ c, 0 ≤ depth (w985889 B₁) c μ := fun c => ENNReal.toReal_nonneg
  set h := w039292 B₁ / A with w362091
  have hh : 0 ≤ h := by positivity
  have w318764 : (A : ℝ) * h = w039292 B₁ := by rw [w362091]; field_simp
  obtain ⟨hR1, w043364⟩ := w425311 hf hh A
  rw [w318764] at hR1 w043364
  set F : ℕ → ℝ := fun k => depth (w985889 B₁) ((k : ℝ) * h) μ with hF
  set T := ∑ k ∈ Finset.range A, F (k + 1) with hT
  have w820559 : h * T ≤ ∫ c in (0 : ℝ)..w039292 B₁, depth (w985889 B₁) c μ := hR1
  have w427663 : ∑ k ∈ Finset.range A, F k = T + F 0 - F A := by
    have := Finset.sum_range_sub' F A
    rw [Finset.sum_sub_distrib] at this
    linarith
  have w660723 : ∫ c in (0 : ℝ)..w039292 B₁, depth (w985889 B₁) c μ ≤ h * (T + F 0 - F A) := by
    rw [← w427663]; exact w043364
  have hF0 : F 0 ≤ (w985889 B₁ : ℝ) * min μ 1 / 8 := by
    simp only [hF]; exact v468783 hm hμ
  have w786050 : 0 ≤ F A := w029106 _
  have hint := w996784 hm hμ
  have hsplit : ∫ c in Ioi 0, depth (w985889 B₁) c μ =
      (∫ c in (0 : ℝ)..w039292 B₁, depth (w985889 B₁) c μ) +
        ∫ c in Ioi (w039292 B₁), depth (w985889 B₁) c μ := by
    rw [intervalIntegral.integral_of_le w976298.le, ← setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
      (hint.mono_set Ioc_subset_Ioi_self) (hint.mono_set (Ioi_subset_Ioi w976298.le)),
      Ioc_union_Ioi_eq_Ioi w976298.le]
  have w735227 : 0 ≤ ∫ c in Ioi (w039292 B₁), depth (w985889 B₁) c μ :=
    setIntegral_nonneg measurableSet_Ioi (fun c _ => w029106 c)
  have w280896 := w285562 (by linarith : (1 : ℝ) ≤ w985889 B₁) hμ w718249
  have w446516 := w008795 hm hμ
  rw [← w913043 μ] at w446516
  have hsum : ∑ a ∈ Finset.Icc 1 A, depth (w985889 B₁) (w070083 B₁ A a) μ / μ = T / μ := by
    rw [← Finset.sum_div, w410806]
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [hF, w070083, w362091]
    congr 1; push_cast; ring
  rw [hsum]
  have w159613 : min 1 (1 / μ) = min μ 1 / μ := by rw [← min_div_div_right hμ.le, div_self hμ.ne']
  have w639332 : (w985889 B₁ : ℝ) * w039292 B₁ / A = w985889 B₁ * h := by rw [w362091]; ring
  rw [w159613, w639332]
  have w036682 : |h * T - μ * ((w985889 B₁ : ℝ) / 96 * w155627 μ)| ≤
      (1 + w985889 B₁ * h) * min μ 1 := by
    have e : μ * ((w985889 B₁ : ℝ) / 96 * w155627 μ) = ∫ c in Ioi 0, depth (w985889 B₁) c μ := by
      rw [w446516]; ring
    rw [e, hsplit, abs_le]
    have hp : 0 ≤ (w985889 B₁ : ℝ) * h * min μ 1 := by positivity
    have w152601 : h * F 0 ≤ h * ((w985889 B₁ : ℝ) * min μ 1 / 8) := mul_le_mul_of_nonneg_left hF0 hh
    have w670987 : 0 ≤ h * F A := mul_nonneg hh w786050
    have e2 : h * (T + F 0 - F A) = h * T + h * F 0 - h * F A := by ring
    have w694113 : (1 + (w985889 B₁ : ℝ) * h) * min μ 1 = min μ 1 + (w985889 B₁ : ℝ) * h * min μ 1 := by ring
    have w033666 : h * ((w985889 B₁ : ℝ) * min μ 1 / 8) = (w985889 B₁ : ℝ) * h * min μ 1 / 8 := by ring
    rw [w694113]
    constructor <;> linarith
  have w574061 : h * (T / μ) - (w985889 B₁ : ℝ) / 96 * w155627 μ =
      (h * T - μ * ((w985889 B₁ : ℝ) / 96 * w155627 μ)) / μ := by
    field_simp
  rw [w574061, abs_div, abs_of_pos hμ, mul_div_assoc']
  exact div_le_div_of_nonneg_right w036682 hμ.le

theorem w402745 {B₁ A : ℕ} (hB₁ : 2 ≤ B₁) (hA : w985889 B₁ ≤ A) {μ : ℝ}
    (hμ : 0 < μ) :
    |w039292 B₁ / A * ∑ a ∈ Finset.Icc 1 A, (v538031 B₁ (w070083 B₁ A a) μ : ℝ) -
        w985889 B₁ / 96 * w155627 μ| ≤ 7 * w039292 B₁ + 1 := by
  have w462342 := w697226 hB₁
  have w447083 : (w985889 B₁ : ℝ) ≤ A := by exact_mod_cast hA
  have hA' : (0 : ℝ) < A := by linarith
  have w671926 : 0 < A := by exact_mod_cast hA'
  have w976298 := w671641 hB₁
  have key := w230210 hB₁ w671926 hμ
  have w220495 : ∀ a ∈ Finset.Icc 1 A,
      depth (w985889 B₁) (w070083 B₁ A a) μ / μ ≤ v538031 B₁ (w070083 B₁ A a) μ ∧
        (v538031 B₁ (w070083 B₁ A a) μ : ℝ) ≤ depth (w985889 B₁) (w070083 B₁ A a) μ / μ + 6 := by
    intro a _
    have hc : 0 ≤ w070083 B₁ A a := by unfold w070083; positivity
    have h1 := w232335 hB₁ hc hμ
    have h2 := w065045 hB₁ hc hμ
    constructor
    · rw [div_le_iff₀ hμ]; linarith
    · rw [div_add' _ _ _ hμ.ne', le_div_iff₀ hμ]; linarith
  set w675108 := ∑ a ∈ Finset.Icc 1 A, depth (w985889 B₁) (w070083 B₁ A a) μ / μ with w238492
  set L := ∑ a ∈ Finset.Icc 1 A, (v538031 B₁ (w070083 B₁ A a) μ : ℝ) with hL
  have hs1 : w675108 ≤ L := Finset.sum_le_sum fun a ha => (w220495 a ha).1
  have w344415 : L ≤ w675108 + A * 6 := by
    have := Finset.sum_le_sum fun a ha => (w220495 a ha).2
    rw [Finset.sum_add_distrib, Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul] at this
    exact this
  set Ω := w039292 B₁ with w960449
  have hc1 : Ω / A * w675108 ≤ Ω / A * L := mul_le_mul_of_nonneg_left hs1 (by positivity)
  have w009678 : Ω / A * L ≤ Ω / A * w675108 + 6 * Ω := by
    have := mul_le_mul_of_nonneg_left w344415 (by positivity : 0 ≤ Ω / A)
    have e : Ω / A * (w675108 + A * 6) = Ω / A * w675108 + 6 * Ω := by field_simp
    linarith
  have w895078 : min 1 (1 / μ) ≤ 1 := min_le_left _ _
  have w534593 : 0 ≤ min 1 (1 / μ) := le_min zero_le_one (by positivity)
  have w460360 : (w985889 B₁ : ℝ) * Ω / A ≤ Ω := by
    rw [div_le_iff₀ hA']; nlinarith
  have hE : (1 + (w985889 B₁ : ℝ) * Ω / A) * min 1 (1 / μ) ≤ 1 + Ω := by
    have h0 : 0 ≤ (w985889 B₁ : ℝ) * Ω / A := by positivity
    nlinarith
  rw [abs_le] at key ⊢
  constructor <;> linarith [key.1, key.2]

end w883580.v088177
