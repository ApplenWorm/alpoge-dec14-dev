module

public import P.M53358
public import P.M47837
public import Mathlib.MeasureTheory.Integral.Average
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
public import Mathlib.MeasureTheory.Group.Integral
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

@[expose] public section

noncomputable section

namespace w920300.w403676.v821188

open w357961 w357961.w904492

theorem w869635 {A : v746865} (c : w569116 A.M) {κ : ℝ} (hκ : 0 < κ) {b : ℕ} (hb : 1 ≤ b) (w669257 : ℕ)
    {k : ℕ} (node : Fin k → ℤ) (w : Fin k → Nat.Primes → ℝ) (hw : ∀ v ℓ, 0 ≤ w v ℓ)
    (s : Fin k → Finset Nat.Primes) :
    ∃ θ : ℝ, 0 ≤ θ ∧ θ < b ∧
      ∑ v, ∑ ℓ ∈ s v, w v ℓ * ∑ i ∈ w897269 w669257 b, w883580.v121985 ℓ (w338620 c κ w669257 θ i) (node v : ZMod ℓ) b ≤
        (∑ v, ∑ ℓ ∈ s v, w v ℓ * w883580.v166931 ℓ c (node v : ZMod ℓ) b) / (κ * b) := by
  classical
  have w336326 : κ ≠ 0 := hκ.ne'
  have w055743 : (0 : ℝ) < b := by exact_mod_cast hb
  have hfi : ∀ (v : Fin k) (ℓ : Nat.Primes),
      MeasureTheory.Integrable fun a => w883580.v121985 ℓ (c.step a) (node v : ZMod ℓ) b :=
    fun v ℓ => w883580.w899436 ℓ c _ b
  have w029106 : ∀ (v : Fin k) (ℓ : Nat.Primes) (a : ℝ), 0 ≤ w883580.v121985 ℓ (c.step a) (node v : ZMod ℓ) b :=
    fun v ℓ a => w883580.w866371 ℓ (c.deg a) _ b
  have hcomp : ∀ (v : Fin k) (ℓ : Nat.Primes) (i : ℕ), MeasureTheory.Integrable
      (fun θ : ℝ => w883580.v121985 ℓ (c.step (κ * ((i : ℝ) - w669257 - θ))) (node v : ZMod ℓ) b) := by
    intro v ℓ i
    have h1 := (hfi v ℓ).comp_add_left (κ * ((i : ℝ) - w669257))
    have h2 := h1.comp_mul_left' (R := -κ) (neg_ne_zero.2 w336326)
    refine h2.congr (Filter.Eventually.of_forall fun θ => ?_)
    show w883580.v121985 ℓ (c.step _) _ b = w883580.v121985 ℓ (c.step _) _ b
    congr 2
    ring
  have hA : ∀ (v : Fin k) (ℓ : Nat.Primes) (i : ℕ),
      ∫ θ in Set.Ico (0 : ℝ) b, w883580.v121985 ℓ (c.step (κ * ((i : ℝ) - w669257 - θ))) (node v : ZMod ℓ) b =
        κ⁻¹ * ∫ a in Set.Ioc (κ * ((i : ℝ) - w669257) - κ * b) (κ * ((i : ℝ) - w669257)),
          w883580.v121985 ℓ (c.step a) (node v : ZMod ℓ) b := by
    intro v ℓ i
    rw [MeasureTheory.integral_Ico_eq_integral_Ioc, ← intervalIntegral.integral_of_le w055743.le]
    have e : (fun θ : ℝ => w883580.v121985 ℓ (c.step (κ * ((i : ℝ) - w669257 - θ))) (node v : ZMod ℓ) b) =
        fun x => (fun a => w883580.v121985 ℓ (c.step a) (node v : ZMod ℓ) b) (κ * ((i : ℝ) - w669257) - κ * x) := by
      funext θ
      show w883580.v121985 ℓ (c.step _) _ b = w883580.v121985 ℓ (c.step _) _ b
      congr 2
      ring
    have hc := intervalIntegral.integral_comp_sub_mul
      (f := fun a => w883580.v121985 ℓ (c.step a) (node v : ZMod ℓ) b) (a := 0) (b := (b : ℝ)) w336326 (κ * ((i : ℝ) - w669257))
    rw [e, hc, mul_zero, sub_zero, intervalIntegral.integral_of_le (by nlinarith), smul_eq_mul]
  have hB : ∀ (v : Fin k) (ℓ : Nat.Primes),
      ∑ i ∈ w897269 w669257 b, ∫ a in Set.Ioc (κ * ((i : ℝ) - w669257) - κ * b) (κ * ((i : ℝ) - w669257)),
          w883580.v121985 ℓ (c.step a) (node v : ZMod ℓ) b ≤ w883580.v166931 ℓ c (node v : ZMod ℓ) b := by
    intro v ℓ
    have hmem : ∀ i ∈ w897269 w669257 b, ∃ t : ℕ, i = t * b := fun i hi => by
      unfold w897269 at hi
      obtain ⟨t, -, rfl⟩ := Finset.mem_image.1 hi
      exact ⟨t, rfl⟩
    rw [← MeasureTheory.integral_biUnion_finset (w897269 w669257 b) (fun i _ => measurableSet_Ioc) ?_
      (fun i _ => (hfi v ℓ).integrableOn)]
    · exact MeasureTheory.setIntegral_le_integral (hfi v ℓ) (Filter.Eventually.of_forall (w029106 v ℓ))
    · intro i hi j hj hij
      obtain ⟨t1, rfl⟩ := hmem i (Finset.mem_coe.1 hi)
      obtain ⟨t2, rfl⟩ := hmem j (Finset.mem_coe.1 hj)
      have ht : t1 ≠ t2 := fun h => hij (by rw [h])
      show Disjoint (Set.Ioc _ _) (Set.Ioc _ _)
      rw [Set.Ioc_disjoint_Ioc]
      rcases Nat.lt_or_gt_of_ne ht with h | h
      · have h' : ((t1 * b : ℕ) : ℝ) + b ≤ ((t2 * b : ℕ) : ℝ) := by
          have : t1 * b + b ≤ t2 * b := by nlinarith
          exact_mod_cast this
        refine min_le_of_left_le (le_max_of_le_right ?_)
        have := mul_le_mul_of_nonneg_left (show ((t1 * b : ℕ) : ℝ) - w669257 ≤ ((t2 * b : ℕ) : ℝ) - w669257 - b by linarith) hκ.le
        linarith
      · have h' : ((t2 * b : ℕ) : ℝ) + b ≤ ((t1 * b : ℕ) : ℝ) := by
          have : t2 * b + b ≤ t1 * b := by nlinarith
          exact_mod_cast this
        refine min_le_of_right_le (le_max_of_le_left ?_)
        have := mul_le_mul_of_nonneg_left (show ((t2 * b : ℕ) : ℝ) - w669257 ≤ ((t1 * b : ℕ) : ℝ) - w669257 - b by linarith) hκ.le
        linarith
  have w498175 : MeasureTheory.Integrable fun θ : ℝ => ∑ v, ∑ ℓ ∈ s v, w v ℓ *
      ∑ i ∈ w897269 w669257 b, w883580.v121985 ℓ (c.step (κ * ((i : ℝ) - w669257 - θ))) (node v : ZMod ℓ) b :=
    MeasureTheory.integrable_finset_sum _ fun v _ => MeasureTheory.integrable_finset_sum _ fun ℓ _ =>
      (MeasureTheory.integrable_finset_sum _ fun i _ => hcomp v ℓ i).const_mul (w v ℓ)
  have hint : ∫ θ in Set.Ico (0 : ℝ) b, (∑ v, ∑ ℓ ∈ s v, w v ℓ *
      ∑ i ∈ w897269 w669257 b, w883580.v121985 ℓ (c.step (κ * ((i : ℝ) - w669257 - θ))) (node v : ZMod ℓ) b) ≤
      κ⁻¹ * ∑ v, ∑ ℓ ∈ s v, w v ℓ * w883580.v166931 ℓ c (node v : ZMod ℓ) b := by
    rw [MeasureTheory.integral_finset_sum _ fun v _ => (MeasureTheory.integrable_finset_sum _ fun ℓ _ =>
      (MeasureTheory.integrable_finset_sum _ fun i _ => hcomp v ℓ i).const_mul (w v ℓ)).integrableOn]
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun v _ => ?_
    rw [MeasureTheory.integral_finset_sum _ fun ℓ _ =>
      ((MeasureTheory.integrable_finset_sum _ fun i _ => hcomp v ℓ i).const_mul (w v ℓ)).integrableOn]
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun ℓ _ => ?_
    rw [MeasureTheory.integral_const_mul, MeasureTheory.integral_finset_sum _ fun i _ => (hcomp v ℓ i).integrableOn]
    simp_rw [hA v ℓ]
    rw [← Finset.mul_sum]
    have h1 := hB v ℓ
    have hw0 := hw v ℓ
    have w227262 : 0 ≤ κ⁻¹ := inv_nonneg.2 hκ.le
    calc w v ℓ * (κ⁻¹ * ∑ i ∈ w897269 w669257 b, ∫ a in Set.Ioc (κ * ((i : ℝ) - w669257) - κ * b) (κ * ((i : ℝ) - w669257)),
          w883580.v121985 ℓ (c.step a) (node v : ZMod ℓ) b)
        ≤ w v ℓ * (κ⁻¹ * w883580.v166931 ℓ c (node v : ZMod ℓ) b) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h1 w227262) hw0
      _ = κ⁻¹ * (w v ℓ * w883580.v166931 ℓ c (node v : ZMod ℓ) b) := by ring
  have hμ : MeasureTheory.volume (Set.Ico (0 : ℝ) b) ≠ 0 := by
    rw [Real.volume_Ico]
    exact (ENNReal.ofReal_pos.2 (by linarith)).ne'
  have hμ₁ : MeasureTheory.volume (Set.Ico (0 : ℝ) b) ≠ ⊤ := by
    rw [Real.volume_Ico]
    exact ENNReal.ofReal_ne_top
  obtain ⟨θ, hθs, hθ⟩ := MeasureTheory.exists_le_setAverage hμ hμ₁ w498175.integrableOn
  refine ⟨θ, hθs.1, hθs.2, ?_⟩
  rw [MeasureTheory.setAverage_eq, Real.volume_real_Ico_of_le w055743.le, sub_zero, smul_eq_mul] at hθ
  have w521748 : 0 ≤ (b : ℝ)⁻¹ := inv_nonneg.2 w055743.le
  have h2 := mul_le_mul_of_nonneg_left hint w521748
  have e : (b : ℝ)⁻¹ * (κ⁻¹ * ∑ v, ∑ ℓ ∈ s v, w v ℓ * w883580.v166931 ℓ c (node v : ZMod ℓ) b) =
      (∑ v, ∑ ℓ ∈ s v, w v ℓ * w883580.v166931 ℓ c (node v : ZMod ℓ) b) / (κ * b) := by
    field_simp
  show (∑ v, ∑ ℓ ∈ s v, w v ℓ *
      ∑ i ∈ w897269 w669257 b, w883580.v121985 ℓ (c.step (κ * ((i : ℝ) - w669257 - θ))) (node v : ZMod ℓ) b) ≤ _
  linarith

end w920300.w403676.v821188
