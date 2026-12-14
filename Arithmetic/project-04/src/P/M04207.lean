module

public import P.M31764

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators
noncomputable section
namespace w357961.w560388.w779380.w049257

theorem w762698 {v : ℝ≥0} {c s : ℝ} (hc : 0 < c) (w573381 : (v : ℝ) ≤ c) (hs : 0 ≤ s) :
    (gaussianReal 0 v).real (Set.Ici s) ≤ Real.exp (-s ^ 2 / (2 * c)) := by
  have w127860 := measure_ge_le_exp_mul_mgf (μ := gaussianReal 0 v) (X := id) (t := s / c) s (by positivity)
    (integrable_exp_mul_gaussianReal _)
  rw [mgf_id_gaussianReal, ← Real.exp_add] at w127860
  refine w127860.trans (Real.exp_le_exp.2 ?_)
  have var : (v : ℝ) * (s / c) ^ 2 ≤ c * (s / c) ^ 2 := by gcongr
  have : -(s / c) * s + c * (s / c) ^ 2 / 2 = -s ^ 2 / (2 * c) := by field_simp; ring
  linarith

variable {J : Type} [Fintype J]

private theorem w261796 (φ : StrongDual ℝ ((J → ℝ) × ℝ)) : ∃ (c : J → ℝ) (b : ℝ),
    ⇑φ = fun q => ∑ i, c i * q.1 i + b * q.2 := by
  classical
  refine ⟨fun i => φ (Pi.single i 1, 0), φ (0, 1), funext fun q => ?_⟩
  have split : q = ∑ i, q.1 i • ((Pi.single i 1, 0) : (J → ℝ) × ℝ) + q.2 • (0, 1) := by
    ext i <;> simp [Prod.fst_sum, Prod.snd_sum, Pi.single_apply]
  conv_lhs => rw [split]
  simp only [map_add, map_sum, _root_.map_smul, smul_eq_mul, mul_comm]

theorem w436136 (μ : Measure ((J → ℝ) × ℝ)) [IsProbabilityMeasure μ] {v r : J → ℝ} {N : ℝ} (w573381 : ∀ i, 0 ≤ v i)
    (hN : ∑ i, r i ^ 2 * v i ≤ N)
    (law : ∀ (c : J → ℝ) (b : ℝ), μ.map (fun q => ∑ i, c i * q.1 i + b * q.2) =
      gaussianReal 0 (∑ i, c i ^ 2 * v i + 2 * b * ∑ i, c i * (r i * v i) + b ^ 2 * N).toNNReal) :
    μ.map (fun q => (q.1, q.2 - ∑ i, r i * q.1 i)) =
      (μ.map Prod.fst).prod (gaussianReal 0 (N - ∑ i, r i ^ 2 * v i).toNNReal) := by
  refine Measure.ext_of_charFunDual (funext fun φ => ?_)
  obtain ⟨c, b, form⟩ := w261796 φ
  have left : ⇑(φ.comp (.inl ℝ (J → ℝ) ℝ)) ∘ Prod.fst = fun q : (J → ℝ) × ℝ => ∑ i, c i * q.1 i + 0 * q.2 :=
    funext fun q => by simp [form]
  have right : ⇑(φ.comp (.inr ℝ (J → ℝ) ℝ)) = (b * ·) := funext fun t => by simp [form]
  have both : (⇑φ ∘ fun q : (J → ℝ) × ℝ => (q.1, q.2 - ∑ i, r i * q.1 i)) =
      fun q => ∑ i, (c i - b * r i) * q.1 i + b * q.2 := funext fun q => by
    simp only [form, Function.comp, sub_mul, Finset.sum_sub_distrib, mul_sub, Finset.mul_sum, mul_assoc]
    ring
  have var : ∑ i, (c i - b * r i) ^ 2 * v i + 2 * b * ∑ i, (c i - b * r i) * (r i * v i) + b ^ 2 * N =
      ∑ i, c i ^ 2 * v i + b ^ 2 * (N - ∑ i, r i ^ 2 * v i) := by
    rw [mul_sub, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, add_sub_left_comm, ← Finset.sum_sub_distrib,
      add_comm]
    exact congrArg _ (Finset.sum_congr rfl fun i _ => by ring)
  have pos : 0 ≤ ∑ i, c i ^ 2 * v i := Finset.sum_nonneg fun i _ => mul_nonneg (sq_nonneg _) (w573381 i)
  have pos' := sub_nonneg.2 hN
  rw [charFunDual_prod]
  simp only [charFunDual_eq_charFun_map_one]
  rw [Measure.map_map (by fun_prop) (by fun_prop), Measure.map_map (by fun_prop) measurable_fst, left, right, both,
    law, law, var, gaussianReal_map_const_mul]
  simp only [charFun_gaussianReal, ← Complex.exp_add]
  congr 1
  simp [Real.coe_toNNReal _ pos, Real.coe_toNNReal _ pos', add_div,
    Real.coe_toNNReal _ (add_nonneg pos (mul_nonneg (sq_nonneg b) pos'))]
  ring

theorem w962781 (μ : Measure ((J → ℝ) × ℝ)) [IsProbabilityMeasure μ] {v r : J → ℝ} {N w : ℝ}
    (w573381 : ∀ i, 0 ≤ v i) (hN : ∑ i, r i ^ 2 * v i ≤ N) (hw : 0 < w) (hN' : N - ∑ i, r i ^ 2 * v i ≤ w)
    (law : ∀ (c : J → ℝ) (b : ℝ), μ.map (fun q => ∑ i, c i * q.1 i + b * q.2) =
      gaussianReal 0 (∑ i, c i ^ 2 * v i + 2 * b * ∑ i, c i * (r i * v i) + b ^ 2 * N).toNNReal)
    {A : Set (J → ℝ)} (hA : MeasurableSet A) {a s : ℝ} (hs : 0 ≤ s) (h : ∀ q ∈ A, ∑ i, r i * q i + s ≤ a) :
    μ.real (A ×ˢ Set.Ici a) ≤ Real.exp (-s ^ 2 / (2 * w)) * (μ.map Prod.fst).real A := by
  have sub : A ×ˢ Set.Ici a ⊆ (fun q : (J → ℝ) × ℝ => (q.1, q.2 - ∑ i, r i * q.1 i)) ⁻¹' (A ×ˢ Set.Ici s) :=
    fun q hq => ⟨hq.1, le_sub_iff_add_le'.2 ((h _ hq.1).trans hq.2)⟩
  refine (measureReal_mono sub).trans ?_
  rw [← map_measureReal_apply (by fun_prop) (hA.prod measurableSet_Ici), w436136 μ w573381 hN law, measureReal_prod_prod,
    mul_comm]
  exact mul_le_mul_of_nonneg_right (w762698 hw ((Real.coe_toNNReal _ (sub_nonneg.2 hN)).trans_le hN') hs)
    measureReal_nonneg

def flat (B : Type) : v080436 B ≃ᵐ (B × Bool → ℝ) where
  toFun ω q := if q.2 then (ω q.1).2 else (ω q.1).1
  invFun x β := (x (β, false), x (β, true))
  left_inv ω := by simp
  right_inv x := funext fun ⟨β, b⟩ => by cases b <;> simp
  measurable_toFun := measurable_pi_iff.2 fun ⟨β, b⟩ => by cases b <;> simp <;> fun_prop
  measurable_invFun := by simp only [Equiv.coe_fn_symm_mk]; fun_prop

theorem w521408 {B : Type} (ω : v080436 B) (β : B) : flat B ω (β, false) = (ω β).1 := rfl
theorem w455928 {B : Type} (ω : v080436 B) (β : B) : flat B ω (β, true) = (ω β).2 := rfl

theorem w975475 {B : Type} [Fintype B] (j : B → ℕ) (κ : ℝ) :
    (w733344 j κ).map (flat B) = Measure.pi fun q => gaussianReal 0 ((j q.1 + 1) * κ).toNNReal := by
  refine (Measure.pi_eq fun s hs => ?_).symm
  have pre : flat B ⁻¹' Set.univ.pi s = Set.univ.pi fun β => s (β, false) ×ˢ s (β, true) := by
    ext ω
    simp [w521408, w455928, forall_and]
  rw [MeasurableEquiv.map_apply, pre, w733344, Measure.pi_pi, Fintype.prod_prod_type]
  simp only [Measure.prod_prod, Fintype.prod_bool, mul_comm]

end w357961.w560388.w779380.w049257
