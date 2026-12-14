module

public import P.M44995
public import P.M60011
import P.M29647
import P.M59634
import P.M35781

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace w357961.w080701
open w903466 v767560

variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K]
variable {M N : w322504.{0} K} {a : w696799 (w921064 p) M} {b : w696799 (w921064 p) N}
namespace w882689
open v287062 w631581
variable [IsAlgClosed K] (hM : M.v296260 = 1) {X : v287062 a} (B : w882689 X)
include hM
private theorem w340363 (γ : w354910) {A : Set ℝ} (hA : MeasurableSet A) {n : ℤ} (h : A ⊆ γ.v500975 n) :
    (B.w740982 (γ.on hA)).w775541 := by
  have w173384 := (B.w190132 A (w354910.v011996.on hA) fun _ => rfl).w676281 hM n
  refine w173384.congr hM (w136838 (B.w353419 fun μ hμ => ?_))
  change A.indicator γ.1 μ = _ * A.indicator Real.toNNReal μ
  by_cases hμA : μ ∈ A
  · rw [Set.indicator_of_mem hμA, Set.indicator_of_mem hμA]
    apply NNReal.coe_injective
    rw [h hμA, NNReal.coe_mul, Real.coe_toNNReal _ (zero_le_one.trans hμ.1), mul_comm]
    simp
  · rw [Set.indicator_of_notMem hμA, Set.indicator_of_notMem hμA, mul_zero]
private theorem w727315 (γ : w354910) {A A' : Set ℝ} (hA : MeasurableSet A) (hA' : MeasurableSet A')
    (h : Disjoint A A') (h₁ : (B.w740982 (γ.on hA)).w775541) (h₂ : (B.w740982 (γ.on hA')).w775541) :
    (B.w740982 (γ.on (hA.union hA'))).w775541 := by
  refine w775541.v078602 hM (B.add (γ.on hA) (γ.on hA') _ (congrFun (Set.indicator_union_of_disjoint h γ.1))) ?_ h₁ h₂
  rw [B.w360990]
  refine integral_eq_zero_of_ae (.of_forall fun μ => ?_)
  change ((A.indicator γ.1 μ : ℝ≥0) * (A'.indicator γ.1 μ : ℝ≥0) : ℝ) = 0
  by_cases hμ : μ ∈ A
  · simp [Set.indicator_of_notMem (Set.disjoint_left.1 h hμ)]
  · simp [Set.indicator_of_notMem hμ]
private theorem w062756 (γ : w354910) (s : Finset ℤ) :
    (B.w740982 (γ.on (s.measurableSet_biUnion fun n _ => γ.w947373 n))).w775541 := by
  induction s using Finset.induction_on with
  | empty => exact B.w340363 hM γ _ (n := 0) (by simp)
  | insert n s _ ih =>
    have hs := s.measurableSet_biUnion fun n _ => γ.w947373 n
    have h := B.w727315 hM γ hs ((γ.w947373 n).diff hs) Set.disjoint_sdiff_right ih
      (B.w340363 hM γ _ Set.sdiff_subset)
    simpa only [Finset.set_biUnion_insert, Set.union_sdiff_self, Set.union_comm] using h
omit [IsAlgClosed K] hM in
private theorem w139417 (γ : w354910) {A : ℕ → Set ℝ} (hA : ∀ n, MeasurableSet (A n))
    (h : ∀ μ ∈ Set.Ico (1 : ℝ) p, γ.1 μ = 0 ∨ ∀ᶠ n in atTop, μ ∈ A n) :
    w977758 (fun n => B.w740982 (γ.on (hA n))) (B.w740982 γ) := by
  have lim : Tendsto (fun n => ∫ μ, ((γ.on (hA n)).1 μ - γ.1 μ : ℝ) ^ 2 ∂B.m) atTop (𝓝 (∫ _, 0 ∂B.m)) := by
    refine tendsto_integral_of_dominated_convergence _ (fun n => ?_) (B.v154376 γ γ)
      (fun n => .of_forall fun μ => ?_) (B.w499718.mono fun μ hμ => tendsto_const_nhds.congr' ?_)
    · exact (((γ.on (hA n)).2.1.coe_nnreal_real.sub γ.2.1.coe_nnreal_real).pow_const 2).aestronglyMeasurable
    · by_cases hμ : μ ∈ A n
      · simp [w354910.on, hμ, mul_self_nonneg]
      · simp [w354910.on, hμ, sq]
    · rcases h μ hμ with h | h
      · exact .of_forall fun n => by by_cases hn : μ ∈ A n <;> simp [w354910.on, hn, h]
      · exact h.mono fun n hn => by simp [w354910.on, hn]
  have root := lim.sqrt
  rw [integral_zero, Real.sqrt_zero] at root
  constructor <;> refine tendsto_iff_dist_tendsto_zero.2 (root.congr fun n => ?_)
  · rw [← (B.w375710 _ _).1, Real.sqrt_sq dist_nonneg]
  · rw [← (B.w375710 _ _).2, Real.sqrt_sq dist_nonneg]
theorem w325923 (γ : w354910) (h : ∀ μ ∈ Set.Ico (1 : ℝ) p, γ.1 μ = 0 ∨ ∃ n : ℤ, γ.1 μ = μ * (p : ℝ) ^ n) :
    (B.w740982 γ).w775541 := by
  have lim := B.w139417 γ (fun N : ℕ => (Finset.Icc (-N : ℤ) N).measurableSet_biUnion fun n _ => γ.w947373 n)
    fun μ hμ => (h μ hμ).imp_right fun ⟨n, hn⟩ => (eventually_ge_atTop n.natAbs).mono fun N hN =>
      Set.mem_biUnion (Finset.mem_coe.2 (Finset.mem_Icc.2 ⟨by omega, by omega⟩)) hn
  exact w775541.w878232 hM (fun N => B.w062756 hM γ _) lim.1 lim.2
theorem w295162 (γ : w354910) : (B.w740982 γ.v365686).w775541 := B.w325923 hM _ fun _ => γ.w479151
theorem w107455 (γ : w354910) (s) :
    (B.w740982 γ).star 1 (v343061 p s) = (B.w740982 ((γ.w929785.add γ.w359030).smul 2)).w803705 s := by
  have smul := fun c (δ : w354910 (p := p)) => B.smul c δ (δ.smul c) fun _ => rfl
  have le : ∀ {c} {δ δ' : w354910 (p := p)}, (∀ μ ∈ Set.Ico (1 : ℝ) p, δ.1 μ ≤ c * δ'.1 μ) →
      Le (B.w740982 δ) (c • B.w740982 δ') := fun h => (B.v086543 (γ' := .smul _ _) h).congr (w759140 _) (smul _ _)
  have hW := B.add (γ.smul (p + 1)) (γ.w929785.smul 2) (.add _ _) fun _ => rfl
  have hW' : w499469 (B.w740982 (γ.v365686.smul 2)) (B.w740982 (γ.w359030.smul 2)) _ :=
    B.w107974 (w570956 := (γ.smul (p + 1)).add (γ.w929785.smul 2)) fun _ => γ.v975481
  have w775305 : w087324 (B.w740982 (γ.w359030.smul 2)) (B.w740982 (γ.w929785.smul 2)) = 0 := by
    rw [B.w360990]
    refine integral_eq_zero_of_ae (.of_forall fun μ => ?_)
    change ((2 * γ.w359030.1 μ : ℝ≥0) * (2 * γ.w929785.1 μ : ℝ≥0) : ℝ) = 0
    rw [← NNReal.coe_mul, mul_mul_mul_comm, γ.w177118, mul_zero, NNReal.coe_zero]
  rw [w896316 hM (B.w295162 hM γ) (B.v086543 fun _ => γ.v539194) (le fun _ => γ.v227764)
    (le fun _ => γ.w087624) (le fun μ _ => γ.w822731 μ) (B.v670676 _ _) w775305
    (w059087 hW (smul _ _) (w759140 _) (w759140 _)) (w059087 hW' (smul _ _) (w759140 _) (w759140 _))]
  exact ((B.add _ _ _ fun μ => (mul_add _ _ _).trans (add_comm _ _)).w803705 s).symm
theorem w027139 (γ : w354910) : (B.w740982 γ).S ^ 2 = γ.w617790 B.m := by
  rw [← v287062.v660773 (B.w740982 γ), ← w210940 hM _ 1 (v343061 p OnePoint.infty), B.w107455 hM, w220196,
    ← w946482, B.w360990, ← integral_div]
  refine B.w835305 fun μ hμ => ?_
  rw [← γ.w241825 hμ]
  change ((2 * (γ.w929785.1 μ + γ.w359030.1 μ) : ℝ≥0) * (2 * (γ.w929785.1 μ + γ.w359030.1 μ) : ℝ≥0) : ℝ) / 2 = _
  push_cast
  ring
private theorem w594026 {γ δ : w354910} (hδ : (B.w740982 δ).w775541) (h : ∀ μ ∈ Set.Ico (1 : ℝ) p,
    ((p + 1) * γ.1 μ / 2 - δ.1 μ : ℝ) ^ 2 = ((p + 1) * γ.1 μ / 2 - w354910.w747087 p (γ.1 μ) μ) ^ 2) :
    w970258 (B.w740982 γ) (B.w740982 δ) := by
  refine ⟨B.v670676 γ δ, hδ, (sq_eq_sq₀ (w603083 _) dist_nonneg).1 ?_⟩
  change (B.w740982 γ).S ^ 2 = w938749 _ _ ^ 2
  have e : γ.w617790 B.m = (∫ μ, ((p + 1) * γ.1 μ - 2 * δ.1 μ : ℝ) ^ 2 ∂B.m) / 2 := by
    rw [← integral_div]
    exact B.w835305 fun μ hμ => by rw [← h μ hμ]; ring
  rw [B.w027139 hM, w621962 (B.v670676 γ δ), e, w098403, w946482, w946482]
  ring
theorem w645476 (γ : w354910) : w970258 (B.w740982 γ) (B.w740982 γ.v365686) :=
  B.w594026 hM (B.w295162 hM γ) fun _ hμ => by rw [γ.v515482 hμ]
set_option linter.unusedSectionVars false in
theorem w196971 (γ : w354910) (i) : w225675 (B.w499190 γ.w929785 γ.w359030 i) ^ 2 = γ.w617790 B.m / 2 := by
  rw [w302125, w354910.w617790, ← integral_div]
  exact B.w835305 fun μ hμ => by rw [← γ.w977352 hμ]; ring
theorem w349148 {l l' : ℝ≥0} (h0 : 0 < l) (h : l < l') (h' : l' < p * l) :
    w970258 (B.w740982 (w354910.const l).v365686) (B.w740982 (w354910.const l').v365686) := by
  refine B.w594026 hM (B.w295162 hM _) fun μ hμ => ?_
  have hμ0 := one_pos.trans_le hμ.1
  rw [w354910.v515482 _ hμ, w354910.v515482 _ hμ]
  simp only [w354910.const]
  rw [w354910.w059247 (t := l) h0 hμ0]
  rcases w354910.w204684 (p := p) (t := l) (t' := l') h0 hμ0 h h' with e | e
  · rw [e]
  · rw [e]
    ring
theorem w757756 (l : ℝ≥0) (hl : 0 < l) : w225675 (X.star l OnePoint.infty) ^ 2 =
    ∫ μ, 2 * ((p + 1) * l / 2 - μ * (p : ℝ) ^ ⌈Real.logb p (l / μ)⌉) ^ 2 ∂B.m := by
  rw [w210940 hM, ← (B.w721083 l).S hM, B.w027139 hM]
  simp only [w354910.w617790, w354910.const, w354910.w747087, NNReal.coe_eq_zero, hl.ne', ↓reduceIte]
end w882689

end w357961.w080701
