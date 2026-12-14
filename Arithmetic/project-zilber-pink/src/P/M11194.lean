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
variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [Infinite K] [CharP K p] [PerfectRing K p]
  [Algebra (ZMod p) K]
variable {M N : w322504.{0} K} {a : w696799 (w921064 p) M} {b : w696799 (w921064 p) N}
namespace w882689
open v287062 w631581
variable [IsAlgClosed K] (hM : M.v296260 = 1) {X : v287062 a} (B : w882689 X)
include hM
private theorem w340363 (γ : w354910) {A : Set ℝ} (hA : MeasurableSet A) {n : ℤ}
    (h : A ⊆ γ.v500975 n) : (B.w740982 (γ.on hA)).w775541 := by
  refine ((B.w190132 A _ fun _ => rfl).w676281 hM n).congr hM
    (w136838 (B.w353419 (γ := (w354910.v011996 (p := p)).on hA) fun μ hμ => ?_))
  change A.indicator γ.1 μ = _ * A.indicator Real.toNNReal μ
  by_cases hμA : μ ∈ A
  · rw [Set.indicator_of_mem hμA, Set.indicator_of_mem hμA]
    exact NNReal.eq <| by
      rw [NNReal.coe_mul, Real.coe_toNNReal _ (by linarith [hμ.1]), h hμA]; push_cast; ring
  · simp [hμA]
private theorem w062756 (γ : w354910) (s : Finset ℤ)
    (hs : MeasurableSet (⋃ n ∈ s, γ.v500975 n)) : (B.w740982 (γ.on hs)).w775541 := by
  induction s using Finset.induction_on with
  | empty =>
    refine (w997489 hM (B.w740982 γ)).congr hM (w136838 (B.w353419 fun μ _ => ?_))
    simp [w354910.on]
  | insert n s hn ih =>
    have hA := s.measurableSet_biUnion fun n _ => γ.w947373 n
    have hd : ∀ μ ∈ Set.Ico (1 : ℝ) p, μ ∉ γ.v500975 n ∩ ⋃ m ∈ s, γ.v500975 m := fun μ hμ ⟨hn', hs⟩ => by
      obtain ⟨m, hm, hs⟩ := Set.mem_iUnion₂.1 hs
      have hp := w354910.w459553 (p := p)
      refine hn (zpow_right_injective₀ (by linarith) hp.ne' (mul_left_cancel₀ ?_
        ((hn' : _ = _).symm.trans hs)) ▸ hm)
      linarith [hμ.1]
    revert hs
    rw [Finset.set_biUnion_insert]
    refine fun _ => w775541.v078602 hM (B.w107974 (γ := γ.on (γ.w947373 n))
      (γ' := γ.on hA) fun μ hμ => Set.indicator_union_of_notMem_inter (hd μ hμ) γ.1) ?_
      (w340363 hM B γ _ subset_rfl) (ih _)
    rw [B.w360990, ← integral_zero ℝ ℝ]
    refine B.w835305 fun μ hμ => ?_
    change ((Set.indicator _ γ.1 μ : ℝ≥0) : ℝ) * (Set.indicator _ γ.1 μ : ℝ≥0) = 0
    by_cases h : μ ∈ γ.v500975 n
    · simp [Set.indicator_of_notMem fun h' => hd μ hμ ⟨h, h'⟩]
    · simp [h]
omit [IsAlgClosed K] hM in
private theorem w139417 (γ : w354910) {A : ℕ → Set ℝ} (hA : ∀ n, MeasurableSet (A n))
    (h : ∀ μ ∈ Set.Ico (1 : ℝ) p, γ.1 μ = 0 ∨ ∀ᶠ n in atTop, μ ∈ A n) :
    w977758 (fun n => B.w740982 (γ.on (hA n))) (B.w740982 γ) := by
  have := B.fin
  obtain ⟨C, hC⟩ := γ.2.2
  have hI := tendsto_integral_of_dominated_convergence (f := 0) (fun _ => (C : ℝ) ^ 2)
    (fun n => (((γ.on (hA n)).2.1.coe_nnreal_real.sub γ.2.1.coe_nnreal_real).pow_const
      2).aestronglyMeasurable) (integrable_const _) (fun n => B.w499718.mono fun μ hμ => ?_)
    (B.w499718.mono fun μ hμ => ?_)
  · have hs := hI.sqrt
    simp only [Pi.zero_apply, integral_zero, Real.sqrt_zero] at hs
    exact ⟨tendsto_iff_dist_tendsto_zero.2 (hs.congr fun n =>
        (congrArg Real.sqrt (B.w375710 (γ.on (hA n)) γ).1).symm.trans (Real.sqrt_sq dist_nonneg)),
      tendsto_iff_dist_tendsto_zero.2 (hs.congr fun n =>
        (congrArg Real.sqrt (B.w375710 (γ.on (hA n)) γ).2).symm.trans (Real.sqrt_sq dist_nonneg))⟩
  · have h₁ : (((A n).indicator γ.1 μ : ℝ≥0) : ℝ) ≤ γ.1 μ :=
      NNReal.coe_le_coe.2 (Set.indicator_le_self _ _ μ)
    have h₂ : (γ.1 μ : ℝ) ≤ C := hC ⟨μ, hμ, rfl⟩
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    change (((A n).indicator γ.1 μ : ℝ≥0) - γ.1 μ : ℝ) ^ 2 ≤ _
    nlinarith [((A n).indicator γ.1 μ).2]
  · rcases h μ hμ with h0 | w000881
    · simp [w354910.on, Set.indicator, h0]
    · exact tendsto_const_nhds.congr' (w000881.mono fun n hn => by simp [w354910.on, hn])
theorem w325923 (γ : w354910)
    (h : ∀ μ ∈ Set.Ico (1 : ℝ) p, γ.1 μ = 0 ∨ ∃ n : ℤ, γ.1 μ = μ * (p : ℝ) ^ n) :
    (B.w740982 γ).w775541 := by
  have hA := fun N : ℕ =>
    (Finset.Icc (-(N : ℤ)) N).measurableSet_biUnion fun n _ => γ.w947373 n
  have hl := w139417 B γ hA fun μ hμ => (h μ hμ).imp_right fun ⟨n, hn⟩ =>
    (eventually_ge_atTop n.natAbs).mono fun N hN =>
      Set.mem_iUnion₂.2 ⟨n, Finset.mem_Icc.2 ⟨by omega, by omega⟩, hn⟩
  exact w775541.w878232 hM (fun N => w062756 hM B γ _ _) hl.1 hl.2
theorem w295162 (γ : w354910) : (B.w740982 γ.v365686).w775541 :=
  w325923 hM B γ.v365686 fun _ => γ.w479151
theorem w107455 (γ : w354910) (s) :
    (B.w740982 γ).star 1 (v343061 p s) = (B.w740982 ((γ.w929785.add γ.w359030).smul 2)).w803705 s := by
  have le : ∀ {δ δ' : w354910} {c : ℝ≥0}, (∀ μ ∈ Set.Ico (1 : ℝ) p, δ.1 μ ≤ c * δ'.1 μ) →
      Le (B.w740982 δ) (c • B.w740982 δ') := fun {δ δ' c} h =>
    (B.v086543 (γ' := δ'.smul c) h).congr (w759140 _) (B.w353419 fun _ _ => rfl)
  rw [(B.w107974 (γ := γ.w359030.smul 2) (γ' := γ.w929785.smul 2) (w570956 := (γ.w929785.add γ.w359030).smul 2)
    fun _ _ => (mul_add _ _ _).trans (add_comm _ _)).w803705 s]
  refine w896316 hM (w295162 hM B γ) (B.v086543 fun _ => γ.v539194)
    (le fun _ => γ.v227764) (le fun _ => γ.w087624) (le fun μ _ => γ.w822731 μ)
    (B.v670676 _ _) ?_ (w059087 (B.add _ _ _ fun _ => rfl) (B.smul _ γ _ fun _ => rfl)
      (w759140 _) (w759140 _))
    (w059087 (B.w107974 (γ := γ.v365686.smul 2) (γ' := γ.w359030.smul 2)
      (w570956 := (γ.smul ((p : ℝ≥0) + 1)).add (γ.w929785.smul 2)) fun _ => γ.v975481)
      (B.smul _ _ _ fun _ => rfl) (w759140 _) (w759140 _)) s
  rw [B.w360990, ← integral_zero ℝ ℝ]
  refine integral_congr_ae (.of_forall fun μ => ?_)
  change ((2 * γ.w359030.1 μ : ℝ≥0) : ℝ) * ((2 * γ.w929785.1 μ : ℝ≥0) : ℝ) = 0
  rw [← NNReal.coe_mul, mul_mul_mul_comm, γ.w177118, mul_zero, NNReal.coe_zero]
theorem w027139 (γ : w354910) : (B.w740982 γ).S ^ 2 = γ.w617790 B.m := by
  rw [v287062.S, show (OnePoint.infty : OnePoint K) = v343061 p OnePoint.infty by simp [v343061],
    w107455 hM B, w220196, ← w946482, B.w360990, w354910.w617790, ← integral_div]
  refine B.w835305 fun μ hμ => ?_
  dsimp only [w354910.smul, w354910.add]
  push_cast
  linear_combination 2 * γ.w241825 hμ
private theorem w594026 {γ δ : w354910} (hδ : (B.w740982 δ).w775541) (h : ∀ μ ∈ Set.Ico (1 : ℝ) p,
    ((p + 1) * γ.1 μ / 2 - δ.1 μ : ℝ) ^ 2 = ((p + 1) * γ.1 μ / 2 - w354910.w747087 p (γ.1 μ) μ) ^ 2) :
    w970258 (B.w740982 γ) (B.w740982 δ) := by
  refine ⟨B.v670676 γ δ, hδ, (sq_eq_sq₀ (w603083 _) dist_nonneg).1 ?_⟩
  have hx : γ.w617790 B.m = (∫ μ, ((p + 1) * γ.1 μ - 2 * δ.1 μ : ℝ) ^ 2 ∂B.m) / 2 := by
    rw [w354910.w617790, ← integral_div]
    exact B.w835305 fun μ hμ => by rw [← h μ hμ]; ring
  change (B.w740982 γ).S ^ 2 = w938749 (B.w740982 γ) (B.w740982 δ) ^ 2
  rw [w027139 hM B, hx, B.w098403, w621962 (B.v670676 γ δ), ← w946482, ← w946482]
  ring
theorem w645476 (γ : w354910) : w970258 (B.w740982 γ) (B.w740982 γ.v365686) :=
  w594026 hM B (w295162 hM B γ) fun μ hμ => by rw [γ.v515482 hμ]
set_option linter.unusedSectionVars false in
theorem w196971 (γ : w354910) (i) : w225675 (B.w499190 γ.w929785 γ.w359030 i) ^ 2 = γ.w617790 B.m / 2 := by
  rw [B.w302125, w354910.w617790, ← integral_div]
  exact B.w835305 fun μ hμ => by rw [← γ.w977352 hμ]; ring
theorem w349148 {l l' : ℝ≥0} (h0 : 0 < l) (h : l < l') (h' : l' < p * l) :
    w970258 (B.w740982 (w354910.const l).v365686) (B.w740982 (w354910.const l').v365686) := by
  refine w594026 hM B (w295162 hM B _) fun μ hμ => ?_
  have hμ0 : (0 : ℝ) < μ := one_pos.trans_le hμ.1
  have hl : (0 : ℝ) < l := h0
  rw [w354910.v515482 _ hμ, w354910.v515482 _ hμ]
  dsimp only [w354910.const]
  rw [w354910.w059247 hl hμ0]
  rcases w354910.w204684 (t' := l') hl hμ0 (by exact_mod_cast h) (by exact_mod_cast h') with e | e
    <;> rw [e]; ring
theorem w757756 (l : ℝ≥0) (hl : 0 < l) : w225675 (X.star l OnePoint.infty) ^ 2 =
    ∫ μ, 2 * ((p + 1) * l / 2 - μ * (p : ℝ) ^ ⌈Real.logb p (l / μ)⌉) ^ 2 ∂B.m := by
  rw [v816117 hM X l, ← (B.w721083 l).star hM]
  change (B.w740982 (w354910.const l)).S ^ 2 = _
  rw [w027139 hM B, w354910.w617790]
  exact integral_congr_ae (.of_forall fun μ => by
    dsimp only [w354910.const]; rw [w354910.w747087, ite_eq_right (by exact_mod_cast hl.ne')])
end w882689
end w357961.w080701
