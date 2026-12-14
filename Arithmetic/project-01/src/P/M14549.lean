import Mathlib
import P.M13195
import P.M25148

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace w211692.B.w798878

open scoped NNReal ENNReal Topology
open Filter w211692.B

noncomputable section

section Basic

variable {σ : Type} [Fintype σ]

theorem w406458 (ρ : σ → ℝ≥0) (a b : σ →₀ ℕ) : wt ρ (a + b) = wt ρ a * wt ρ b := by
  simp only [wt, Finsupp.add_apply, pow_add, Finset.prod_mul_distrib]

theorem w961188 (ρ : σ → ℝ≥0) (hρ : w045484 ρ) (a : σ →₀ ℕ) : wt ρ a ≠ 0 := by
  unfold wt
  rw [Finset.prod_ne_zero_iff]
  intro i _
  exact pow_ne_zero _ (ENNReal.coe_ne_zero.mpr (hρ i).ne')

theorem w827479 (ρ : σ → ℝ≥0) (a : σ →₀ ℕ) : wt ρ a ≠ ⊤ := by
  unfold wt
  exact ENNReal.prod_ne_top (fun i _ => ENNReal.pow_ne_top ENNReal.coe_ne_top)

theorem w212930 (ρ : σ → ℝ≥0) (f : MvPowerSeries σ ℂ) (β : σ →₀ ℕ) :
    (‖MvPowerSeries.coeff β f‖₊ : ℝ≥0∞) * wt ρ β ≤ w982518 ρ f :=
  ENNReal.le_tsum (f := fun α => (‖MvPowerSeries.coeff α f‖₊ : ℝ≥0∞) * wt ρ α) β

theorem w414450 (ρ : σ → ℝ≥0) (f : MvPowerSeries σ ℂ) : w982518 ρ (-f) = w982518 ρ f := by
  simp only [w982518, map_neg, nnnorm_neg]

theorem w401256 (w984677 : w494149) {ι : Type} (s : Finset ι) (ρ : σ → ℝ≥0)
    (F : ι → MvPowerSeries σ ℂ) : w982518 ρ (∑ i ∈ s, F i) ≤ ∑ i ∈ s, w982518 ρ (F i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [w113202]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact ((w984677 σ ρ _ _ 0).1).trans (add_le_add le_rfl ih)

end Basic

section Div

variable {σ J : Type} [Fintype σ] [Fintype J]

open Classical in
def w996693 (α : J → σ →₀ ℕ) (β : σ →₀ ℕ) : Option J :=
  if h : ∃ j, α j ≤ β then some (Classical.choose h) else none

theorem w093392 (α : J → σ →₀ ℕ) {β : σ →₀ ℕ} {j : J} (h : w996693 α β = some j) : α j ≤ β := by
  unfold w996693 at h
  split_ifs at h with hh
  · rw [← Option.some.inj h]
    exact Classical.choose_spec hh

theorem w658630 (α : J → σ →₀ ℕ) {β : σ →₀ ℕ} (h : w996693 α β = none) (j : J) : ¬ α j ≤ β := by
  intro hj
  unfold w996693 at h
  rw [dif_pos ⟨j, hj⟩] at h
  exact Option.some_ne_none _ h

open Classical in
def w333723 (α : J → σ →₀ ℕ) (j : J) (f : MvPowerSeries σ ℂ) : MvPowerSeries σ ℂ :=
  fun γ => if w996693 α (γ + α j) = some j then MvPowerSeries.coeff (γ + α j) f else 0

open Classical in
def w583508 (α : J → σ →₀ ℕ) (f : MvPowerSeries σ ℂ) : MvPowerSeries σ ℂ :=
  fun β => if w996693 α β = none then MvPowerSeries.coeff β f else 0

open Classical in
theorem w031950 (α : J → σ →₀ ℕ) (j : J) (f : MvPowerSeries σ ℂ) (γ : σ →₀ ℕ) :
    MvPowerSeries.coeff γ (w333723 α j f) =
      if w996693 α (γ + α j) = some j then MvPowerSeries.coeff (γ + α j) f else 0 := rfl

open Classical in
theorem w509943 (α : J → σ →₀ ℕ) (f : MvPowerSeries σ ℂ) (β : σ →₀ ℕ) :
    MvPowerSeries.coeff β (w583508 α f) = if w996693 α β = none then MvPowerSeries.coeff β f else 0 := rfl

open Classical in
theorem w609109 (α : J → σ →₀ ℕ) (j : J) (f : MvPowerSeries σ ℂ) (β : σ →₀ ℕ) :
    MvPowerSeries.coeff β (w333723 α j f * MvPowerSeries.monomial (α j) 1) =
      if w996693 α β = some j then MvPowerSeries.coeff β f else 0 := by
  rw [MvPowerSeries.coeff_mul_monomial, mul_one]
  by_cases hle : α j ≤ β
  · rw [if_pos hle, w031950, tsub_add_cancel_of_le hle]
  · rw [if_neg hle]
    by_cases hs : w996693 α β = some j
    · exact absurd (w093392 α hs) hle
    · rw [if_neg hs]

theorem w546601 (α : J → σ →₀ ℕ) (f : MvPowerSeries σ ℂ) :
    f = ∑ j, w333723 α j f * MvPowerSeries.monomial (α j) 1 + w583508 α f := by
  ext β
  rw [map_add, map_sum]
  simp only [w609109, w509943]
  cases h : w996693 α β with
  | none => simp
  | some w271445 =>
    rw [Finset.sum_eq_single w271445 (fun j _ hj => if_neg (fun e => hj (Option.some.inj e).symm))
      (fun h => absurd (Finset.mem_univ w271445) h), if_pos rfl, if_neg (Option.some_ne_none w271445),
      add_zero]

open Classical in
theorem w084568 (ρ : σ → ℝ≥0) (α : J → σ →₀ ℕ) (j : J) (f : MvPowerSeries σ ℂ) :
    w982518 ρ (w333723 α j f) * wt ρ (α j) =
      ∑' β, if w996693 α β = some j then (‖MvPowerSeries.coeff β f‖₊ : ℝ≥0∞) * wt ρ β else 0 := by
  have hinj : Function.Injective (fun γ : σ →₀ ℕ => γ + α j) := add_left_injective (α j)
  have hsupp : Function.support (fun β => if w996693 α β = some j then
      (‖MvPowerSeries.coeff β f‖₊ : ℝ≥0∞) * wt ρ β else 0) ⊆
      Set.range (fun γ : σ →₀ ℕ => γ + α j) := by
    intro β hβ
    rw [Function.mem_support] at hβ
    by_cases hs : w996693 α β = some j
    · exact ⟨β - α j, tsub_add_cancel_of_le (w093392 α hs)⟩
    · exact absurd (if_neg hs) hβ
  unfold w982518
  rw [← ENNReal.tsum_mul_right, ← hinj.tsum_eq hsupp]
  congr 1
  funext γ
  rw [w031950]
  by_cases hs : w996693 α (γ + α j) = some j
  · rw [if_pos hs, if_pos hs, w406458, mul_assoc]
  · rw [if_neg hs, if_neg hs]
    simp

theorem w180006 (ρ : σ → ℝ≥0) (α : J → σ →₀ ℕ) (f : MvPowerSeries σ ℂ) :
    ∑ j, w982518 ρ (w333723 α j f) * wt ρ (α j) ≤ w982518 ρ f := by
  simp only [w084568]
  rw [← Summable.tsum_finsetSum (fun _ _ => ENNReal.summable)]
  unfold w982518
  refine ENNReal.tsum_le_tsum fun β => ?_
  cases h : w996693 α β with
  | none => simp
  | some w271445 =>
    rw [Finset.sum_eq_single w271445 (fun j _ hj => if_neg (fun e => hj (Option.some.inj e).symm))
      (fun h => absurd (Finset.mem_univ w271445) h), if_pos rfl]

def w224615 (α : J → σ →₀ ℕ) (u : J → MvPowerSeries σ ℂ) (f : MvPowerSeries σ ℂ) :
    MvPowerSeries σ ℂ :=
  ∑ j, w333723 α j f * u j

theorem w419468 (w984677 : w494149) (h1b : w371885) (ρ : σ → ℝ≥0) (α : J → σ →₀ ℕ)
    (u : J → MvPowerSeries σ ℂ) (hu : ∀ j, w982518 ρ (u j) ≤ wt ρ (α j) / 2)
    (f : MvPowerSeries σ ℂ) : w982518 ρ (w224615 α u f) ≤ w982518 ρ f / 2 := by
  unfold w224615
  calc w982518 ρ (∑ j, w333723 α j f * u j) ≤ ∑ j, w982518 ρ (w333723 α j f * u j) := w401256 w984677 _ _ _
    _ ≤ ∑ j, w982518 ρ (w333723 α j f) * (wt ρ (α j) / 2) := by
        refine Finset.sum_le_sum fun j _ => ?_
        exact (h1b σ ρ _ _).trans (by gcongr; exact hu j)
    _ = (∑ j, w982518 ρ (w333723 α j f) * wt ρ (α j)) / 2 := by
        simp only [div_eq_mul_inv, Finset.sum_mul, mul_assoc]
    _ ≤ w982518 ρ f / 2 := ENNReal.div_le_div_right (w180006 ρ α f) 2

noncomputable def v858917 (α : J → σ →₀ ℕ) (u : J → MvPowerSeries σ ℂ) (f : MvPowerSeries σ ℂ) :
    ℕ → MvPowerSeries σ ℂ
  | 0 => f
  | n + 1 => -w224615 α u (v858917 α u f n)

theorem w272589 (α : J → σ →₀ ℕ) (u : J → MvPowerSeries σ ℂ) (f : MvPowerSeries σ ℂ) :
    v858917 α u f 0 = f := rfl

theorem w427683 (α : J → σ →₀ ℕ) (u : J → MvPowerSeries σ ℂ) (f : MvPowerSeries σ ℂ) (n : ℕ) :
    v858917 α u f (n + 1) = -w224615 α u (v858917 α u f n) := rfl

theorem w225186 (w984677 : w494149) (h1b : w371885) (ρ : σ → ℝ≥0) (α : J → σ →₀ ℕ)
    (u : J → MvPowerSeries σ ℂ) (hu : ∀ j, w982518 ρ (u j) ≤ wt ρ (α j) / 2)
    (f : MvPowerSeries σ ℂ) (n : ℕ) : w982518 ρ (v858917 α u f n) ≤ 2⁻¹ ^ n * w982518 ρ f := by
  induction n with
  | zero => rw [w272589, pow_zero, one_mul]
  | succ n ih =>
    rw [w427683, w414450]
    calc w982518 ρ (w224615 α u (v858917 α u f n)) ≤ w982518 ρ (v858917 α u f n) / 2 :=
          w419468 w984677 h1b ρ α u hu _
      _ ≤ (2⁻¹ ^ n * w982518 ρ f) / 2 := ENNReal.div_le_div_right ih 2
      _ = 2⁻¹ ^ (n + 1) * w982518 ρ f := by rw [pow_succ, div_eq_mul_inv]; ring

theorem w102907 (w984677 : w494149) (h1b : w371885) (ρ : σ → ℝ≥0) (hρ : w045484 ρ)
    (α : J → σ →₀ ℕ) (u : J → MvPowerSeries σ ℂ) (hu : ∀ j, w982518 ρ (u j) ≤ wt ρ (α j) / 2)
    (f : MvPowerSeries σ ℂ) (hf : w982518 ρ f < ⊤) (β : σ →₀ ℕ) :
    Summable (fun i => MvPowerSeries.coeff β (v858917 α u f i)) := by
  have hb : ∀ i, (‖MvPowerSeries.coeff β (v858917 α u f i)‖₊ : ℝ≥0∞) ≤
      2⁻¹ ^ i * (w982518 ρ f * (wt ρ β)⁻¹) := by
    intro i
    rw [← mul_assoc, ← div_eq_mul_inv,
      ENNReal.le_div_iff_mul_le (Or.inl (w961188 ρ hρ β)) (Or.inl (w827479 ρ β))]
    exact (w212930 ρ _ β).trans (w225186 w984677 h1b ρ α u hu f i)
  have hs : ∑' i, (‖MvPowerSeries.coeff β (v858917 α u f i)‖₊ : ℝ≥0∞) ≠ ⊤ := by
    refine ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum hb)
    rw [ENNReal.tsum_mul_right, ENNReal.tsum_geometric_two]
    exact ENNReal.mul_ne_top (by norm_num)
      (ENNReal.mul_ne_top hf.ne (ENNReal.inv_ne_top.mpr (w961188 ρ hρ β)))
  exact Summable.of_nnnorm (ENNReal.tsum_coe_ne_top_iff_summable.mp hs)

theorem w562885 {ι : Type} (p : Prop) [Decidable p] (c : ι → ℂ) (hc : Summable c) :
    Summable (fun i => if p then c i else 0) := by
  by_cases hp : p
  · simpa [hp] using hc
  · simp [hp]

def w014643 (G : ℕ → MvPowerSeries σ ℂ) : MvPowerSeries σ ℂ :=
  fun β => ∑' i, MvPowerSeries.coeff β (G i)

theorem w427860 (G : ℕ → MvPowerSeries σ ℂ) (β : σ →₀ ℕ) :
    MvPowerSeries.coeff β (w014643 G) = ∑' i, MvPowerSeries.coeff β (G i) := rfl

theorem w104370 (ρ : σ → ℝ≥0) (G : ℕ → MvPowerSeries σ ℂ) :
    w982518 ρ (w014643 G) ≤ ∑' i, w982518 ρ (G i) := by
  unfold w982518
  calc ∑' β, (‖MvPowerSeries.coeff β (w014643 G)‖₊ : ℝ≥0∞) * wt ρ β
      ≤ ∑' β, ∑' i, (‖MvPowerSeries.coeff β (G i)‖₊ : ℝ≥0∞) * wt ρ β := by
        refine ENNReal.tsum_le_tsum fun β => ?_
        rw [ENNReal.tsum_mul_right, w427860]
        gcongr
        exact enorm_tsum_le_tsum_enorm (f := fun i => MvPowerSeries.coeff β (G i))
    _ = _ := ENNReal.tsum_comm

theorem w294200 (G : ℕ → MvPowerSeries σ ℂ) (v : MvPowerSeries σ ℂ)
    (hG : ∀ γ, Summable (fun i => MvPowerSeries.coeff γ (G i))) (β : σ →₀ ℕ) :
    MvPowerSeries.coeff β (w014643 G * v) = ∑' i, MvPowerSeries.coeff β (G i * v) := by
  classical
  simp only [MvPowerSeries.coeff_mul, w427860]
  have hs : ∀ p ∈ Finset.HasAntidiagonal.antidiagonal β, Summable (fun i =>
      MvPowerSeries.coeff p.1 (G i) * MvPowerSeries.coeff p.2 v) :=
    fun p _ => Summable.mul_right _ (hG p.1)
  rw [Summable.tsum_finsetSum hs]
  exact Finset.sum_congr rfl fun p _ => tsum_mul_right.symm

theorem w828166 (G : ℕ → MvPowerSeries σ ℂ) (a : σ →₀ ℕ) (β : σ →₀ ℕ) :
    MvPowerSeries.coeff β (w014643 G * MvPowerSeries.monomial a 1) =
      ∑' i, MvPowerSeries.coeff β (G i * MvPowerSeries.monomial a 1) := by
  by_cases h : a ≤ β
  · simp only [MvPowerSeries.coeff_mul_monomial, h, if_true, mul_one, w427860]
  · simp only [MvPowerSeries.coeff_mul_monomial, h, if_false, tsum_zero]

end Div

theorem w245708 (w984677 : w494149) (h1b : w371885) : w529457 := by
  intro σ J _ _ ρ hρ α u hu f hf
  classical
  have sc : ∀ γ, Summable (fun i => MvPowerSeries.coeff γ (v858917 α u f i)) :=
    fun γ => w102907 w984677 h1b ρ hρ α u hu f hf γ
  have sQ : ∀ j γ, Summable (fun i => MvPowerSeries.coeff γ (w333723 α j (v858917 α u f i))) := by
    intro j γ
    simp only [w031950]
    exact w562885 _ _ (sc _)
  refine ⟨fun j => w014643 (fun i => w333723 α j (v858917 α u f i)), w014643 (fun i => w583508 α (v858917 α u f i)), ?_, ?_, ?_⟩
  · ext β
    obtain ⟨A, hA⟩ : ∃ A : ℕ → J → ℂ, A = fun i j =>
        MvPowerSeries.coeff β (w333723 α j (v858917 α u f i) * MvPowerSeries.monomial (α j) 1) := ⟨_, rfl⟩
    obtain ⟨B, hB⟩ : ∃ B : ℕ → J → ℂ, B = fun i j =>
        MvPowerSeries.coeff β (w333723 α j (v858917 α u f i) * u j) := ⟨_, rfl⟩
    obtain ⟨R, hR⟩ : ∃ R : ℕ → ℂ, R = fun i => MvPowerSeries.coeff β (w583508 α (v858917 α u f i)) :=
      ⟨_, rfl⟩
    obtain ⟨c, hc⟩ : ∃ c : ℕ → ℂ, c = fun i => MvPowerSeries.coeff β (v858917 α u f i) := ⟨_, rfl⟩
    have e1 : ∀ i, c i = ∑ j, A i j + R i := by
      intro i
      have := congrArg (MvPowerSeries.coeff β) (w546601 α (v858917 α u f i))
      rw [map_add, map_sum] at this
      simpa only [hA, hR, hc] using this
    have e2 : ∀ i, c (i + 1) = - ∑ j, B i j := by
      intro i
      rw [hc, hB]
      show MvPowerSeries.coeff β (v858917 α u f (i + 1)) = _
      rw [w427683, w224615, map_neg, map_sum]
    have w975141 : ∀ j, Summable (fun i => A i j) := by
      intro j
      simp only [hA, w609109]
      exact w562885 _ _ (sc β)
    have w131807 : ∀ j, Summable (fun i => B i j) := by
      intro j
      simp only [hB, MvPowerSeries.coeff_mul]
      exact summable_sum fun p _ => Summable.mul_right _ (sQ j p.1)
    have w980156 : Summable R := by
      simp only [hR, w509943]
      exact w562885 _ _ (sc β)
    have w782478 : Summable c := by rw [hc]; exact sc β
    have w128235 : ∀ j, MvPowerSeries.coeff β (w014643 (fun i => w333723 α j (v858917 α u f i)) *
        MvPowerSeries.monomial (α j) 1) = ∑' i, A i j := by
      intro j
      rw [hA]
      exact w828166 _ _ β
    have w913280 : ∀ j, MvPowerSeries.coeff β (w014643 (fun i => w333723 α j (v858917 α u f i)) * u j) =
        ∑' i, B i j := by
      intro j
      rw [hB]
      exact w294200 _ (u j) (sQ j) β
    have w599816 : MvPowerSeries.coeff β (w014643 (fun i => w583508 α (v858917 α u f i))) = ∑' i, R i := by
      rw [hR, w427860]
    have w029106 : MvPowerSeries.coeff β f = c 0 := by simp only [hc, w272589]
    rw [map_add, map_sum, w029106, w599816]
    simp only [mul_add, map_add, w128235, w913280]
    have w959942 : ∑ j, ∑' i, A i j = ∑' i, ∑ j, A i j :=
      (Summable.tsum_finsetSum fun j _ => w975141 j).symm
    have w662413 : ∑ j, ∑' i, B i j = ∑' i, ∑ j, B i j :=
      (Summable.tsum_finsetSum fun j _ => w131807 j).symm
    have hBc : ∑' i, ∑ j, B i j = - ∑' i, c (i + 1) := by
      rw [← tsum_neg]
      congr 1
      funext i
      rw [e2 i, neg_neg]
    have w180920 : ∑' i, ∑ j, A i j + ∑' i, R i = ∑' i, c i := by
      rw [← Summable.tsum_add (summable_sum fun j _ => w975141 j) w980156]
      congr 1
      funext i
      rw [e1 i]
    rw [Finset.sum_add_distrib, w959942, w662413, hBc, add_right_comm, w180920, w782478.tsum_eq_zero_add]
    ring
  · calc ∑ j, w982518 ρ (w014643 (fun i => w333723 α j (v858917 α u f i))) * wt ρ (α j)
        ≤ ∑ j, (∑' i, w982518 ρ (w333723 α j (v858917 α u f i))) * wt ρ (α j) :=
          Finset.sum_le_sum fun j _ => by gcongr; exact w104370 ρ _
      _ = ∑' i, ∑ j, w982518 ρ (w333723 α j (v858917 α u f i)) * wt ρ (α j) := by
          rw [Summable.tsum_finsetSum (fun _ _ => ENNReal.summable)]
          exact Finset.sum_congr rfl fun j _ => ENNReal.tsum_mul_right.symm
      _ ≤ ∑' i, w982518 ρ (v858917 α u f i) :=
          ENNReal.tsum_le_tsum fun i => w180006 ρ α (v858917 α u f i)
      _ ≤ ∑' i, 2⁻¹ ^ i * w982518 ρ f :=
          ENNReal.tsum_le_tsum fun i => w225186 w984677 h1b ρ α u hu f i
      _ = 2 * w982518 ρ f := by rw [ENNReal.tsum_mul_right, ENNReal.tsum_geometric_two]
  · intro β hβ j hj
    apply hβ
    have hs : w996693 α β ≠ none := fun h => w658630 α h j hj
    rw [w427860]
    simp only [w509943, hs, if_false, tsum_zero]

section Weights

variable {σ : Type} [Fintype σ]

theorem w930764 (ρ : σ → ℝ≥0) (i : σ) : ∏ k, min 1 (ρ k) ≤ ρ i := by
  classical
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
  calc min 1 (ρ i) * ∏ k ∈ Finset.univ.erase i, min 1 (ρ k) ≤ min 1 (ρ i) * 1 := by
        gcongr
        exact Finset.prod_le_one₀ (fun _ _ => zero_le) fun _ _ => min_le_left _ _
    _ ≤ ρ i := by rw [mul_one]; exact min_le_right _ _

theorem w377792 (ρ : σ → ℝ≥0) (hρ : w045484 ρ) : 0 < ∏ k, min 1 (ρ k) :=
  Finset.prod_pos fun k _ => lt_min one_pos (hρ k)

theorem w202265 (ρ : σ → ℝ≥0) : ∏ k, min 1 (ρ k) ≤ 1 :=
  Finset.prod_le_one₀ (fun _ _ => zero_le) fun k _ => min_le_left _ _

theorem w771667 (ω : σ → ℕ) (hω : ∀ i, 0 < ω i) (c t : ℝ≥0) (hc : c ≤ 1) (ht : t ≤ 1)
    (ρ : σ → ℝ≥0) (w549761 : ∀ i, c ≤ ρ i) (α : σ →₀ ℕ) (n : ℕ) (hn : n ≤ ∑ i, ω i * α i) :
    ∏ i, ((c * t) ^ ω i) ^ α i ≤ t ^ n * ∏ i, ρ i ^ α i := by
  have h1 : ∏ i, ((c * t) ^ ω i) ^ α i = (∏ i, c ^ (ω i * α i)) * t ^ (∑ i, ω i * α i) := by
    rw [← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [← pow_mul, mul_pow]
  rw [h1, mul_comm (t ^ n)]
  refine mul_le_mul' (Finset.prod_le_prod₀ (fun i _ => zero_le) fun i _ => ?_)
    (pow_le_pow_of_le_one (zero_le) ht hn)
  calc c ^ (ω i * α i) ≤ c ^ α i :=
        pow_le_pow_of_le_one (zero_le) hc (Nat.le_mul_of_pos_left _ (hω i))
    _ ≤ ρ i ^ α i := pow_le_pow_left₀ (zero_le) (w549761 i) _

end Weights

theorem w601204 : w324007 := by
  intro σ _ ω hω g α₀ hg h1 w472461
  obtain ⟨ρ, hρ, hM⟩ := hg
  obtain ⟨c, w215133⟩ : ∃ c : ℝ≥0, c = ∏ k, min 1 (ρ k) := ⟨_, rfl⟩
  have hc0 : 0 < c := w215133 ▸ w377792 ρ hρ
  have hc1 : c ≤ 1 := w215133 ▸ w202265 ρ
  have w549761 : ∀ i, c ≤ ρ i := fun i => w215133 ▸ w930764 ρ i
  obtain ⟨d, hd⟩ : ∃ d : ℕ, d = ∑ i, ω i * α₀ i := ⟨_, rfl⟩
  obtain ⟨M, w262441⟩ : ∃ M : ℝ≥0, w982518 ρ g = M := ⟨_, (ENNReal.coe_toNNReal hM.ne).symm⟩
  obtain ⟨m, hm⟩ : ∃ m : ℝ≥0, m = min 1 (c ^ d / (2 * (M + 1))) := ⟨_, rfl⟩
  have hm0 : 0 < m := by
    rw [hm]
    exact lt_min one_pos (div_pos (pow_pos hc0 d) (by positivity))
  filter_upwards [Ioo_mem_nhdsGT (mul_pos hc0 hm0)] with θ hθ
  obtain ⟨_, w663229⟩ := hθ
  obtain ⟨t, w467053⟩ : ∃ t : ℝ≥0, t = θ / c := ⟨_, rfl⟩
  have w833662 : θ = c * t := by rw [w467053]; field_simp
  have w038255 : t < m := by
    rw [w467053, div_lt_iff₀ hc0, mul_comm]
    exact w663229
  have w187989 : t ≤ 1 := w038255.le.trans (hm ▸ min_le_left _ _)
  have htm : t ≤ c ^ d / (2 * (M + 1)) := w038255.le.trans (hm ▸ min_le_right _ _)
  have w266924 : t * M ≤ c ^ d / 2 := by
    calc t * M ≤ t * (M + 1) := by gcongr; exact le_self_add
      _ ≤ (c ^ d / (2 * (M + 1))) * (M + 1) := by gcongr
      _ = c ^ d / 2 := by field_simp
  have hN : t ^ (d + 1) * M ≤ (c * t) ^ d / 2 := by
    calc t ^ (d + 1) * M = t ^ d * (t * M) := by ring
      _ ≤ t ^ d * (c ^ d / 2) := by gcongr
      _ = (c * t) ^ d / 2 := by rw [mul_pow]; ring
  have w162378 : ∀ α : σ →₀ ℕ, wt (fun i => θ ^ ω i) α = ((∏ i, ((c * t) ^ ω i) ^ α i : ℝ≥0) : ℝ≥0∞) := by
    intro α
    unfold wt
    rw [w833662]
    push_cast
    rfl
  have w220495 : ∀ α, (‖MvPowerSeries.coeff α (g - MvPowerSeries.monomial α₀ 1)‖₊ : ℝ≥0∞) *
      wt (fun i => θ ^ ω i) α ≤
      ((t ^ (d + 1) : ℝ≥0) : ℝ≥0∞) * ((‖MvPowerSeries.coeff α g‖₊ : ℝ≥0∞) * wt ρ α) := by
    intro α
    classical
    by_cases hα : α = α₀
    · subst hα
      simp [h1]
    · rw [map_sub, MvPowerSeries.coeff_monomial_ne hα, sub_zero]
      by_cases hg0 : MvPowerSeries.coeff α g = 0
      · simp [hg0]
      · have hn : d + 1 ≤ ∑ i, ω i * α i := hd ▸ w472461 α hα hg0
        have hk := w771667 ω hω c t hc1 w187989 ρ w549761 α (d + 1) hn
        rw [mul_left_comm]
        gcongr
        rw [w162378]
        unfold wt
        exact_mod_cast hk
  have hw0 : wt (fun i => θ ^ ω i) α₀ = (((c * t) ^ d : ℝ≥0) : ℝ≥0∞) := by
    rw [w162378, hd, ← Finset.prod_pow_eq_pow_sum]
    congr 1
    exact Finset.prod_congr rfl fun i _ => (pow_mul _ _ _).symm
  calc w982518 (fun i => θ ^ ω i) (g - MvPowerSeries.monomial α₀ 1)
      ≤ ∑' α, ((t ^ (d + 1) : ℝ≥0) : ℝ≥0∞) * ((‖MvPowerSeries.coeff α g‖₊ : ℝ≥0∞) * wt ρ α) :=
        ENNReal.tsum_le_tsum w220495
    _ = ((t ^ (d + 1) * M : ℝ≥0) : ℝ≥0∞) := by
        rw [ENNReal.tsum_mul_left]
        change _ * w982518 ρ g = _
        rw [w262441]
        push_cast
        rfl
    _ ≤ (((c * t) ^ d / 2 : ℝ≥0) : ℝ≥0∞) := ENNReal.coe_le_coe.mpr hN
    _ = wt (fun i => θ ^ ω i) α₀ / 2 := by
        rw [hw0, ENNReal.coe_div two_ne_zero]
        rfl

theorem w057406 (w984677 : w494149) (w932243 : w888116) (h4 : w529457) (w041676 : w324007) : w073053 := by
  intro Y _ P μ hP w800715 hμ f hf
  classical
  obtain ⟨p, hp⟩ : ∃ p : ℂ, p = MvPowerSeries.coeff (Finsupp.single none μ) P := ⟨_, rfl⟩
  obtain ⟨α₀, hα₀⟩ : ∃ α₀ : Option Y →₀ ℕ, α₀ = Finsupp.single none μ := ⟨_, rfl⟩
  obtain ⟨g, hg⟩ : ∃ g : MvPowerSeries (Option Y) ℂ, g = p⁻¹ • P := ⟨_, rfl⟩
  obtain ⟨ω, w931269⟩ : ∃ ω : Option Y → ℕ, ω = fun o => Option.elim o 1 (fun _ => μ + 1) :=
    ⟨_, rfl⟩
  have hp0 : p ≠ 0 := hp ▸ hμ
  have hω : ∀ i, 0 < ω i := by
    intro i
    cases i <;> simp [w931269]
  have w964395 : g ∈ w636764 (Option Y) := by
    obtain ⟨ρ, hρ, h⟩ := hP
    refine ⟨ρ, hρ, ?_⟩
    rw [hg, ((w984677 (Option Y) ρ P P p⁻¹).2.1)]
    exact ENNReal.mul_lt_top ENNReal.coe_lt_top h
  have hg1 : MvPowerSeries.coeff α₀ g = 1 := by
    rw [hg, map_smul, smul_eq_mul, hα₀, ← hp]
    exact inv_mul_cancel₀ hp0
  have w038838 : ω none = 1 := by rw [w931269]; rfl
  have w700684 : ∀ y, ω (some y) = μ + 1 := by intro y; rw [w931269]; rfl
  have w472461 : ∀ α, α ≠ α₀ → MvPowerSeries.coeff α g ≠ 0 →
      ∑ i, ω i * α₀ i < ∑ i, ω i * α i := by
    intro α w713276 hα
    have hPα : MvPowerSeries.coeff α P ≠ 0 := by
      intro h
      apply hα
      rw [hg, map_smul, h, smul_zero]
    rw [Fintype.sum_option, Fintype.sum_option, w038838]
    simp only [w700684, hα₀, Finsupp.single_eq_same, Finsupp.single_apply, reduceCtorEq, if_false,
      mul_zero, Finset.sum_const_zero, add_zero, one_mul]
    by_contra hle
    rw [not_lt] at hle
    have hy : ∀ y, α (some y) = 0 := by
      intro y
      by_contra hy0
      have : μ + 1 ≤ ∑ y, (μ + 1) * α (some y) :=
        le_trans (Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero hy0))
          (Finset.single_le_sum (f := fun y => (μ + 1) * α (some y))
            (fun _ _ => Nat.zero_le _) (Finset.mem_univ y))
      omega
    have w267108 : α = Finsupp.single none (α none) := by
      ext o
      cases o with
      | none => simp
      | some y => simp [hy y]
    have hne' : α none ≠ μ := by
      intro h
      apply w713276
      rw [w267108, h, hα₀]
    have hlt : α none < μ := by omega
    exact hPα (by rw [w267108]; exact w800715 _ hlt)
  obtain ⟨w992903, w127671, w475551⟩ := hf
  have w251887 := w377792 w992903 w127671
  have w000881 := w041676 (Option Y) ω hω g α₀ w964395 hg1 w472461
  have w699822 : ∀ᶠ θ in 𝓝[>] (0 : ℝ≥0), θ ∈ Set.Ioo 0 (min 1 (∏ k, min 1 (w992903 k))) :=
    Ioo_mem_nhdsGT (lt_min one_pos w251887)
  obtain ⟨θ, w096763, w965683, w103763⟩ := (w000881.and w699822).exists
  have w083854 : w045484 (fun i => θ ^ ω i) := fun i => pow_pos w965683 _
  have w123418 : ∀ i, θ ^ ω i ≤ w992903 i := by
    intro i
    calc θ ^ ω i ≤ θ := pow_le_of_le_one (zero_le) (w103763.le.trans (min_le_left _ _))
          (hω i).ne'
      _ ≤ ∏ k, min 1 (w992903 k) := w103763.le.trans (min_le_right _ _)
      _ ≤ w992903 i := w930764 w992903 i
  have hfB : f ∈ w697864 (fun i => θ ^ ω i) :=
    lt_of_le_of_lt (w932243 (Option Y) _ w992903 w123418 f) w475551
  obtain ⟨h, r, hfe, w700477, hsupp⟩ := h4 (Option Y) Unit (fun i => θ ^ ω i) w083854 (fun _ => α₀)
    (fun _ => g - MvPowerSeries.monomial α₀ 1) (fun _ => w096763) f hfB
  refine ⟨p⁻¹ • h (), ?_, ?_⟩
  · refine ⟨fun i => θ ^ ω i, w083854, ?_⟩
    rw [((w984677 (Option Y) _ (h ()) (h ()) p⁻¹).2.1)]
    refine ENNReal.mul_lt_top ENNReal.coe_lt_top ?_
    have hb1 : w982518 (fun i => θ ^ ω i) (h ()) * wt (fun i => θ ^ ω i) α₀ ≤
        2 * w982518 (fun i => θ ^ ω i) f := by
      simpa using w700477
    have hb2 : w982518 (fun i => θ ^ ω i) (h ()) * wt (fun i => θ ^ ω i) α₀ < ⊤ :=
      lt_of_le_of_lt hb1 (ENNReal.mul_lt_top (by norm_num) hfB)
    exact ENNReal.lt_top_of_mul_ne_top_left hb2.ne (w961188 _ w083854 α₀)
  · intro α hα
    have hr : f - p⁻¹ • h () * P = r := by
      have e : f = h () * g + r := by
        rw [hfe]
        simp
      rw [e, hg, mul_smul_comm, smul_mul_assoc]
      abel
    rw [hr]
    by_contra w713276
    exact hsupp α w713276 () (by rw [hα₀]; exact Finsupp.single_le_iff.mpr hα)

theorem w471897 : w529457 :=
  w245708 w211692.B.w525273.w876270 w211692.B.w525273.w186777

theorem w887240 : w073053 :=
  w057406 w211692.B.w525273.w876270 w211692.B.w525273.w188961 w471897 w601204

end

end w211692.B.w798878
