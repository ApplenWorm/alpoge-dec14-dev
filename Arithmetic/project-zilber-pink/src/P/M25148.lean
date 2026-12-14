import Mathlib
import P.M13195

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace w211692.B.w525273

open scoped NNReal ENNReal Topology
open Filter w211692.B

noncomputable section

theorem w827479 {σ : Type} [Fintype σ] (ρ : σ → ℝ≥0) (α : σ →₀ ℕ) : wt ρ α ≠ ⊤ :=
  ENNReal.prod_ne_top fun _ _ => ENNReal.pow_ne_top ENNReal.coe_ne_top

theorem w961188 {σ : Type} [Fintype σ] (ρ : σ → ℝ≥0) (hρ : w045484 ρ) (α : σ →₀ ℕ) :
    wt ρ α ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun i _ => pow_ne_zero _ (ENNReal.coe_ne_zero.mpr (hρ i).ne')

theorem w502403 {σ : Type} [Fintype σ] (ρ : σ → ℝ≥0) : wt ρ 0 = 1 := by
  simp [wt]

theorem w406458 {σ : Type} [Fintype σ] (ρ : σ → ℝ≥0) (a b : σ →₀ ℕ) :
    wt ρ (a + b) = wt ρ a * wt ρ b := by
  simp [wt, pow_add, Finset.prod_mul_distrib]

theorem w322135 {σ : Type} [Fintype σ] (ρ ρ' : σ → ℝ≥0) (h : ∀ i, ρ i ≤ ρ' i) (α : σ →₀ ℕ) :
    wt ρ α ≤ wt ρ' α :=
  Finset.prod_le_prod' fun i _ => pow_le_pow_left' (ENNReal.coe_le_coe.mpr (h i)) _

theorem w814445 {ι : Type} (g : ι → ℂ) :
    (‖∑' i, g i‖₊ : ℝ≥0∞) ≤ ∑' i, (‖g i‖₊ : ℝ≥0∞) := by
  by_cases h : Summable (fun i => ‖g i‖₊)
  · rw [← ENNReal.coe_tsum h]
    exact ENNReal.coe_le_coe.mpr (nnnorm_tsum_le h)
  · have h2 : ∑' i, (‖g i‖₊ : ℝ≥0∞) = ⊤ := by
      by_contra h'
      exact h (ENNReal.tsum_coe_ne_top_iff_summable.mp h')
    rw [h2]
    exact le_top

theorem w546794 {A : Type} [AddCommMonoid A] [Finset.HasAntidiagonal A] (F G : A → ℝ≥0∞) :
    (∑' a, F a) * (∑' b, G b) = ∑' n, ∑ p ∈ Finset.HasAntidiagonal.antidiagonal n, F p.1 * G p.2 := by
  calc (∑' a, F a) * (∑' b, G b) = ∑' a, ∑' b, F a * G b := by
        rw [← ENNReal.tsum_mul_right]
        exact tsum_congr fun a => ENNReal.tsum_mul_left.symm
    _ = ∑' p : A × A, F p.1 * G p.2 := (ENNReal.tsum_prod (f := fun a b => F a * G b)).symm
    _ = ∑' x : (Σ n : A, Finset.HasAntidiagonal.antidiagonal n), F (x.2 : A × A).1 * G (x.2 : A × A).2 :=
        (Finset.HasAntidiagonal.sigmaAntidiagonalEquivProd.tsum_eq
          (fun p : A × A => F p.1 * G p.2)).symm
    _ = ∑' n, ∑' p : Finset.HasAntidiagonal.antidiagonal n, F (p : A × A).1 * G (p : A × A).2 :=
        ENNReal.tsum_sigma'
          (fun x : (Σ n : A, Finset.HasAntidiagonal.antidiagonal n) => F (x.2 : A × A).1 * G (x.2 : A × A).2)
    _ = _ := tsum_congr fun n =>
        Finset.tsum_subtype (Finset.HasAntidiagonal.antidiagonal n) (fun p : A × A => F p.1 * G p.2)

theorem w876270 : w211692.B.w494149 := by
  intro σ _ ρ f g c
  refine ⟨?_, ?_, ?_⟩
  · unfold w982518
    rw [← ENNReal.tsum_add]
    refine ENNReal.tsum_le_tsum fun α => ?_
    rw [← add_mul, map_add]
    gcongr
    rw [← ENNReal.coe_add]
    exact ENNReal.coe_le_coe.mpr (nnnorm_add_le _ _)
  · unfold w982518
    rw [← ENNReal.tsum_mul_left]
    refine tsum_congr fun α => ?_
    rw [MvPowerSeries.coeff_smul, nnnorm_mul, ENNReal.coe_mul, mul_assoc]
  · classical
    unfold w982518
    rw [tsum_eq_single 0]
    · simp [MvPowerSeries.coeff_one, w502403]
    · intro α hα
      simp [MvPowerSeries.coeff_one, hα]

theorem w186777 : w211692.B.w371885 := by
  intro σ _ ρ f g
  classical
  unfold w982518
  rw [w546794]
  refine ENNReal.tsum_le_tsum fun α => ?_
  rw [MvPowerSeries.coeff_mul]
  calc (‖∑ p ∈ Finset.HasAntidiagonal.antidiagonal α, MvPowerSeries.coeff p.1 f * MvPowerSeries.coeff p.2 g‖₊ :
          ℝ≥0∞) * wt ρ α
      ≤ (∑ p ∈ Finset.HasAntidiagonal.antidiagonal α,
          (‖MvPowerSeries.coeff p.1 f‖₊ : ℝ≥0∞) * ‖MvPowerSeries.coeff p.2 g‖₊) * wt ρ α := by
        gcongr
        refine le_trans (ENNReal.coe_le_coe.mpr (nnnorm_sum_le _ _)) ?_
        rw [ENNReal.ofNNReal_finsetSum]
        refine Finset.sum_le_sum fun p _ => ?_
        rw [nnnorm_mul, ENNReal.coe_mul]
    _ = _ := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun p hp => ?_
        rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
        rw [← hp, w406458]
        ring

theorem w188961 : w211692.B.w888116 := by
  intro σ _ ρ ρ' h f
  refine ENNReal.tsum_le_tsum fun α => ?_
  gcongr
  exact w322135 ρ ρ' h α

theorem w985921 : w211692.B.w608831 := by
  intro σ _ ρ hρ F hF
  have hα : ∀ α, Summable (fun k => ‖MvPowerSeries.coeff α (F k)‖₊) := by
    intro α
    rw [← ENNReal.tsum_coe_ne_top_iff_summable]
    intro htop
    have h1 : ∑' k, (‖MvPowerSeries.coeff α (F k)‖₊ : ℝ≥0∞) * wt ρ α ≤ ∑' k, w982518 ρ (F k) :=
      ENNReal.tsum_le_tsum fun k =>
        ENNReal.le_tsum (f := fun β => (‖MvPowerSeries.coeff β (F k)‖₊ : ℝ≥0∞) * wt ρ β) α
    rw [ENNReal.tsum_mul_right, htop, ENNReal.top_mul (w961188 ρ hρ α)] at h1
    exact absurd (lt_of_le_of_lt h1 hF) (lt_irrefl _)
  refine ⟨fun α => ∑' k, MvPowerSeries.coeff α (F k), fun α => ?_, ?_⟩
  · exact (Summable.of_nnnorm (hα α)).hasSum
  · unfold w982518
    calc _ ≤ ∑' α, ∑' k, (‖MvPowerSeries.coeff α (F k)‖₊ : ℝ≥0∞) * wt ρ α := by
          refine ENNReal.tsum_le_tsum fun α => ?_
          rw [ENNReal.tsum_mul_right]
          gcongr
          exact w814445 (fun k => MvPowerSeries.coeff α (F k))
      _ = _ := ENNReal.tsum_comm

theorem w900377 {A : Type} [NormedRing A] (h1 : ‖(1 : A)‖ ≤ 1) (a : A) (n : ℕ) :
    ‖a ^ n‖ ≤ ‖a‖ ^ n := by
  induction n with
  | zero => simpa using h1
  | succ n ih =>
    rw [pow_succ, pow_succ]
    exact le_trans (norm_mul_le _ _) (mul_le_mul_of_nonneg_right ih (norm_nonneg _))

theorem w820421 {A : Type} [NormedCommRing A] (h1 : ‖(1 : A)‖ ≤ 1) {ι : Type}
    (s : Finset ι) (a : ι → A) : ‖∏ i ∈ s, a i‖ ≤ ∏ i ∈ s, ‖a i‖ := by
  classical
  refine Finset.induction_on s ?_ ?_
  · simpa using h1
  · intro i s hi ih
    rw [Finset.prod_insert hi, Finset.prod_insert hi]
    exact le_trans (norm_mul_le _ _) (mul_le_mul_of_nonneg_left ih (norm_nonneg _))

theorem w135705 {σ : Type} [Fintype σ] {A : Type} [CommMonoid A] (x : σ → A) (a b : σ →₀ ℕ) :
    w595827 x (a + b) = w595827 x a * w595827 x b := by
  simp [w595827, pow_add, Finset.prod_mul_distrib]

theorem w835800 {σ : Type} [Fintype σ] {A : Type} [NormedCommRing A] (h1 : ‖(1 : A)‖ ≤ 1)
    (ρ : σ → ℝ≥0) (y : σ → A) (hy : ∀ i, ‖y i‖ ≤ (ρ i : ℝ)) (α : σ →₀ ℕ) :
    ‖w595827 y α‖ ≤ (wt ρ α).toReal := by
  unfold w595827 wt
  rw [ENNReal.toReal_prod]
  refine le_trans (w820421 h1 _ _)
    (Finset.prod_le_prod₀ (fun i _ => norm_nonneg _) fun i _ => ?_)
  rw [ENNReal.toReal_pow, ENNReal.coe_toReal]
  exact le_trans (w900377 h1 _ _) (pow_le_pow_left₀ (norm_nonneg _) (hy i) _)

theorem w225877 {σ : Type} [Fintype σ] {A : Type} [NormedCommRing A] [NormedAlgebra ℂ A]
    (h1 : ‖(1 : A)‖ ≤ 1) (ρ : σ → ℝ≥0) (y : σ → A) (hy : ∀ i, ‖y i‖ ≤ (ρ i : ℝ))
    (f : MvPowerSeries σ ℂ) (α : σ →₀ ℕ) :
    ‖MvPowerSeries.coeff α f • w595827 y α‖ ≤
      ((‖MvPowerSeries.coeff α f‖₊ : ℝ≥0∞) * wt ρ α).toReal := by
  rw [ENNReal.toReal_mul, ENNReal.coe_toReal, coe_nnnorm]
  exact le_trans (norm_smul_le _ _)
    (mul_le_mul_of_nonneg_left (w835800 h1 ρ y hy α) (norm_nonneg _))

theorem w588986 {σ : Type} [Fintype σ] {A : Type} [NormedCommRing A]
    [NormedAlgebra ℂ A] (h1 : ‖(1 : A)‖ ≤ 1) (ρ : σ → ℝ≥0) (y : σ → A)
    (hy : ∀ i, ‖y i‖ ≤ (ρ i : ℝ)) (f : MvPowerSeries σ ℂ) (hf : f ∈ w697864 ρ) :
    Summable (fun α => ‖MvPowerSeries.coeff α f • w595827 y α‖) := by
  have hf' : w982518 ρ f < ⊤ := hf
  exact Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (w225877 h1 ρ y hy f)
    (ENNReal.summable_toReal (ne_of_lt hf'))

theorem w284913 : w211692.B.w760026 := by
  intro σ _ A _ _ _ h1 ρ y hy f hf g hg
  classical
  have hf' : w982518 ρ f < ⊤ := hf
  have w581550 := w588986 h1 ρ y hy f hf
  have hng := w588986 h1 ρ y hy g hg
  have w827350 := w581550.of_norm
  have hsg := hng.of_norm
  refine ⟨w827350.hasSum, ?_, ?_, ?_, ?_, ?_⟩
  · refine tsum_of_norm_bounded ?_ (w225877 h1 ρ y hy f)
    unfold w982518
    rw [ENNReal.tsum_toReal_eq (fun α => ENNReal.mul_ne_top ENNReal.coe_ne_top (w827479 ρ α))]
    exact (ENNReal.summable_toReal (ne_of_lt hf')).hasSum
  · unfold w588466
    rw [← w827350.tsum_add hsg]
    exact tsum_congr fun α => by rw [map_add, add_smul]
  · have hfg := summable_mul_of_summable_norm w581550 hng
    unfold w588466
    rw [w827350.tsum_mul_tsum_eq_tsum_sum_antidiagonal hsg hfg]
    refine tsum_congr fun α => ?_
    rw [MvPowerSeries.coeff_mul, Finset.sum_smul]
    refine Finset.sum_congr rfl fun p hp => ?_
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
    rw [smul_mul_smul_comm, ← w135705, hp]
  · unfold w588466
    rw [tsum_eq_single 0]
    · simp [MvPowerSeries.coeff_one, w595827]
    · intro α hα
      simp [MvPowerSeries.coeff_one, hα]
  · intro c
    unfold w588466
    rw [← w827350.tsum_const_smul c]
    exact tsum_congr fun α => by rw [MvPowerSeries.coeff_smul, mul_smul]


def w361913 {σ : Type} (z : Σ n : ℕ, (Fin n → σ)) : σ →₀ ℕ := ∑ k, Finsupp.single (z.2 k) 1

theorem w263523 {σ : Type} [Fintype σ] {A : Type} [CommMonoid A] (x : σ → A)
    (z : Σ n : ℕ, (Fin n → σ)) : w595827 x (w361913 z) = ∏ k, x (z.2 k) := by
  classical
  unfold w595827 w361913
  have h : ∀ i, x i ^ (∑ k, Finsupp.single (z.2 k) 1) i =
      ∏ k, x i ^ (Finsupp.single (z.2 k) 1 i) := by
    intro i
    rw [Finsupp.finsetSum_apply, Finset.prod_pow_eq_pow_sum]
  rw [Finset.prod_congr rfl fun i _ => h i, Finset.prod_comm]
  refine Finset.prod_congr rfl fun k _ => ?_
  simp [Finsupp.single_apply, pow_ite]

theorem w451261 {σ : Type} [Fintype σ] (s : ℝ≥0) (z : Σ n : ℕ, (Fin n → σ)) :
    wt (fun _ => s) (w361913 z) = (s : ℝ≥0∞) ^ z.1 := by
  have h : wt (fun _ => s) (w361913 z) = w595827 (fun _ : σ => (s : ℝ≥0∞)) (w361913 z) := rfl
  rw [h, w263523, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

theorem w001860 {σ : Type} {n m : ℕ} (u : Fin n → σ) (v : Fin m → σ) :
    w361913 ⟨n + m, Fin.append u v⟩ = w361913 ⟨n, u⟩ + w361913 ⟨m, v⟩ := by
  simp [w361913, Fin.sum_univ_add]

theorem w146985 {σ : Type} (α : σ →₀ ℕ) : ∃ z : (Σ n : ℕ, (Fin n → σ)), w361913 z = α := by
  refine Finsupp.induction α ⟨⟨0, Fin.elim0⟩, by simp [w361913]⟩ ?_
  intro a b f _ _ ih
  obtain ⟨⟨m, v⟩, w573381⟩ := ih
  refine ⟨⟨b + m, Fin.append (fun _ : Fin b => a) v⟩, ?_⟩
  rw [w001860, w573381]
  congr 1
  simp [w361913]

def w358070 {σ : Type} (α : σ →₀ ℕ) : Σ n : ℕ, (Fin n → σ) := Classical.choose (w146985 α)

theorem w542323 {σ : Type} (α : σ →₀ ℕ) : w361913 (w358070 α) = α :=
  Classical.choose_spec (w146985 α)

open Classical in
def w652001 {σ : Type} (f : MvPowerSeries σ ℂ) (z : Σ n : ℕ, (Fin n → σ)) : ℂ :=
  if z = w358070 (w361913 z) then MvPowerSeries.coeff (w361913 z) f else 0

theorem w798660 {σ : Type} (f : MvPowerSeries σ ℂ) (z : Σ n : ℕ, (Fin n → σ))
    (hz : z ≠ w358070 (w361913 z)) : w652001 f z = 0 := by
  unfold w652001
  exact if_neg hz

theorem w126968 {σ : Type} (f : MvPowerSeries σ ℂ) (α : σ →₀ ℕ) :
    w652001 f (w358070 α) = MvPowerSeries.coeff α f := by
  unfold w652001
  rw [w542323, if_pos rfl]

theorem w515635 {σ : Type} {M : Type} [AddCommMonoid M] [TopologicalSpace M]
    (G : (Σ n : ℕ, (Fin n → σ)) → M) (r : (σ →₀ ℕ) → (Σ n : ℕ, (Fin n → σ)))
    (hr : ∀ α, w361913 (r α) = α) (hG : ∀ z, z ≠ r (w361913 z) → G z = 0) (α : σ →₀ ℕ) :
    ∑' b : ↥(w361913 ⁻¹' ({α} : Set (σ →₀ ℕ))), G b = G (r α) := by
  rw [tsum_eq_single (⟨r α, hr α⟩ : ↥(w361913 ⁻¹' ({α} : Set (σ →₀ ℕ))))]
  intro b hb
  apply hG
  intro h
  apply hb
  have hb' : w361913 (b : Σ n : ℕ, (Fin n → σ)) = α := b.2
  apply Subtype.ext
  rw [h, hb']

theorem w291386 {σ : Type} (G : (Σ n : ℕ, (Fin n → σ)) → ℝ≥0∞) :
    ∑' z, G z = ∑' α : σ →₀ ℕ, ∑' b : ↥(w361913 ⁻¹' ({α} : Set (σ →₀ ℕ))), G b := by
  calc ∑' z, G z = ∑' y : (Σ α : σ →₀ ℕ, ↥(w361913 ⁻¹' ({α} : Set (σ →₀ ℕ)))),
        G (Equiv.sigmaPreimageEquiv w361913 y) := ((Equiv.sigmaPreimageEquiv w361913).tsum_eq G).symm
    _ = _ := ENNReal.tsum_sigma' _

theorem w561907 {ι : Type} (g : ι → ℂ) (s : ℝ≥0) (d : ι → ℕ) :
    ∑' i, (‖g i‖₊ : ℝ≥0∞) * (s : ℝ≥0∞) ^ d i ≠ ⊤ ↔ Summable (fun i => ‖g i‖ * (s : ℝ) ^ d i) := by
  have h1 : (fun i => (‖g i‖₊ : ℝ≥0∞) * (s : ℝ≥0∞) ^ d i) =
      fun i => ((‖g i‖₊ * s ^ d i : ℝ≥0) : ℝ≥0∞) := by
    funext i
    simp
  have h2 : (fun i => ‖g i‖ * (s : ℝ) ^ d i) = fun i => ((‖g i‖₊ * s ^ d i : ℝ≥0) : ℝ) := by
    funext i
    simp
  rw [h1, h2, ENNReal.tsum_coe_ne_top_iff_summable, NNReal.summable_coe]

theorem v113546 {σ : Type} [Fintype σ] (c : (Σ n : ℕ, (Fin n → σ)) → ℂ) (s : ℝ≥0)
    (hc : Summable (fun z : (Σ n : ℕ, (Fin n → σ)) => ‖c z‖ * (s : ℝ) ^ z.1))
    (x : σ → ℂ) (hx : ∀ i, ‖x i‖ ≤ (s : ℝ)) :
    ∑' α : σ →₀ ℕ, (∑' b : ↥(w361913 ⁻¹' ({α} : Set (σ →₀ ℕ))), c b) • w595827 x α
      = ∑' n : ℕ, ∑ w : Fin n → σ, c ⟨n, w⟩ * ∏ k, x (w k) := by
  have hF : Summable (fun z : (Σ n : ℕ, (Fin n → σ)) => c z * ∏ k, x (z.2 k)) := by
    refine Summable.of_norm_bounded hc fun z => ?_
    rw [norm_mul, norm_prod]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    calc ∏ k, ‖x (z.2 k)‖ ≤ ∏ _k : Fin z.1, (s : ℝ) :=
          Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun k _ => hx _
      _ = (s : ℝ) ^ z.1 := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have h1 : ∑' α : σ →₀ ℕ, (∑' b : ↥(w361913 ⁻¹' ({α} : Set (σ →₀ ℕ))), c b) • w595827 x α
      = ∑' α : σ →₀ ℕ, ∑' b : ↥(w361913 ⁻¹' ({α} : Set (σ →₀ ℕ))),
          c b * ∏ k, x ((b : Σ n : ℕ, (Fin n → σ)).2 k) := by
    refine tsum_congr fun α => ?_
    rw [smul_eq_mul, ← tsum_mul_right]
    refine tsum_congr fun b => ?_
    have hb : w361913 (b : Σ n : ℕ, (Fin n → σ)) = α := b.2
    rw [← w263523 x (b : Σ n : ℕ, (Fin n → σ)), hb]
  rw [h1]
  calc _ = ∑' z : (Σ n : ℕ, (Fin n → σ)), c z * ∏ k, x (z.2 k) :=
        (hF.hasSum.tsum_fiberwise w361913).tsum_eq
    _ = _ := by
        rw [hF.tsum_sigma]
        exact tsum_congr fun n => tsum_fintype _

theorem v891008 {σ : Type} [Fintype σ] [DecidableEq σ] {n : ℕ}
    (q : ContinuousMultilinearMap ℂ (fun _ : Fin n => σ → ℂ) ℂ) (x : σ → ℂ) :
    q (fun _ => x) = ∑ w : Fin n → σ, q (fun k => Pi.single (w k) 1) * ∏ k, x (w k) := by
  have hx : x = ∑ i, x i • (Pi.single i 1 : σ → ℂ) := by
    ext j
    simp [Pi.single_apply]
  conv_lhs => rw [hx]
  rw [ContinuousMultilinearMap.map_sum]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [ContinuousMultilinearMap.map_smul_univ, smul_eq_mul, mul_comm]

def w309980 {σ : Type} [Fintype σ] {n : ℕ} (w : Fin n → σ) :
    ContinuousMultilinearMap ℂ (fun _ : Fin n => σ → ℂ) ℂ :=
  (ContinuousMultilinearMap.mkPiAlgebra ℂ (Fin n) ℂ).compContinuousLinearMap
    (fun k => ContinuousLinearMap.proj (w k))

theorem w927768 {σ : Type} [Fintype σ] {n : ℕ} (w : Fin n → σ) (m : Fin n → σ → ℂ) :
    w309980 w m = ∏ k, m k (w k) := by
  simp [w309980, ContinuousMultilinearMap.compContinuousLinearMap_apply,
    ContinuousMultilinearMap.mkPiAlgebra_apply]

theorem w882276 {σ : Type} [Fintype σ] {n : ℕ} (w : Fin n → σ) : ‖w309980 w‖ ≤ 1 := by
  refine ContinuousMultilinearMap.opNorm_le_bound zero_le_one fun m => ?_
  rw [w927768, norm_prod, one_mul]
  exact Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun k _ => norm_le_pi_norm (m k) (w k)

def w803018 {σ : Type} [Fintype σ] (c : (Σ n : ℕ, (Fin n → σ)) → ℂ) :
    FormalMultilinearSeries ℂ (σ → ℂ) ℂ :=
  fun n => ∑ w : Fin n → σ, c ⟨n, w⟩ • w309980 w

theorem w895281 {σ : Type} [Fintype σ] (c : (Σ n : ℕ, (Fin n → σ)) → ℂ) (n : ℕ)
    (x : σ → ℂ) : w803018 c n (fun _ => x) = ∑ w : Fin n → σ, c ⟨n, w⟩ * ∏ k, x (w k) := by
  simp [w803018, w927768]

theorem w880889 {σ : Type} [Fintype σ] (c : (Σ n : ℕ, (Fin n → σ)) → ℂ) (n : ℕ) :
    ‖w803018 c n‖ ≤ ∑ w : Fin n → σ, ‖c ⟨n, w⟩‖ := by
  unfold w803018
  refine le_trans (norm_sum_le _ _) (Finset.sum_le_sum fun w _ => ?_)
  refine le_trans (norm_smul_le _ _) ?_
  simpa using mul_le_mul_of_nonneg_left (w882276 w) (norm_nonneg (c ⟨n, w⟩))

theorem w890451 {σ : Type} [Fintype σ] (c : (Σ n : ℕ, (Fin n → σ)) → ℂ) (s : ℝ≥0)
    (hc : Summable (fun z : (Σ n : ℕ, (Fin n → σ)) => ‖c z‖ * (s : ℝ) ^ z.1)) :
    (s : ℝ≥0∞) ≤ (w803018 c).radius := by
  refine (w803018 c).le_radius_of_summable ?_
  have h2 : Summable (fun n : ℕ => ∑ w : Fin n → σ, ‖c ⟨n, w⟩‖ * (s : ℝ) ^ n) :=
    hc.sigma.congr fun n => tsum_fintype _
  refine Summable.of_nonneg_of_le
    (fun n => mul_nonneg (norm_nonneg _) (pow_nonneg (NNReal.coe_nonneg s) _)) (fun n => ?_) h2
  rw [← Finset.sum_mul]
  exact mul_le_mul_of_nonneg_right (w880889 c n) (pow_nonneg (NNReal.coe_nonneg s) _)

theorem w861491 {σ : Type} [Fintype σ] [DecidableEq σ]
    (p : FormalMultilinearSeries ℂ (σ → ℂ) ℂ) (z : Σ n : ℕ, (Fin n → σ)) :
    ‖p z.1 (fun k => Pi.single (z.2 k) 1)‖ ≤ ‖p z.1‖ := by
  refine le_trans ((p z.1).le_opNorm _) ?_
  refine le_of_le_of_eq (mul_le_mul_of_nonneg_left
    (Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun k _ => ?_) (norm_nonneg _)) (mul_one _)
  refine (pi_norm_le_iff_of_nonneg zero_le_one).2 fun j => ?_
  by_cases h : j = z.2 k <;> simp [h]

theorem v720589 {r : ℝ≥0∞} (hr : 0 < r) (N : ℕ) :
    ∃ s : ℝ≥0, 0 < s ∧ (s : ℝ≥0∞) < r ∧ (((N : ℝ≥0) * s : ℝ≥0) : ℝ≥0∞) < r := by
  have hpos : 0 < r / ((N : ℝ≥0∞) + 1) := ENNReal.div_pos_iff.mpr ⟨hr.ne', by simp⟩
  obtain ⟨s, hs0, hs⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hpos
  have hs' : (s : ℝ≥0∞) * ((N : ℝ≥0∞) + 1) < r := by
    rwa [ENNReal.lt_div_iff_mul_lt (by simp) (by simp)] at hs
  refine ⟨s, by exact_mod_cast hs0, lt_of_le_of_lt ?_ hs', lt_of_le_of_lt ?_ hs'⟩
  · exact le_mul_of_one_le_right zero_le le_add_self
  · push_cast
    rw [mul_comm]
    gcongr
    exact le_self_add

theorem w761525 : w211692.B.w078233 := by
  intro σ _ Φ
  classical
  constructor
  · rintro ⟨p, r, hp⟩
    obtain ⟨s, hs0, hsr, w679712⟩ := v720589 hp.r_pos (Fintype.card σ)
    let c : (Σ n : ℕ, (Fin n → σ)) → ℂ := fun z => p z.1 (fun k => Pi.single (z.2 k) 1)
    have w465089 := p.summable_norm_mul_pow (lt_of_lt_of_le w679712 hp.r_le)
    have hP : Summable (fun z : (Σ n : ℕ, (Fin n → σ)) => ‖p z.1‖ * (s : ℝ) ^ z.1) := by
      refine (summable_sigma_of_nonneg
        (fun z => mul_nonneg (norm_nonneg _) (pow_nonneg (NNReal.coe_nonneg s) _))).2
        ⟨fun n => Summable.of_finite, ?_⟩
      refine w465089.congr fun n => ?_
      rw [tsum_fintype]
      show ‖p n‖ * (((Fintype.card σ : ℝ≥0) * s : ℝ≥0) : ℝ) ^ n =
        ∑ _w : Fin n → σ, ‖p n‖ * (s : ℝ) ^ n
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, nsmul_eq_mul]
      push_cast
      ring
    have hc : Summable (fun z : (Σ n : ℕ, (Fin n → σ)) => ‖c z‖ * (s : ℝ) ^ z.1) :=
      Summable.of_nonneg_of_le
        (fun z => mul_nonneg (norm_nonneg _) (pow_nonneg (NNReal.coe_nonneg s) _))
        (fun z => mul_le_mul_of_nonneg_right (w861491 p z)
          (pow_nonneg (NNReal.coe_nonneg s) _)) hP
    refine ⟨fun α => ∑' b : ↥(w361913 ⁻¹' ({α} : Set (σ →₀ ℕ))), c b,
      ⟨fun _ => s, fun _ => hs0, ?_⟩, ?_⟩
    · refine lt_of_le_of_lt ?_
        (lt_top_iff_ne_top.2 ((w561907 c s (fun z => z.1)).2 hc))
      rw [w291386]
      unfold w982518
      refine ENNReal.tsum_le_tsum fun α => ?_
      calc (‖MvPowerSeries.coeff α
              (fun α => ∑' b : ↥(w361913 ⁻¹' ({α} : Set (σ →₀ ℕ))), c b : MvPowerSeries σ ℂ)‖₊ :
              ℝ≥0∞) * wt (fun _ => s) α
          ≤ (∑' b : ↥(w361913 ⁻¹' ({α} : Set (σ →₀ ℕ))), (‖c b‖₊ : ℝ≥0∞)) * wt (fun _ => s) α := by
            gcongr
            exact w814445 (fun b : ↥(w361913 ⁻¹' ({α} : Set (σ →₀ ℕ))) => c b)
        _ = _ := by
            rw [← ENNReal.tsum_mul_right]
            refine tsum_congr fun b => ?_
            have hb : w361913 (b : Σ n : ℕ, (Fin n → σ)) = α := b.2
            have h2 := w451261 (σ := σ) s (b : Σ n : ℕ, (Fin n → σ))
            rw [hb] at h2
            rw [h2]
    · filter_upwards [Metric.ball_mem_nhds (0 : σ → ℂ) (NNReal.coe_pos.2 hs0)] with x hx
      have hx' : ‖x‖ < (s : ℝ) := mem_ball_zero_iff.mp hx
      have hxi : ∀ i, ‖x i‖ ≤ (s : ℝ) := fun i => le_trans (norm_le_pi_norm x i) hx'.le
      have hxn : (‖x‖₊ : ℝ≥0∞) < r := by
        refine lt_of_le_of_lt (ENNReal.coe_le_coe.2 ?_) hsr
        rw [← NNReal.coe_le_coe, coe_nnnorm]
        exact hx'.le
      have hxr := (mem_eball_zero_iff (a := x) (r := r)).2 hxn
      have h := (hp.hasSum hxr).tsum_eq
      rw [zero_add] at h
      rw [← h]
      symm
      refine (v113546 c s hc x hxi).trans ?_
      exact tsum_congr fun n => (v891008 (p n) x).symm
  · rintro ⟨f, ⟨ρ, hρ, hfin⟩, hΦ⟩
    obtain ⟨s, hs0, w054901⟩ : ∃ s : ℝ≥0, 0 < s ∧ ∀ i, s ≤ ρ i := by
      rcases isEmpty_or_nonempty σ with hσ | hσ
      · exact ⟨1, one_pos, fun i => isEmptyElim i⟩
      · exact ⟨Finset.univ.inf' Finset.univ_nonempty ρ,
          (Finset.lt_inf'_iff _).2 fun i _ => hρ i, fun i => Finset.inf'_le _ (Finset.mem_univ i)⟩
    have hE : ∑' z, (‖w652001 f z‖₊ : ℝ≥0∞) * (s : ℝ≥0∞) ^ z.1 ≤ w982518 ρ f := by
      rw [w291386]
      unfold w982518
      refine ENNReal.tsum_le_tsum fun α => ?_
      calc ∑' b : ↥(w361913 ⁻¹' ({α} : Set (σ →₀ ℕ))),
            (‖w652001 f b‖₊ : ℝ≥0∞) * (s : ℝ≥0∞) ^ (b : Σ n : ℕ, (Fin n → σ)).1
          = ∑' b : ↥(w361913 ⁻¹' ({α} : Set (σ →₀ ℕ))),
              (‖w652001 f b‖₊ : ℝ≥0∞) * wt (fun _ => s) α := by
            refine tsum_congr fun b => ?_
            have hb : w361913 (b : Σ n : ℕ, (Fin n → σ)) = α := b.2
            have h2 := w451261 (σ := σ) s (b : Σ n : ℕ, (Fin n → σ))
            rw [hb] at h2
            rw [h2]
        _ = (‖MvPowerSeries.coeff α f‖₊ : ℝ≥0∞) * wt (fun _ => s) α := by
            rw [ENNReal.tsum_mul_right,
              w515635 (fun z => (‖w652001 f z‖₊ : ℝ≥0∞)) w358070 w542323
                (fun z hz => by simp [w798660 f z hz]) α]
            simp only [w126968]
        _ ≤ _ := by
            gcongr
            exact w322135 _ _ w054901 α
    have hc : Summable (fun z : (Σ n : ℕ, (Fin n → σ)) => ‖w652001 f z‖ * (s : ℝ) ^ z.1) :=
      (w561907 (w652001 f) s (fun z => z.1)).1 (ne_top_of_le_ne_top hfin.ne hE)
    have hpos : 0 < (w803018 (w652001 f)).radius :=
      lt_of_lt_of_le (ENNReal.coe_pos.2 hs0) (w890451 (w652001 f) s hc)
    have han := ((w803018 (w652001 f)).hasFPowerSeriesOnBall hpos).analyticAt
    refine han.congr ?_
    refine EventuallyEq.trans ?_ hΦ.symm
    filter_upwards [Metric.ball_mem_nhds (0 : σ → ℂ) (NNReal.coe_pos.2 hs0)] with x hx
    have hxi : ∀ i, ‖x i‖ ≤ (s : ℝ) := fun i =>
      le_trans (norm_le_pi_norm x i) (mem_ball_zero_iff.mp hx).le
    symm
    have w639332 : ∀ α, MvPowerSeries.coeff α f =
        ∑' b : ↥(w361913 ⁻¹' ({α} : Set (σ →₀ ℕ))), w652001 f b := fun α => by
      rw [w515635 (w652001 f) w358070 w542323 (w798660 f) α, w126968]
    calc ev f x = ∑' α : σ →₀ ℕ,
          (∑' b : ↥(w361913 ⁻¹' ({α} : Set (σ →₀ ℕ))), w652001 f b) • w595827 x α := by
          unfold ev w588466
          exact tsum_congr fun α => by rw [w639332 α]
      _ = _ := v113546 (w652001 f) s hc x hxi
      _ = (w803018 (w652001 f)).sum x := tsum_congr fun n => (w895281 (w652001 f) n x).symm

def w094317 : ℕ ≃ (Unit →₀ ℕ) where
  toFun n := Finsupp.single () n
  invFun α := α ()
  left_inv n := by simp
  right_inv α := Finsupp.ext fun u => by
    cases u
    simp

theorem w388611 (f : MvPowerSeries Unit ℂ) (t : ℂ) :
    ev f (fun _ => t) = ∑' n : ℕ, MvPowerSeries.coeff (Finsupp.single () n) f * t ^ n := by
  unfold ev w588466
  rw [← w094317.tsum_eq]
  refine tsum_congr fun n => ?_
  show MvPowerSeries.coeff (Finsupp.single () n) f • w595827 (fun _ => t) (Finsupp.single () n) = _
  simp [w595827]

theorem w732876 (f : MvPowerSeries Unit ℂ) (hf : f ∈ w636764 Unit) :
    HasFPowerSeriesAt (fun t : ℂ => ev f (fun _ => t))
      (FormalMultilinearSeries.ofScalars ℂ
        (fun n => MvPowerSeries.coeff (Finsupp.single () n) f)) 0 := by
  obtain ⟨ρ, hρ, hfin⟩ := hf
  have hsum : Summable (fun n : ℕ =>
      ‖MvPowerSeries.coeff (Finsupp.single () n) f‖ * ((ρ ()) : ℝ) ^ n) := by
    refine (w561907 (fun n : ℕ => MvPowerSeries.coeff (Finsupp.single () n) f) (ρ ())
      (fun n => n)).mp ?_
    refine ne_of_eq_of_ne ?_ hfin.ne
    unfold w982518
    rw [← w094317.tsum_eq]
    refine tsum_congr fun n => ?_
    show _ = (‖MvPowerSeries.coeff (Finsupp.single () n) f‖₊ : ℝ≥0∞) * wt ρ (Finsupp.single () n)
    simp [wt]
  have w062432 : ((ρ ()) : ℝ≥0∞) ≤ (FormalMultilinearSeries.ofScalars ℂ
      (fun n => MvPowerSeries.coeff (Finsupp.single () n) f)).radius := by
    refine FormalMultilinearSeries.le_radius_of_summable _ ?_
    simpa [FormalMultilinearSeries.ofScalars_norm] using hsum
  have hpos : 0 < (FormalMultilinearSeries.ofScalars ℂ
      (fun n => MvPowerSeries.coeff (Finsupp.single () n) f)).radius :=
    lt_of_lt_of_le (ENNReal.coe_pos.2 (hρ ())) w062432
  have h := ((FormalMultilinearSeries.ofScalars ℂ
    (fun n => MvPowerSeries.coeff (Finsupp.single () n) f)).hasFPowerSeriesOnBall
      hpos).hasFPowerSeriesAt
  refine h.congr (Eventually.of_forall fun t => ?_)
  show (FormalMultilinearSeries.ofScalars ℂ
    (fun n => MvPowerSeries.coeff (Finsupp.single () n) f)).sum t = ev f (fun _ => t)
  rw [w388611]
  unfold FormalMultilinearSeries.sum
  refine tsum_congr fun n => ?_
  rw [FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul]

theorem w528780 : w211692.B.w004209 := by
  intro f hf g hg hfg
  have hL : Tendsto (fun t : ℂ => (fun _ : Unit => t)) (𝓝 0) (𝓝 0) := by
    have hcont : Continuous (fun t : ℂ => (fun _ : Unit => t)) :=
      continuous_pi fun _ => continuous_id
    exact hcont.tendsto 0
  have h1 := w732876 f hf
  have h2 := w732876 g hg
  have w860464 := h1.congr (hfg.comp_tendsto hL)
  have heq := w860464.eq_formalMultilinearSeries h2
  refine MvPowerSeries.ext fun α => ?_
  have hα : α = Finsupp.single () (α ()) := Finsupp.ext fun u => by
    cases u
    simp
  have h3 := congrArg (fun p : FormalMultilinearSeries ℂ ℂ ℂ => p (α ()) (fun _ => 1)) heq
  simp only [FormalMultilinearSeries.ofScalars_apply_eq, one_pow, smul_eq_mul, mul_one] at h3
  rw [hα]
  exact h3

end

end w211692.B.w525273
