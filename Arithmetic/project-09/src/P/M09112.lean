module

public import P.M35046

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace w357961.w080701.w115140
open w903466 v767560
variable {p : ℕ} [Fact p.Prime] {W : w630197 p} {j : ℕ} {η l : ℝ}

theorem w979702 {γ : ℝ → ℝ≥0} (hγ : ∀ μ ∉ w247121 η l, γ μ = 0) (ϱ : ℝ≥0) (i : ℕ) (μ : ℝ) :
    w662315 η l j ϱ γ i μ = if i < j then ϱ * w609296 η l μ else if i = j then γ μ else 0 := by
  have off : γ * (1 - w609296 η l) = 0 := funext fun μ => by
    by_cases h : μ ∈ w247121 η l <;> simp [w609296, h, hγ]
  have on : γ * w609296 η l = γ := funext fun μ => by
    by_cases h : μ ∈ w247121 η l <;> simp [w609296, h, hγ]
  rw [w662315, off, on, ite_self, add_zero]
  rcases lt_trichotomy i j with h | h | h <;> simp [h, ne_of_lt, ne_of_gt, not_lt_of_gt]
theorem w501202 {γ : ℝ → ℝ≥0} (hγ : ∀ μ ∉ w247121 η l, γ μ = 0) {c ϱ : ℝ≥0} (le : c ≤ ϱ) :
    (fun _ _ => c) ⊓ w662315 η l j ϱ γ = w662315 η l j c ((fun _ => c) ⊓ γ) := by
  funext i μ
  rw [Pi.inf_apply, Pi.inf_apply, w979702 hγ, w979702 fun μ hμ => by simp [hγ μ hμ]]
  by_cases h : μ ∈ w247121 η l <;> split_ifs <;> simp [w609296, h, le]
omit [Fact p.Prime] in
theorem w897326 {m : Measure ℝ} [IsFiniteMeasure m] (hm : m (Set.Ico 1 (p : ℝ))ᶜ = 0) {γ : ℝ → ℝ≥0}
    (hγ : w485894 p γ) : Integrable (fun μ => (γ μ : ℝ)) m := by
  obtain ⟨C, hC⟩ := hγ.2
  refine Integrable.of_bound hγ.1.coe_nnreal_real.aestronglyMeasurable C ?_
  filter_upwards [show ∀ᵐ μ ∂m, μ ∈ Set.Ico 1 (p : ℝ) from hm] with μ hμ
  simpa using hC ⟨μ, hμ, rfl⟩
theorem w494525 (h : w478944 p η l) {ρ : ℝ≥0} (hρ : 1 ≤ ρ) :
    ∫ μ, ((((fun _ => l.toNNReal) ⊓ ρ • v034202 η l) μ : ℝ) - (l.toNNReal • w609296 η l) μ) ^ 2 ∂w099946 p ≤ l ^ 2 / ρ := by
  refine le_trans (le_of_eq ?_) (h.w482297 (ρ := ρ) hρ)
  rw [← integral_indicator (s := w247121 η l) measurableSet_Ioo]
  refine integral_congr_ae (.of_forall fun μ => ?_)
  have hl : (l.toNNReal : ℝ) = l := Real.coe_toNNReal l (by linarith [h.w079641])
  by_cases hμ : μ ∈ w247121 η l
  · simp only [w609296, Set.indicator_of_mem hμ, Pi.inf_apply, Pi.smul_apply, smul_eq_mul, NNReal.coe_min,
      NNReal.coe_mul, hl, Pi.one_apply, mul_one]
    rcases le_total l (ρ * v034202 η l μ) with h | h
    · rw [min_eq_left h, max_eq_right (sub_nonpos.2 h), sub_self]
    · rw [min_eq_right h, max_eq_left (sub_nonneg.2 h)]
      ring
  · have : v034202 η l μ = 0 := nonpos_iff_eq_zero.1 (not_lt.1 fun e => hμ ((h.v596775 μ).2.1 e))
    simp [w609296, hμ, this]

variable [W.IsDense] {D : v873289 W} {G : w583508 W j} {O : w787681 D η l G} (h : w478944 p η l)
  (hG : w767388 D η l j G) {c ϱ : ℝ≥0} {β β' : ℝ → ℝ≥0} {x x' : w583508 W (j + 1)} (hx : O.Lift ϱ β x)
include h hG hx
theorem w099771 (hx' : O.Lift ϱ β' x') {L} (hL : w369767 L) :
    dist (x L) (x' L) ^ 2 = ∫ μ, ((β μ : ℝ) - β' μ) ^ 2 ∂w099946 p := by
  have int : ∀ {γ γ' : ℝ → ℝ≥0}, w485894 p γ → w485894 p γ' → Integrable (fun μ => (γ μ * γ' μ : ℝ)) (w099946 p) :=
    fun hγ hγ' => O.v008408 h hG ▸ w897326 O.Z.w122488 (hγ.mul hγ')
  have sq : ∀ μ, ((β μ : ℝ) - β' μ) ^ 2 = (β μ * β μ + β' μ * β' μ) - 2 * (β μ * β' μ) := fun μ => by ring
  simp only [sq]
  rw [v758105, ← w206583, ← w206583, hx.w360990 h hG hx hL, hx'.w360990 h hG hx' hL, hx.w360990 h hG hx' hL,
    integral_sub ((int hx.w740982 hx.w740982).fun_add (int hx'.w740982 hx'.w740982)) ((int hx.w740982 hx'.w740982).const_mul 2),
    integral_add (int hx.w740982 hx.w740982) (int hx'.w740982 hx'.w740982), integral_const_mul]
  ring

theorem w265756 (hc : c ≠ 0) (le : c ≤ ϱ) (hβ : ∀ μ, β μ ≤ ϱ) (supp : ∀ μ ∉ w247121 η l, β μ = 0) :
    O.Lift c ((fun _ => c) ⊓ β) (v551651 W c x) := by
  have hp : 3 ≤ p := le_trans (by norm_num) h.w868376
  have hδ : w485894 p ((fun _ => c) ⊓ β) := (w485894.const c).min hx.w740982.1
  have hL : w369767 (w864189 (v663444 0 : w617383 p j)) := w501424 (w140190 0)
  have eqv := w325495 hx.w228972.eqv c
  set Q := v551651 W c x (w864189 (v663444 0)) with hQ
  set w005195 := c • O.G' (v663444 0) ⊞₂ O.Z.F ((fun _ => c) ⊓ β) (Finsupp.single 0 1) with w474137
  have w775305 : w530770 (O.G' (v663444 0)) (O.Z.F ((fun _ => c) ⊓ β) (Finsupp.single 0 1)) = 0 :=
    ((O.w223809 h hG (w140190 0)).w740982 hδ).1 _ (by simp)
  have w805804 : w225675 w005195 ^ 2 =
      c * c * (j * v489123 η) + ∫ μ, (((fun _ => c) ⊓ β) μ * ((fun _ => c) ⊓ β) μ : ℝ) ∂O.Z.m := by
    rw [w909958, w126598, w775305, w889675, mul_pow, w670857 h hG, ← w206583, O.Z.w418773 hδ hδ (by simp)]
    ring
  have up := v645221 D c (w935758 hx.w740982) hp (ϱ := ϱ) (pos_iff_ne_zero.2 hc |>.trans_le le).ne'
    (fun i μ => by
      rw [w979702 supp]
      by_cases hμ : μ ∈ w247121 η l <;> split_ifs <;> simp [w609296, hμ, hβ]) hx.w228972.eqv hx.w305471 w418990
  rw [w501202 supp le, ← hQ, ← v201174, ← w206583 (v201174 ..), w797418 h hδ hδ hL, ← O.v008408 h hG, ← w805804] at up
  have lim := (w418990 (p := p) (j := j)).w081714 hx.w228972.eqv c
  have mem : ∀ i, w131330 c x (w864189 (v663444 0)) (w864189 (v663444 (i + 1))) ∈ w996485 G 1 := fun i =>
    subset_closure ⟨_, w828726 h hG hx i.succ_ne_zero hc le⟩
  have cone := w536074 h hG (1 : w234091 p j)
  have w163424 := fun N => (w270718 _ N).2.2.2 _ (cone.1.w014900 cone.2) fun i _ => mem i
  have w076694 : Q ∈ w996485 G 1 := cone.2.mem_of_tendsto lim (.of_forall w163424)
  have low : w225675 w005195 ^ 2 ≤ w530770 (O.w779923 Q) w005195 := by
    have lim' : Tendsto (fun N => O.w779923 (w199037 (fun i => w131330 c x (w864189 (v663444 0)) (w864189 (v663444 (i + 1)))) N)) atTop
        (𝓝 (O.w779923 Q)) := tendsto_iff_dist_tendsto_zero.2 ((tendsto_iff_dist_tendsto_zero.1 lim).congr fun N =>
          (w526243 h hG O.T (w163424 N) w076694).1.symm)
    refine ge_of_tendsto' ((w491093.tendsto (O.w779923 Q, w005195)).comp (lim'.prodMk_nhds tendsto_const_nhds))
      fun N => ?_
    rw [Function.comp_apply, w787681.w779923, w458104 h hG O.T mem]
    refine le_trans ?_ ((w270718 _ N).1 w005195)
    rw [le_div_iff₀' (by positivity)]
    simpa using Finset.card_nsmul_le_sum (Finset.range (N + 1)) _ _ fun i _ =>
      w805804.trans_le (v388482 h hG hx i.succ_ne_zero le)
  have w818790 : w225675 (O.w779923 Q) = w225675 Q := (w560912.w023146 _ _ _ Q 0).2
  have w779923 : O.w779923 Q = w005195 := w620398
    ((sq_le_sq₀ (w603083 _) (w603083 _)).1 (by rw [w818790]; exact (le_add_of_nonneg_right (sq_nonneg _)).trans up))
    low
  have w734719 : w623087 (w532075 W (j + 1) (w864189 (v663444 0))) Q (v201174 D η l j c ((fun _ => c) ⊓ β) (w864189 (v663444 0))) := by
    rw [← w818790, w779923, add_le_iff_nonpos_right] at up
    exact pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm up (sq_nonneg _))
  have w305471 : ∀ L, w369767 L → w623087 (w532075 W (j + 1) L) (v551651 W c x L) (v201174 D η l j c ((fun _ => c) ⊓ β) L) := by
    intro L hL'
    obtain ⟨g, rfl⟩ := w855205 hL hL'
    rw [← w077661 _ g _ hL, ← eqv g _ hL, v201174, ← (w309439 (w935758 hδ)).eqv g _ hL, w623087, w614683]
    exact w734719
  have w570789 := O.w823148 h hG
  refine ⟨hδ, ⟨eqv, fun L hL' => ?_⟩, w050165 hx.w228972.eqv c, fun L hL' => ?_, w779923, w305471⟩
  · simpa using ((w305471 L hL').w117678 hL' hp (w935758 hδ)).1 0
  · obtain ⟨g, rfl⟩ := w855205 hL hL'
    rw [← eqv g _ hL, ← w570789.w228972.eqv g _ hL, w446982]
    refine (w526243 h hG O.T w076694 (subset_closure ⟨_, w570789.w414198 h hG 1 0⟩)).2.2.symm.trans ?_
    rw [← w787681.w779923, w779923, w044525]
    exact (w834096 (O.G' (v663444 0)) _ c).trans (by rw [w775305, w670857 h hG, add_zero])

end w357961.w080701.w115140
