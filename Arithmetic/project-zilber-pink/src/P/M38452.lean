module

public import P.M27148

namespace w357961.w534253.w357961.w080701
export _root_.w357961.w080701 (w050165)
end w357961.w534253.w357961.w080701
namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace w357961.w534253.w357961.w080701.w115140
open _root_.w357961 _root_.w357961.w080701
open w903466 v767560
variable {p : ℕ} [Fact p.Prime] {W : w630197 p} {j : ℕ} {η l : ℝ}

theorem w979702 {γ : ℝ → ℝ≥0} (hγ : ∀ μ ∉ w247121 η l, γ μ = 0) (ϱ : ℝ≥0) (i : ℕ) (μ : ℝ) :
    w662315 η l j ϱ γ i μ = if i < j then ϱ * w609296 η l μ else if i = j then γ μ else 0 := by
  have h0 : γ μ * (1 - w609296 η l μ) = 0 := by
    by_cases hμ : μ ∈ w247121 η l
    · simp [w609296, Set.indicator_of_mem hμ]
    · simp [hγ μ hμ]
  have h1 : γ μ * w609296 η l μ = γ μ := by
    by_cases hμ : μ ∈ w247121 η l
    · simp [w609296, Set.indicator_of_mem hμ]
    · simp [hγ μ hμ]
  unfold w662315
  split_ifs <;> simp [h0, h1] <;> omega
theorem w501202 {γ : ℝ → ℝ≥0} (hγ : ∀ μ ∉ w247121 η l, γ μ = 0) {c ϱ : ℝ≥0} (le : c ≤ ϱ) :
    (fun _ _ => c) ⊓ w662315 η l j ϱ γ = w662315 η l j c ((fun _ => c) ⊓ γ) := by
  have hγ' : ∀ μ ∉ w247121 η l, ((fun _ => c) ⊓ γ) μ = 0 := fun μ hμ => by simp [hγ μ hμ]
  funext i μ
  show c ⊓ w662315 η l j ϱ γ i μ = w662315 η l j c ((fun _ => c) ⊓ γ) i μ
  rw [w979702 hγ, w979702 hγ']
  split_ifs
  · by_cases hμ : μ ∈ w247121 η l
    · simp [w609296, Set.indicator_of_mem hμ, le]
    · simp [w609296, Set.indicator_of_notMem hμ]
  · rfl
  · simp
omit [Fact p.Prime] in
theorem w897326 {m : Measure ℝ} [IsFiniteMeasure m] (hm : m (Set.Ico 1 (p : ℝ))ᶜ = 0)
    {γ : ℝ → ℝ≥0} (hγ : w485894 p γ) : Integrable (fun μ => (γ μ : ℝ)) m := by
  obtain ⟨C, hC⟩ := hγ.2
  refine Integrable.of_bound hγ.1.coe_nnreal_real.aestronglyMeasurable C ?_
  filter_upwards [mem_ae_iff.2 hm] with μ hμ
  rw [Real.norm_eq_abs, NNReal.abs_eq]
  exact_mod_cast hC ⟨μ, hμ, rfl⟩
theorem w494525 (h : w478944 p η l) {ρ : ℝ≥0} (hρ : 1 ≤ ρ) :
    ∫ μ, ((((fun _ => l.toNNReal) ⊓ ρ • v034202 η l) μ : ℝ) - (l.toNNReal • w609296 η l) μ) ^ 2 ∂w099946 p
      ≤ l ^ 2 / ρ := by
  have hl : (0 : ℝ) < l := by linarith [h.v596482]
  have hw : MeasurableSet (w247121 η l) := measurableSet_Ioo
  calc _ = ∫ μ in w247121 η l, (max (l - ρ * v034202 η l μ) 0) ^ 2 ∂w099946 p := by
        rw [← integral_indicator hw]
        congr 1
        funext μ
        by_cases hμ : μ ∈ w247121 η l
        · simp only [Set.indicator_of_mem hμ, w609296, Pi.inf_apply, Pi.smul_apply, smul_eq_mul,
            Pi.one_apply, NNReal.coe_min, NNReal.coe_mul, mul_one, Real.coe_toNNReal _ hl.le]
          rcases le_total l (ρ * v034202 η l μ) with hle | hle
          · rw [min_eq_left hle, max_eq_right (by linarith)]
            ring
          · rw [min_eq_right hle, max_eq_left (by linarith)]
            ring
        · have hψ : v034202 η l μ = 0 := by
            by_contra w713276
            exact hμ ((h.v596775 μ).2.1 (pos_iff_ne_zero.2 w713276))
          simp [Set.indicator_of_notMem hμ, w609296, hψ]
    _ ≤ _ := h.w482297 (ρ := ρ) (by exact_mod_cast hρ)
variable [W.IsDense] {D : v873289 W} {G : w583508 W j} {O : w787681 D η l G} (h : w478944 p η l)
  (hG : w767388 D η l j G) {c ϱ : ℝ≥0} {β β' : ℝ → ℝ≥0} {x x' : w583508 W (j + 1)} (hx : O.Lift ϱ β x)
include h hG hx
theorem w099771 (hx' : O.Lift ϱ β' x') {L} (hL : w369767 L) :
    dist (x L) (x' L) ^ 2 = ∫ μ, ((β μ : ℝ) - β' μ) ^ 2 ∂w099946 p := by
  rw [hx.v930172 h hG hx' hL]
  exact w439512.w570456 hx.w740982 hx'.w740982 hL h
theorem w265756 (hc : c ≠ 0) (le : c ≤ ϱ) (hβ : ∀ μ, β μ ≤ ϱ) (supp : ∀ μ ∉ w247121 η l, β μ = 0) :
    O.Lift c ((fun _ => c) ⊓ β) (v551651 W c x) := by
  have hp : 3 ≤ p := by have := h.w868376; omega
  have hδ : w485894 p ((fun _ => c) ⊓ β) := (w485894.const c).min hx.w740982.1
  have h0 : w369767 (w864189 (v663444 0 : w617383 p j)) := w501424 (w140190 0)
  have hm := w325495 hx.w228972.eqv c
  set Q := v551651 W c x (w864189 (v663444 0)) with hQ
  set ξ := c • O.G' (v663444 0) ⊞₂ O.Z.F ((fun _ => c) ⊓ β) (Finsupp.single 0 1) with hξ
  have w775305 : w530770 (O.G' (v663444 0)) (O.Z.F ((fun _ => c) ⊓ β) (Finsupp.single 0 1)) = 0 :=
    ((O.w223809 h hG (w140190 0)).w740982 hδ).1 _ (by simp)
  have w844367 : w225675 ξ ^ 2 =
      c * c * (j * v489123 η) + ∫ μ, (((fun _ => c) ⊓ β) μ * ((fun _ => c) ⊓ β) μ : ℝ) ∂O.Z.m := by
    rw [w909958, w126598, w775305, w889675, mul_pow, w670857 h hG, ← w206583,
      O.Z.w418773 hδ hδ (by simp)]
    ring
  have up := v645221 D c (w935758 hx.w740982) hp (ϱ := ϱ)
    (pos_iff_ne_zero.2 hc |>.trans_le le).ne'
    (fun i μ => by
      rw [w979702 supp]
      split_ifs
      · by_cases hμ : μ ∈ w247121 η l <;> simp [w609296, hμ]
      · exact hβ μ
      · exact zero_le) hx.w228972.eqv hx.w305471 w418990
  rw [w501202 supp le, ← hQ, ← v201174, ← w206583 (v201174 ..), w797418 h hδ hδ h0,
    ← O.v008408 h hG, ← w844367] at up
  have lim := (w418990 (p := p) (j := j)).w081714 hx.w228972.eqv c
  have mem : ∀ i, w131330 c x (w864189 (v663444 0)) (w864189 (v663444 (i + 1))) ∈ w996485 G 1 := fun i =>
    subset_closure ⟨_, w828726 h hG hx i.succ_ne_zero hc le⟩
  have cone := w536074 h hG (1 : w234091 p j)
  have w163424 := fun N => (w270718 _ N).2.2.2 _ (cone.1.w014900 cone.2) fun i _ => mem i
  have w076694 : Q ∈ w996485 G 1 := cone.2.mem_of_tendsto lim (.of_forall w163424)
  have low : w225675 ξ ^ 2 ≤ w530770 (O.w779923 Q) ξ := by
    have lim' : Tendsto (fun N => O.w779923 (w199037 (fun i => w131330 c x (w864189 (v663444 0)) (w864189 (v663444 (i + 1)))) N))
        atTop (𝓝 (O.w779923 Q)) := tendsto_iff_dist_tendsto_zero.2
      ((tendsto_iff_dist_tendsto_zero.1 lim).congr fun N => (w526243 h hG O.T (w163424 N) w076694).1.symm)
    refine ge_of_tendsto' ((w491093.tendsto (O.w779923 Q, ξ)).comp
      (lim'.prodMk_nhds tendsto_const_nhds)) fun N => ?_
    rw [Function.comp_apply, w787681.w779923, w458104 h hG O.T mem]
    refine le_trans ?_ ((w270718 _ N).1 ξ)
    rw [le_div_iff₀' (by positivity)]
    simpa using Finset.card_nsmul_le_sum (Finset.range (N + 1)) _ _ fun i _ =>
      w844367.trans_le (v388482 h hG hx i.succ_ne_zero le)
  have w824767 : w225675 (O.w779923 Q) = w225675 Q := (w560912.w023146 _ _ _ Q 0).2
  have w045403 : O.w779923 Q = ξ := w620398 ((sq_le_sq₀ (w603083 _) (w603083 _)).1
    (by rw [w824767]; exact (le_add_of_nonneg_right (sq_nonneg _)).trans up)) low
  have w811134 : w623087 (w532075 W (j + 1) (w864189 (v663444 0))) Q (v201174 D η l j c ((fun _ => c) ⊓ β) (w864189 (v663444 0))) := by
    rw [← w824767, w045403, add_le_iff_nonpos_right] at up
    exact (pow_eq_zero_iff two_ne_zero).1 (le_antisymm up (sq_nonneg _))
  have w962180 : ∀ L, w369767 L →
      w623087 (w532075 W (j + 1) L) (v551651 W c x L) (v201174 D η l j c ((fun _ => c) ⊓ β) L) := by
    intro L hL
    obtain ⟨g, rfl⟩ := w855205 h0 hL
    rw [← w077661 _ g _ h0, ← hm g _ h0, v201174, ← (w309439 (w935758 hδ)).eqv g _ h0, w623087,
      w614683]
    exact w811134
  have w570789 := O.w823148 h hG
  refine ⟨hδ, ⟨hm, fun L hL => ?_⟩, w050165 hx.w228972.eqv c, fun L hL => ?_, w045403, w962180⟩
  · simpa using ((w962180 L hL).w117678 hL hp (w935758 hδ)).1 0
  · obtain ⟨g, rfl⟩ := w855205 h0 hL
    rw [← hm g _ h0, ← w570789.w228972.eqv g _ h0, w446982]
    refine (w526243 h hG O.T w076694 (subset_closure ⟨_, w570789.w414198 h hG 1 0⟩)).2.2.symm.trans ?_
    rw [← w787681.w779923, w045403, w044525]
    exact (w834096 (O.G' (v663444 0)) _ c).trans (by rw [w775305, w670857 h hG, add_zero])
end w357961.w534253.w357961.w080701.w115140
