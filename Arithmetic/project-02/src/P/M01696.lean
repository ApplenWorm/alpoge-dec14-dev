module

public import P.M71507
import P.M90292
import P.M38668
import P.M61070
import P.M49388
import P.M80197
import P.M02152
import all P.M73510

@[expose] public section

open Filter Topology
open scoped NNReal
noncomputable section
namespace w357961.w560388.v362312
open w903466 w080701
variable {p : ℕ} [Fact p.Prime] {W : w630197 p} {D : v873289 W} {η l η' l' : ℝ} {j : ℕ} [W.IsDense]
  {G G' : w583508 W j} {O : w787681 D η l G} {O' : w787681 D η' l' G'}

private theorem w239099 (O : w787681 D η l G) (h : w080701.w478944 p η l) (hG : w767388 D η l j G) (c : ℝ≥0) :
    O.Lift c (Set.univ.indicator fun _ => c) fun E => c • w419586 G E := by
  convert (O.v752160 h hG).smul h hG c using 1
  · simp
  · funext μ
    simp

private theorem v596775 (h' : w080701.w478944 p η' l') (sub : w247121 η' l' ⊆ w247121 η l) {μ : ℝ} (hμ : 1 ≤ μ) :
    v034202 η' l' μ ≤ (w452652 η' l' • w609296 η l) μ := by
  by_cases mem : μ ∈ w247121 η l
  · have low : v034202 η' l' μ ≤ w452652 η' l' := Real.toNNReal_mono ((min_le_left _ _).trans (by linarith))
    simpa [w609296, mem] using low
  · exact (not_lt.1 fun pos => mem (sub ((h'.v596775 μ).2.1 pos))).trans zero_le

omit [Fact p.Prime] in
private theorem w715790 (h : w080701.w478944 p η l) : l.toNNReal ≤ w452652 η l :=
  Real.toNNReal_le_toNNReal (by rw [v579514]; nlinarith [h.w512593, h.w079641])

variable (h : w080701.w478944 p η l) (h' : w080701.w478944 p η' l') (hG : w767388 D η l j G) (hG' : w767388 D η' l' j G') (le : Le G' G)
include h h' hG hG' le

private theorem v768555 (O : w787681 D η l G) {q' : w583508 W (j + 1)} (hq' : O'.Lift (w452652 η' l') (v034202 η' l') q') :
    ∃ q, O.Lift (w452652 η' l') (v034202 η' l') q ∧ Le q' q := by
  have hf := w239099 O h hG l'.toNNReal
  have hf' := w239099 O' h' hG' l'.toNNReal
  have hy := fun c => (O.w099306 h hG c).w228972
  have hy' := fun c => (O'.w099306 h' hG' c).w228972
  obtain ⟨q, hq, w042391⟩ := w595987 O h hG h' MeasurableSet.univ (Set.subset_univ _) hf
  have w079639 : Le (w419586 G') (w419586 G) := w958317 hG'.w228972.eqv (hG'.w963061 h') hG.w228972.eqv le
  have w515524 : Le (G'.up (j + 1)) (G.up (j + 1)) := w551233.w968797 j.le_succ le
  have eqv := w502972 hf.w228972.eqv (hy l'.toNNReal).eqv
  refine ⟨q, hq, w049305 (s := (6 : ZMod p)) hq'.w228972 (hy' (w452652 η' l')) hq.w228972.eqv (hy (w452652 η' l')) ?_⟩
  exact w610237 (θ := v384309 η' l') (C := w070878 p) (s := (6 : ZMod p)) (w502972 hf'.w228972.eqv (hy' l'.toNNReal).eqv) eqv
    (fun E E' hE => hf'.w487303 h' hG' hE.v206528 _ hE.v255836 _ (fun v _ => (eqv v).v062926 hE.snd) _)
    (fun E => w029709 hq'.w228972 (hy' _) _) (fun E => w029709 hq.w228972 (hy _) _)
    (fun E hE => w551233.w726644 h' hG' hq' MeasurableSet.univ (Set.subset_univ _) hf' hE) (fun E hE => w042391 _ _ hE)
    (w568863 hf'.w228972 (hy' _) hf.w228972.eqv (hy _).eqv (w079639.smul _) (w515524.smul _))

theorem w817567 (sub : w247121 η' l' ⊆ w247121 η l) {G₁ w315772 q q' : w583508 W (j + 1)} (hG₁ : w767388 D η l (j + 1) G₁)
    (step : w425501 D η l G G₁ q) (w979995 : w425501 D η' l' G' w315772 q') : Le w315772 G₁ := by
  obtain ⟨O, lift, -⟩ := step
  obtain ⟨O', -, hq', w305471⟩ := w979995
  obtain ⟨q'', hq'', le₁⟩ := v768555 h h' hG hG' le O hq'
  have w641148 := lift.smul h hG (w452652 η' l')
  have le₂ : Le q' fun E => w452652 η' l' • G₁ E := le₁.trans hq'.w228972.eqv hq''.w228972 w641148.w228972.eqv
    (hq''.mono h hG w641148 (mul_one _).ge fun μ hμ => v596775 h' sub hμ.1)
  have w514597 : ∀ ρ : ℝ≥0, 1 ≤ ρ → Le (v551651 W l'.toNNReal fun E => ρ • q' E) fun E => l'.toNNReal • G₁ E :=
    fun ρ hρ => by
      have top : ∀ E, w369767 E → v551651 W l'.toNNReal (fun E => (ρ * w452652 η' l') • G₁ E) E = l'.toNNReal • G₁ E :=
        fun E hE => hG₁.w790339 h ((w715790 h').trans (le_mul_of_one_le_left' hρ)) hE
      have w228972 := w238697 hG₁.w228972 (ρ * w452652 η' l')
      refine w073360 (w088751 (w238697 hq'.w228972 ρ) w228972 _ (O'.w439396 h' hG' hq' hρ).w228972
        ⟨w325495 w228972.eqv _, fun E hE => top E hE ▸ (hG₁.w228972.w252960 E hE).smul _⟩ ?_) top
      simpa only [mul_smul] using le₂.smul ρ
  have one_le : ∀ n : ℕ, (1 : ℝ≥0) ≤ n + 1 := fun n => le_add_self
  refine w253540 (Real.toNNReal_pos.2 (by linarith [h'.w079641] : 0 < l')).ne'
    (v414092 (fun n => w514597 _ (one_le n)) fun E hE => ?_)
  have lim : Tendsto (fun n : ℕ => l' ^ 2 / ((n + 1 : ℝ≥0) : ℝ)) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (l' ^ 2)
  refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg)
    (fun n => Real.le_sqrt_of_sq_le (w305471 _ (one_le n) E hE)) ?_)
  simpa using lim.sqrt

end w357961.w560388.v362312
