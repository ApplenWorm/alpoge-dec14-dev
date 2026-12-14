module

public import P.M93973
import P.M91336
import P.M79704
import P.M17475
import P.M24327
import P.M08120
import P.M28240
import all P.M37555

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

open Filter Topology
open scoped NNReal
noncomputable section
namespace w357961.w534253.w357961.w560388.v362312
open _root_.w357961
open w903466 w080701
variable {p : ℕ} [Fact p.Prime] {W : w630197 p} {D : v873289 W} {η l η' l' : ℝ} {j : ℕ}
  [W.IsDense] {G G' : w583508 W j} {O : w787681 D η l G} {O' : w787681 D η' l' G'}

private theorem w239099 (O : w787681 D η l G) (h : w080701.w478944 p η l)
    (hG : w767388 D η l j G) (c : ℝ≥0) :
    O.Lift c (Set.univ.indicator fun _ => c) fun E => c • w419586 G E := by
  simpa [Pi.smul_def] using (O.v752160 h hG).smul h hG c

private theorem v596775 (h' : w080701.w478944 p η' l') (sub : w247121 η' l' ⊆ w247121 η l) {μ : ℝ}
    (hμ : 1 ≤ μ) : v034202 η' l' μ ≤ (w452652 η' l' • w609296 η l) μ := by
  by_cases hA : μ ∈ w247121 η l
  · simp only [Pi.smul_apply, w609296, Set.indicator_of_mem hA, Pi.one_apply, smul_eq_mul, mul_one]
    exact Real.toNNReal_le_toNNReal ((min_le_left _ _).trans (by linarith))
  · simp [nonpos_iff_eq_zero.1 (not_lt.1 fun e => hA (sub ((h'.v596775 μ).2.1 e)))]

omit [Fact p.Prime] in
private theorem w715790 (h : w080701.w478944 p η l) : l.toNNReal ≤ w452652 η l :=
  Real.toNNReal_le_toNNReal (by rw [v579514]; nlinarith [h.w512593, h.v596482])

variable (h : w080701.w478944 p η l) (h' : w080701.w478944 p η' l') (hG : w767388 D η l j G)
  (hG' : w767388 D η' l' j G') (le : Le G' G)
include h h' hG hG' le

private theorem v768555 (O : w787681 D η l G) {q' : w583508 W (j + 1)}
    (hq' : O'.Lift (w452652 η' l') (v034202 η' l') q') : ∃ q, O.Lift (w452652 η' l') (v034202 η' l') q ∧ Le q' q := by
  set c := l'.toNNReal
  have hx := w239099 O h hG c
  have hx' := w239099 O' h' hG' c
  have y := (O.w099306 h hG c).w228972
  have y' := (O'.w099306 h' hG' c).w228972
  have r := (O.w099306 h hG (w452652 η' l')).w228972
  have r' := (O'.w099306 h' hG' (w452652 η' l')).w228972
  obtain ⟨q, hq, w234395⟩ := w595987 O h hG h' .univ (Set.subset_univ _) hx
  refine ⟨q, hq, w049305 hq'.w228972 r' hq.w228972.eqv r (w610237
    (fun v => w502972 hx'.w228972.eqv y'.eqv v) (fun v => w502972 hx.w228972.eqv y.eqv v)
    (fun E E' hE => ?_) (fun E => w029709 hq'.w228972 r' _) (fun E => w029709 hq.w228972 r _)
    (fun E => w551233.w726644 h' hG' hq' .univ (Set.subset_univ _) hx'
      (E₁ := fun ω => (E ω).1))
    (fun E => w234395 (fun ω => (E ω).1) (fun ω => (E ω).2)) fun v => w568863 hx'.w228972 y' hx.w228972.eqv
      y.eqv ((w958317 hG'.w228972.eqv (hG'.w963061 h') hG.w228972.eqv le).smul c)
      ((w551233.w968797 j.le_succ le).smul c) v)⟩
  exact hx'.w487303 h' hG' (E₁ := fun ω => (E ω).1) hE.v206528 _ hE.v255836 _
    (fun v _ => (w502972 hx.w228972.eqv y.eqv v).v062926 hE.snd) _

theorem w817567 (sub : w247121 η' l' ⊆ w247121 η l) {G₁ w315772 q q' : w583508 W (j + 1)}
    (hG₁ : w767388 D η l (j + 1) G₁) (step : w425501 D η l G G₁ q) (w979995 : w425501 D η' l' G' w315772 q') :
    Le w315772 G₁ := by
  obtain ⟨O, w294541, -, -⟩ := step
  obtain ⟨O', -, hq', w694965⟩ := w979995
  set c := l'.toNNReal
  have hl : 0 < l' := by linarith [h'.v596482]
  obtain ⟨q₂, hq₂, le₂⟩ := v768555 h h' hG hG' le O hq'
  have top := w294541.smul h hG (w452652 η' l')
  have below : Le q' fun E => w452652 η' l' • G₁ E := le₂.trans hq'.w228972.eqv hq₂.w228972 top.w228972.eqv
    (hq₂.mono h hG top (mul_one _).ge fun μ hμ => v596775 h' sub hμ.1)
  set ρ : ℕ → ℝ≥0 := fun n => ((n : ℝ≥0) + 1) ^ 2
  have one_le : ∀ n, 1 ≤ ρ n := fun n => one_le_pow₀ le_add_self
  have w038678 : ∀ n, Le (v551651 W c fun E => ρ n • q' E) fun E => c • G₁ E := fun n => by
    have hy := w238697 hG₁.w228972 (ρ n * w452652 η' l')
    have hc : c ≤ ρ n * w452652 η' l' := (w715790 h').trans (le_mul_of_one_le_left' (one_le n))
    have eq := fun E (hE : w369767 E) => hG₁.w790339 h hc hE
    refine w073360 (w088751 (w238697 hq'.w228972 _) hy c
      (O'.w439396 h' hG' hq' (one_le n)).w228972
      ⟨w325495 hy.eqv c, fun E hE => (eq E hE).symm ▸ (w238697 hG₁.w228972 c).w252960 E hE⟩ ?_) eq
    simpa only [smul_smul] using below.smul (ρ n)
  refine w253540 (Real.toNNReal_pos.2 hl).ne' (v414092 w038678 fun L hL => ?_)
  refine tendsto_iff_dist_tendsto_zero.2
    (squeeze_zero (g := fun n : ℕ => l' * (1 / ((n : ℝ) + 1))) (fun _ => dist_nonneg) (fun n => ?_)
      (by simpa using tendsto_one_div_add_atTop_nhds_zero_nat.const_mul l'))
  refine (pow_le_pow_iff_left₀ dist_nonneg (by positivity) two_ne_zero).1
    ((w694965 _ (one_le n) L hL).trans_eq ?_)
  push_cast [ρ]
  field_simp

end w357961.w534253.w357961.w560388.v362312
