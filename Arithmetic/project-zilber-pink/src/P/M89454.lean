module
public import P.M53516

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace w883580.Cone.w885806
open w357961 w357961.w080701 w357961.w560388

variable {p : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι] {N : Finset (OnePoint (ZMod p))} {n : ℕ}
  {a c : OnePoint (ZMod p) → ℕ → ℝ → ℝ≥0} {U : ι → Set ℝ} {ω : OnePoint (ZMod p) → ℕ → ι → ℝ≥0}

theorem w966040 (H : w875249 N n a c U ω) {μ : ℝ} (hμ : μ ∈ v383305 p) (j : ℕ) :
    v563031 n (N.card : ℝ)⁻¹ (fun j => ∑ v ∈ N, ((a v j μ : ℝ) + c v j μ)) (fun j => (w441589 N (a - c) j μ : ℝ)) (fun j => (w626881 U (w422785 N n ω) j μ : ℝ)) (j + 1) ≤ v563031 n (N.card : ℝ)⁻¹ (fun j => ∑ v ∈ N, ((a v j μ : ℝ) + c v j μ)) (fun j => (w441589 N (a - c) j μ : ℝ)) (fun j => (w626881 U (w422785 N n ω) j μ : ℝ)) j ∧
      0 ≤ v563031 n (N.card : ℝ)⁻¹ (fun j => ∑ v ∈ N, ((a v j μ : ℝ) + c v j μ)) (fun j => (w441589 N (a - c) j μ : ℝ)) (fun j => (w626881 U (w422785 N n ω) j μ : ℝ)) j := by
  have hμ1 := w771551 H.hW hμ
  have hk' : (3 : ℝ) ≤ N.card := by exact_mod_cast H.hk
  have w980622 : ∀ j, (1 - 2 * (N.card : ℝ)⁻¹) * (w626881 U (w422785 N n ω) j μ : ℝ) = w441589 N (a - c) j μ := by
    intro j
    rw [← w474295 N H.hk, ← NNReal.coe_mul, w585636 H j hμ]
  have w920691 : ∀ j, (w626881 U (w422785 N n ω) j μ : ℝ) ≤ ∑ v ∈ N, ((a v j μ : ℝ) - c v j μ) := by
    intro j
    have hb := w321471 N (a - c) j (by linarith : (0 : ℝ) < μ) H.hk
    have hs : ∑ v ∈ N, (((a - c) v j μ : ℝ≥0) : ℝ) = ∑ v ∈ N, ((a v j μ : ℝ) - c v j μ) := by
      refine Finset.sum_congr rfl fun v _ => ?_
      show ((a v j μ - c v j μ : ℝ≥0) : ℝ) = _
      rw [NNReal.coe_sub ((H.hac v j μ hμ).1)]
    rw [hs] at hb
    have e := w980622 j
    have w306636 : (0 : ℝ) < N.card := by linarith
    have e2 : (N.card : ℝ) * (w441589 N (a - c) j μ : ℝ) = (N.card - 2) * (w626881 U (w422785 N n ω) j μ : ℝ) := by
      rw [← e]
      field_simp
    rw [e2] at hb
    exact le_of_mul_le_mul_left hb (by linarith)
  have hz : ∀ j, n ≤ j → (∑ v ∈ N, ((a v j μ : ℝ) + c v j μ)) = 0 ∧ (w441589 N (a - c) j μ : ℝ) = 0 ∧
      (w626881 U (w422785 N n ω) j μ : ℝ) = 0 := by
    intro j hj
    have ht : w626881 U (w422785 N n ω) j μ = 0 := by
      simp [w626881, w422785, not_lt.2 hj]
    refine ⟨?_, ?_, by rw [ht]; rfl⟩
    · refine Finset.sum_eq_zero fun v _ => ?_
      rw [(H.ha v).2.2.2 j hj, (H.hc v).2.2.2 j hj]
      simp
    · rw [← w980622 j, ht]
      simp
  exact w979295 n (fun j => ∑ v ∈ N, ((a v j μ : ℝ) + c v j μ)) (fun j => ∑ v ∈ N, ((a v j μ : ℝ) - c v j μ)) (fun j => (w441589 N (a - c) j μ : ℝ)) (fun j => (w626881 U (w422785 N n ω) j μ : ℝ)) w980622 (fun j => NNReal.coe_nonneg _) w920691
    (w761982 N (fun v j => H.hac v j μ hμ)) hz j


theorem w119929 (H : w875249 N n a c U ω) {μ : ℝ} (hμ : μ ∈ v383305 p) (j : ℕ) :
    ((N.card : ℝ≥0)⁻¹ * w626881 U (w422785 N n ω) j μ + ∑ m ∈ (Finset.range n).filter (j < ·), w626881 U (w422785 N n ω) m μ) ≤ w994188 N a c j μ ∧
      ((w705425 N n a c U (w422785 N n ω)) j μ : ℝ) = v563031 n (N.card : ℝ)⁻¹ (fun j => ∑ v ∈ N, ((a v j μ : ℝ) + c v j μ)) (fun j => (w441589 N (a - c) j μ : ℝ)) (fun j => (w626881 U (w422785 N n ω) j μ : ℝ)) j := by
  have hr := (w966040 H hμ j).2
  unfold v563031 at hr
  have hle : ((N.card : ℝ≥0)⁻¹ * w626881 U (w422785 N n ω) j μ + ∑ m ∈ (Finset.range n).filter (j < ·), w626881 U (w422785 N n ω) m μ) ≤ w994188 N a c j μ := by
    rw [← NNReal.coe_le_coe, w441818 H j hμ]
    push_cast
    linarith
  refine ⟨hle, ?_⟩
  unfold w705425 v563031
  rw [NNReal.coe_sub hle, w441818 H j hμ]
  push_cast
  ring

theorem w356557 (H : w875249 N n a c U ω) {μ : ℝ} (hμ : μ ∈ v383305 p) (j : ℕ) :
    w098111 n U (w422785 N n ω) (w705425 N n a c U (w422785 N n ω)) j μ + (N.card : ℝ≥0)⁻¹ * w626881 U (w422785 N n ω) j μ =
      w994188 N a c j μ := by
  have hle := (w119929 H hμ j).1
  unfold w098111 w705425
  rw [add_assoc, add_comm (∑ m ∈ (Finset.range n).filter (j < ·), w626881 U (w422785 N n ω) m μ),
    tsub_add_cancel_of_le hle]

theorem w387939 (H : w875249 N n a c U ω) {j : ℕ} (hj : n ≤ j) : w994188 N a c j = 0 := by
  funext μ
  have ha0 : ∀ v, a v j = 0 := fun v => (H.ha v).2.2.2 j hj
  have hc0 : ∀ v, c v j = 0 := fun v => (H.hc v).2.2.2 j hj
  simp [w994188, w883580.v036057, Set.indicator_apply, ha0, hc0]

theorem w924108 (H : w875249 N n a c U ω) (j : ℕ) : Measurable (w994188 N a c j) := by
  have w934791 : ∀ v, Measurable (a v j) := fun v => (H.ha v).1 j
  have w618577 : ∀ v, Measurable (c v j) := fun v => (H.hc v).1 j
  have w413249 : ∀ v, Measurable fun μ => (((a - c) v j μ : ℝ≥0) : ℝ) :=
    fun v => ((w934791 v).sub (w618577 v)).coe_nnreal_real
  have hg : Measurable (w441589 N (a - c) j) := by
    unfold w441589
    refine Measurable.real_toNNReal (Measurable.sub (Finset.measurable_sum _ fun v _ => ?_)
      (measurable_const.mul measurable_id))
    exact (measurable_const.mul ((w413249 v).min measurable_id)).sub (w413249 v)
  unfold w994188 w883580.v036057
  refine Measurable.indicator ?_ (w196528 H.hW)
  exact ((Finset.measurable_sum _ fun v _ => (w934791 v).add (w618577 v)).sub hg).div_const _

theorem w792531 {U : ι → Set ℝ} (w262958 : ∀ i, MeasurableSet (U i)) (γ : ℕ → ι → ℝ≥0) (m : ℕ) :
    Measurable (w626881 U γ m) := by
  unfold w626881
  exact Finset.measurable_sum _ fun i _ => measurable_const.mul (measurable_real_toNNReal.indicator (w262958 i))

theorem w735467 (H : w875249 N n a c U ω) (w262958 : ∀ i, MeasurableSet (U i)) :
    w849085 n (w705425 N n a c U (w422785 N n ω)) := by
  classical
  choose w672824 w674354 using fun v => (H.ha v).2.1
  choose w708367 hBc using fun v => (H.hc v).2.1
  refine ⟨fun j => ?_, ⟨∑ v ∈ N, (w672824 v + w708367 v), fun j μ => ?_⟩, fun j μ => ?_, fun j hj => ?_⟩
  · unfold w705425
    exact (w924108 H j).sub ((measurable_const.mul (w792531 w262958 _ j)).add
      (Finset.measurable_sum _ fun m _ => w792531 w262958 _ m))
  · unfold w705425 w994188 w883580.v036057
    refine tsub_le_self.trans ?_
    rw [Set.indicator_apply]
    split_ifs
    · refine (NNReal.half_le_self _).trans (tsub_le_self.trans (Finset.sum_le_sum fun v _ => ?_))
      exact add_le_add (w674354 v j μ) (hBc v j μ)
    · exact bot_le
  · by_cases hμ : μ ∈ v383305 p
    · rw [← NNReal.coe_le_coe, (w119929 H hμ (j + 1)).2, (w119929 H hμ j).2]
      exact (w966040 H hμ j).1
    · have : w994188 N a c (j + 1) μ = 0 := by
        simp [w994188, w883580.v036057, Set.indicator_of_notMem hμ]
      simp [w705425, this]
  · funext μ
    simp [w705425, w387939 H hj]

end w883580.Cone.w885806
