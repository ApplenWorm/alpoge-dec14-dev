module

public import P.M44948
public import P.M21443
public import P.M99878
public import P.M59505
public import P.M53332

@[expose] public section

open Filter Topology
noncomputable section
namespace w920300.w296662
open w357961 w357961.w560388

namespace w521680
variable {L : Type} [w694147 L]

theorem w192371 {x y : w560912 L} {δ : ℝ} (hδ : 0 ≤ δ) (h : w623087 x y δ) : dist x y ≤ δ * √(v296260 L) :=
  w560912.w363269 hδ (fun a => h.1 a) fun a => h.2 a

theorem w495675 (x : w560912 L) (δ : ℝ) : IsClosed {z : w560912 L | w623087 x z δ} := by
  have eq : {z : w560912 L | w623087 x z δ} = {z | x.v933416 (-δ) ≤ z} ∩ {z | z ≤ x.v933416 δ} := by
    ext z
    refine ⟨fun h => ⟨fun a => ?_, fun a => h.2 a⟩, fun h => ⟨fun a => ?_, fun a => h.2 a⟩⟩
    · simpa only [w560912.w328518, sub_neg_eq_add, add_sub_cancel_right] using h.1 (a + δ)
    · simpa only [w560912.w328518, sub_neg_eq_add, sub_add_cancel] using h.1 (a - δ)
  rw [eq]
  exact (w560912.v826455.preimage (continuous_const.prodMk continuous_id)).inter
    (w560912.v826455.preimage (continuous_id.prodMk continuous_const))

theorem w705962 (p : ℕ) [Fact p.Prime] (C : ℝ) :
    Tendsto (fun D : ℕ => C / (p : ℝ) ^ D) atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt (by exact_mod_cast (Fact.out : p.Prime).one_lt))

theorem w517104 (p : ℕ) [Fact p.Prime] {y y' : w560912 L} {c : ℝ}
    (h : ∀ᶠ D in atTop, w623087 y y' (c / (p : ℝ) ^ D)) : y = y' := by
  have lim := (w705962 p |c|).mul_const √(v296260 L)
  rw [zero_mul] at lim
  refine dist_le_zero.1 (ge_of_tendsto lim ?_)
  filter_upwards [h] with D hD
  have pos : (0 : ℝ) < (p : ℝ) ^ D := pow_pos (by exact_mod_cast (Fact.out : p.Prime).pos) D
  exact w192371 (div_nonneg (abs_nonneg c) pos.le)
    (hD.mono (div_le_div_of_nonneg_right (le_abs_self c) pos.le))

end w521680

open w521680 in
theorem w373451 : w521680 := by
  intro p _ M x
  refine ⟨fun ⟨c, hc⟩ => ?_, fun y y' ⟨c, hy⟩ ⟨c', hy'⟩ => ?_, fun y y' c hm hc h => ?_⟩
  · have pos : ∀ D : ℕ, (0 : ℝ) < (p : ℝ) ^ D := fun D => pow_pos (by exact_mod_cast (Fact.out : p.Prime).pos) D
    have w257306 : CauchySeq x := by
      refine Metric.cauchySeq_iff'.2 fun ε hε => ?_
      obtain ⟨D, hD, small⟩ := (hc.and ((w705962 p |c|).mul_const √(v296260 (M.Sub Unit))
        |>.eventually (gt_mem_nhds (by rwa [zero_mul])))).exists
      refine ⟨D, fun D' hD' => ?_⟩
      rw [dist_comm]
      exact (w192371 (div_nonneg (abs_nonneg c) (pos D).le)
        ((hD D' hD').mono (div_le_div_of_nonneg_right (le_abs_self c) (pos D).le))).trans_lt small
    have := w560912.v452909 (L := M.Sub Unit)
    obtain ⟨y, hy⟩ := cauchySeq_tendsto_of_complete w257306
    refine ⟨y, c, ?_⟩
    filter_upwards [hc] with D hD
    exact (w495675 (x D) _).mem_of_tendsto hy ((eventually_ge_atTop D).mono hD)
  · refine w517104 p (c := c + c') ?_
    filter_upwards [hy, hy'] with D hD hD'
    simpa only [add_div] using hD.symm.trans hD'
  · have bound := w192371 hc h
    rwa [show v296260 (M.Sub Unit) = 1 from hm, Real.sqrt_one, mul_one] at bound

end w920300.w296662
