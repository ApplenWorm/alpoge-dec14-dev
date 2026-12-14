module

public import P.M26387
public import P.M21443
public import P.M39365
public import P.M18542
public import P.M94311

@[expose] public section

open Filter Topology
noncomputable section
namespace w920300.w296662.w565755.v084879
open w357961 w357961.w560388 w920300.w296662

variable {K : Type} [Field K] {M : w322504.{0} K}

private theorem w419695 (n : w816164 M) {ι : Type} (S : ι → M.Sub Unit) (h : ∀ i, n.w911999 (S i)) :
    n.w911999 (⨅ i, S i) := by
  obtain ⟨C, -, -, w990904⟩ := n.w957648
  refine (w990904 _).1 (w926188 fun E _ => ?_)
  refine le_iInf fun i => (v747052.Sub.w316784 _ (iInf_le S i)).trans ?_
  exact w737917 ((w990904 (S i)).2 (h i)) _

private theorem w556933 {L : Type} [w694147 L] (z : ℕ → w560912 L) (w : w560912 L) (e : ℕ → ℝ)
    (he : Tendsto e atTop (𝓝 0)) (w305471 : ∀ D, w623087 (z D) w (e D)) (a : ℝ) :
    w.step a = ⨅ D, (z D).step (a - e D) := by
  refine le_antisymm (le_iInf fun D => (w305471 D).2 a) ?_
  rw [w.left a]
  refine le_iInf₂ fun b hb => ?_
  obtain ⟨D, hD⟩ := (he.eventually (gt_mem_nhds (half_pos (sub_pos.2 (Set.mem_Iio.1 hb))))).exists
  refine (iInf_le _ D).trans (((w305471 D).1 (a - e D)).trans (w.anti ?_))
  linarith

private theorem w958312 {p : ℕ} (hp : 1 < p) (n : w816164 M) {z : ℕ → M.F} {w : M.F}
    (hz : ∀ D, n.w746031 (z D)) (lim : w775657 p z w) : n.w746031 w := by
  obtain ⟨c, hc⟩ := lim
  obtain ⟨D₀, w341762⟩ := eventually_atTop.1 hc
  have pos : (1 : ℝ) < p := by exact_mod_cast hp
  have he : Tendsto (fun D : ℕ => |c| / (p : ℝ) ^ (D + D₀)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop ((tendsto_pow_atTop_atTop_of_one_lt pos).comp (tendsto_add_atTop_nat D₀))
  have w305471 : ∀ D, w623087 (z (D + D₀)) w (|c| / (p : ℝ) ^ (D + D₀)) := fun D =>
    (w341762 _ (Nat.le_add_left D₀ D)).mono (div_le_div_of_nonneg_right (le_abs_self c) (by positivity))
  intro a
  rw [w556933 (fun D => z (D + D₀)) w _ he w305471 a]
  exact w419695 n _ fun D => hz (D + D₀) _

theorem w730641 : w581356 := by
  intro p _ m Ω κ X 𝒩 x y hx lim M Φ h n hn
  obtain ⟨c, hc⟩ := lim
  exact w958312 (Fact.out : p.Prime).one_lt n (fun D => hx D M Φ h n hn)
    ⟨c, hc.mono fun D hD => (w088271 h).2 hD⟩

end w920300.w296662.w565755.v084879
