module

public import P.M81527
public import P.M69998
public import P.M15269
public import P.M74161
public import P.M56179
public import P.M65924

@[expose] public section

open Finset Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace w357961.v174784

theorem w786512 (F : Flat) (hF : F.w735106) : Nonempty (w525525 F) := by
  obtain ⟨r, hr, w800729⟩ := w728565 F
  have h0 : w333854 r := ⟨w800729, hr.move, hr.v113546, hr.add⟩
  obtain ⟨ρ⟩ := r.w273739
  obtain ⟨m⟩ := h0.w936078 ρ
  refine ⟨⟨m.W.N, h0.v296260 m, m.F, h0.w632427 m, h0.v666667 m, h0.add' m,
    w903551 h0 m fun _ _ hd => w752943 hF hr h0 hd, ?_⟩⟩
  intro σ κ _ _ _ s I E hs U hU
  obtain ⟨w⟩ := w752943 hF hr h0 (disjoint_empty_right I)
  obtain ⟨V, hVU, hV, hmem⟩ := mem_nhds_iff.1 hU
  refine mem_of_superset (eventually_curry_iff.2 ?_) (Set.preimage_mono hVU)
  filter_upwards [w517162 h0 m w.A s ⟨fun i => ⟨(hs.1 i).1, (hs.1 i).2.1⟩, hs.2⟩
    (hV.mem_nhds hmem), eventually_gt_atTop 0] with L hL w262360
  rcases isEmpty_or_nonempty σ with hσ | hσ
  · simp only [Fintype.card_eq_zero, Nat.cast_zero, zero_mul] at hL
    exact .of_forall fun j => by simpa [w926334] using hL
  have t := ((hr.w158275 hF s I E hs (Nat.cast_pos.2 w262360)).sub_const
    ((L : ℝ) * Real.log (Fintype.card σ))).const_mul (Fintype.card σ : ℝ)
  rw [← mul_sub] at t
  exact (t.congr fun j => by simp only [w926334]; ring) (hV.mem_nhds hL)

end w357961.v174784
