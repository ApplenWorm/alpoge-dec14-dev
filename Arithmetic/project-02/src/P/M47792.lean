import P.M42399

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace w439130.w705092.v776857.v728938
open w772194 (v506607 w142498)

variable {X ι : Type} [TopologicalSpace X] {C : w166840 X 1} {β : ι → Option ℂ} {e : ι → ℕ} {σ : ι → ℂ → X}
  {r ρ : ℝ}

def w798172 (Δ : MvPolynomial (Fin 1) ℂ) (ρ : ℝ) : Set ℂ :=
  {z | ρ⁻¹ < ‖z‖ ∨ ∃ b, MvPolynomial.eval (fun _ => b) Δ = 0 ∧ ‖z - b‖ < ρ}

theorem w058174 (Δ : MvPolynomial (Fin 1) ℂ) (ρ : ℝ) : IsOpen (w798172 Δ ρ) := by
  have h : w798172 Δ ρ = {z | ρ⁻¹ < ‖z‖} ∪ ⋃ b ∈ {b : ℂ | MvPolynomial.eval (fun _ => b) Δ = 0}, ball b ρ := by
    ext z
    simp [w798172, dist_eq_norm]
  rw [h]
  exact (isOpen_lt continuous_const continuous_norm).union (isOpen_biUnion fun _ _ => isOpen_ball)

theorem w361533 (Δ : MvPolynomial (Fin 1) ℂ) (ρ : ℝ) : IsCompact (w798172 Δ ρ)ᶜ :=
  (isCompact_closedBall (0 : ℂ) ρ⁻¹).of_isClosed_subset (w058174 Δ ρ).isClosed_compl fun _ hz =>
    mem_closedBall_zero_iff.2 (not_lt.1 fun h => hz (Or.inl h))

theorem w640680 {Δ : MvPolynomial (Fin 1) ℂ} (hρ : 0 < ρ) {z : ℂ}
    (hz : z ∉ w798172 Δ ρ) : MvPolynomial.eval (fun _ => z) Δ ≠ 0 := fun h =>
  hz (Or.inr ⟨z, h, by simpa using hρ⟩)

theorem w036956 (h : C.w038698 β e σ r) (i : ι) {s : ℂ} (hs : s ∈ w940834 (e i) r) :
    C.p (σ i s) = fun _ => w946858 (β i) (e i) s := by
  rw [← w640075 (C.p (σ i s)), ((h.2.2.1 i).2.2.2 s hs).2]

theorem w769648 (h : C.w038698 β e σ r) (hρ : 0 < ρ) (hρr : ρ ≤ r) (i : ι) {s : ℂ}
    (hs : s ∈ w940834 (e i) r) : w946858 (β i) (e i) s ∈ w798172 C.Δ ρ ↔ s ∈ w940834 (e i) ρ := by
  have ha : 0 < ‖s‖ ^ e i := pow_pos (norm_pos_iff.2 hs.1) _
  have hr : ‖s‖ ^ e i < r := hs.2
  rcases hβ : β i with _ | b
  · have hz : ‖w946858 none (e i) s‖ = (‖s‖ ^ e i)⁻¹ := by simp [w946858]
    refine ⟨fun hn => ⟨hs.1, ?_⟩, fun hn => Or.inl ?_⟩
    · rcases hn with hn | ⟨b, hb, hn⟩
      · rwa [hz, inv_lt_inv₀ hρ ha] at hn
      · have h1 := (h.2.1 b hb).1
        have h2 := norm_sub_norm_le (w946858 none (e i) s) b
        have h3 := (inv_lt_inv₀ h.1 ha).2 hr
        linarith
    · rw [hz, inv_lt_inv₀ hρ ha]
      exact hn.2
  · have hb := (h.2.2.1 i).2.1 b hβ
    have hz : ‖w946858 (some b) (e i) s - b‖ = ‖s‖ ^ e i := by simp [w946858]
    refine ⟨fun hn => ⟨hs.1, ?_⟩, fun hn => Or.inr ⟨b, hb, hz ▸ hn.2⟩⟩
    rcases hn with hn | ⟨b', hb', hn⟩
    · have h1 := (h.2.1 b hb).1
      have h2 := norm_sub_norm_le (w946858 (some b) (e i) s) b
      have h3 := inv_anti₀ hρ hρr
      linarith
    · by_cases w917417 : b' = b
      · rwa [w917417, hz] at hn
      · have h1 := (h.2.1 b hb).2 b' hb' w917417
        have h2 := norm_sub_le_norm_sub_add_norm_sub b' (w946858 (some b) (e i) s) b
        rw [norm_sub_rev] at hn
        linarith

theorem w372419 (h : C.w038698 β e σ r) (hρ : 0 < ρ) (hρr : ρ ≤ r) {z : ℂ} (hz : z ∈ w798172 C.Δ ρ) :
    BijOn (fun w : ι × ℂ => σ w.1 w.2) {w | w.2 ∈ w940834 (e w.1) ρ ∧ w946858 (β w.1) (e w.1) w.2 = z}
      (C.v288850 fun _ => z) := by
  have hu : ∀ x ∈ C.v288850 fun _ => z, ∃! w : ι × ℂ, w.2 ∈ w940834 (e w.1) r ∧ σ w.1 w.2 = x := fun x hx => by
    refine h.2.2.2 x hx.1 ?_
    rw [show C.p x = fun _ => z from hx.2]
    exact hz.imp (inv_anti₀ hρ hρr).trans_lt fun ⟨b, hb, hn⟩ => ⟨b, hb, hn.trans_le hρr⟩
  have hm : MapsTo (fun w : ι × ℂ => σ w.1 w.2) {w | w.2 ∈ w940834 (e w.1) ρ ∧ w946858 (β w.1) (e w.1) w.2 = z}
      (C.v288850 fun _ => z) := fun w hw =>
    ⟨((h.2.2.1 w.1).2.2.2 _ (w127132 _ hρr hw.1)).1, by
      rw [mem_preimage, w036956 h _ (w127132 _ hρr hw.1), hw.2, mem_singleton_iff]⟩
  refine ⟨hm, fun w hw w' hw' he => ?_, fun x hx => ?_⟩
  · exact (hu _ (hm hw')).unique ⟨w127132 _ hρr hw.1, he⟩ ⟨w127132 _ hρr hw'.1, rfl⟩
  · obtain ⟨w, hw, rfl⟩ := (hu x hx).exists
    have he : w946858 (β w.1) (e w.1) w.2 = z := congrFun ((w036956 h _ hw).symm.trans hx.2) 0
    exact ⟨w, ⟨(w769648 h hρ hρr _ hw).1 (he ▸ hz), he⟩, rfl⟩

end w439130.w705092.v776857.v728938
