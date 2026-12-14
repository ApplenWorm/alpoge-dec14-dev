module
public import P.M68802

@[expose] public section

noncomputable section
namespace w439130.v875870.w507369
open NumberField Module TopologicalSpace w667230

theorem w546610 (hW : w629347) (hU : w064737) (hS : w666764)
    (h : w597841) : w898902 := by
  intro k _ _ V K D A hK hD hA r ε hε
  obtain ⟨Z₀, w901225, w220781⟩ := h k V K A 1 (fun _ => D) hK hA (fun _ => hD) r ε hε
  obtain ⟨Z, w512847, w521983, w733793⟩ := w063221 hU D Z₀ w901225
  refine ⟨Z, w512847, fun S w988597 w627752 w053395 w194647 w970660 w403622 => ?_⟩
  obtain ⟨C₀, hC₀⟩ := w220781 w988597 w053395 (fun _ => w627752) w194647 w403622 (fun _ => w970660)
  obtain ⟨C, hC⟩ := hS k S
  refine ⟨C₀ + max C 0, fun F _ _ _ hF P hP => ?_⟩
  have w883164 : P.pt ∉ D.v843634 := fun hx => hP (w733793 hx)
  obtain ⟨T, hTS, hT⟩ := w354815 (hW k V D w627752 w970660 F P w883164)
    (fun w : w877358 F => ∃ v ∈ S, w.v367619 v)
  have key := hC₀ F hF P (fun hx => hP (w521983 hx)) T (fun _ => 0)
  beta_reduce at key
  rw [Finset.sum_coe_sort T (fun w => w627752 F P w - w.w370835), Finset.sum_sub_distrib, sub_div] at key
  have hN : (∑ w ∈ T, w.w370835) / finrank k F ≤ max C 0 := by
    rcases (Nat.cast_nonneg (finrank k F) : (0 : ℝ) ≤ _).eq_or_lt with h0 | h0
    · rw [← h0, div_zero]
      exact le_max_right _ _
    · rw [div_le_iff₀ h0]
      exact (hC F T hTS).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) h0.le)
  have w543004 : w627752.v231767 P S = (∑ w ∈ T, w627752 F P w) / finrank k F := by
    rw [w793149.v231767, hT]
  rw [w543004]
  linarith

end w439130.v875870.w507369
