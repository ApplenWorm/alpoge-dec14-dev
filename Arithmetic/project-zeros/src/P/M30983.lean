module
public import P.M63189

@[expose] public section

open scoped BigOperators

noncomputable section

namespace w920300.Filter.w166840

theorem w957276 {Ω α : Type*} [Fintype Ω] [Nonempty Ω] (Y : Ω → α) (s : Finset α)
    (hs : ∀ ω, Y ω ∈ s) (Φ : α → ℝ) :
    w357961.w932335.H Y ≤ (∑ ω, Φ (Y ω)) / Fintype.card Ω + Real.log (∑ a ∈ s, Real.exp (-Φ a)) := by
  classical
  set N : ℝ := (Fintype.card Ω : ℝ) with hN
  have w128625 : 0 < N := by rw [hN]; exact_mod_cast Fintype.card_pos
  set I := Finset.univ.image Y with hI
  set Z : ℝ := ∑ a ∈ s, Real.exp (-Φ a) with w512847
  have hIs : I ⊆ s := by
    intro a ha
    obtain ⟨ω, -, rfl⟩ := Finset.mem_image.mp ha
    exact hs ω
  obtain ⟨w644953⟩ := (inferInstance : Nonempty Ω)
  have w247349 : 0 < Z := Finset.sum_pos (fun a _ => Real.exp_pos _) ⟨Y w644953, hs w644953⟩
  have hpr : ∀ a, w357961.w932335.v780494 (fun ω => Y ω = a) = ((Finset.univ.filter fun ω => Y ω = a).card : ℝ) / N := by
    intro a
    unfold w357961.w932335.v780494
    congr 3
  have w518570 : ∀ a ∈ I, 0 < w357961.w932335.v780494 (fun ω => Y ω = a) := by
    intro a ha
    obtain ⟨ω, -, rfl⟩ := Finset.mem_image.mp ha
    rw [hpr]
    apply div_pos _ w128625
    exact_mod_cast Finset.card_pos.mpr ⟨ω, by simp⟩
  have w850081 : (∑ ω, Φ (Y ω)) / N = ∑ a ∈ I, w357961.w932335.v780494 (fun ω => Y ω = a) * Φ a := by
    rw [Finset.sum_comp, Finset.sum_div]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [hpr, nsmul_eq_mul]
    field_simp
  have w313712 : ∑ a ∈ I, w357961.w932335.v780494 (fun ω => Y ω = a) = 1 := by
    have h := Finset.card_eq_sum_card_image Y (Finset.univ : Finset Ω)
    simp_rw [hpr, ← Finset.sum_div]
    rw [div_eq_one_iff_eq w128625.ne', hN, Finset.card_univ.symm.trans h]
    push_cast
    rfl
  have w167635 : ∀ a ∈ I, Real.negMulLog (w357961.w932335.v780494 (fun ω => Y ω = a)) ≤
      w357961.w932335.v780494 (fun ω => Y ω = a) * Φ a + w357961.w932335.v780494 (fun ω => Y ω = a) * Real.log Z
        + (Real.exp (-Φ a) / Z - w357961.w932335.v780494 (fun ω => Y ω = a)) := by
    intro a ha
    set p := w357961.w932335.v780494 (fun ω => Y ω = a)
    have hp : 0 < p := w518570 a ha
    have hp' : p ≠ 0 := hp.ne'
    have hx : 0 < Real.exp (-Φ a) / (Z * p) := div_pos (Real.exp_pos _) (mul_pos w247349 hp)
    have w463900 := Real.log_le_sub_one_of_pos hx
    rw [Real.log_div (Real.exp_pos _).ne' (mul_pos w247349 hp).ne', Real.log_exp,
      Real.log_mul w247349.ne' hp.ne'] at w463900
    have h2 := mul_le_mul_of_nonneg_left w463900 hp.le
    have h3 : p * (Real.exp (-Φ a) / (Z * p) - 1) = Real.exp (-Φ a) / Z - p := by
      field_simp
    rw [h3] at h2
    rw [Real.negMulLog]
    nlinarith [h2]
  have w310101 : ∑ a ∈ I, Real.exp (-Φ a) ≤ Z :=
    Finset.sum_le_sum_of_subset_of_nonneg hIs (fun a _ _ => (Real.exp_pos _).le)
  have hH : w357961.w932335.H Y = ∑ a ∈ I, Real.negMulLog (w357961.w932335.v780494 (fun ω => Y ω = a)) := by
    unfold w357961.w932335.H
    rfl
  rw [hH, w850081]
  calc ∑ a ∈ I, Real.negMulLog (w357961.w932335.v780494 (fun ω => Y ω = a))
      ≤ ∑ a ∈ I, (w357961.w932335.v780494 (fun ω => Y ω = a) * Φ a + w357961.w932335.v780494 (fun ω => Y ω = a) * Real.log Z
        + (Real.exp (-Φ a) / Z - w357961.w932335.v780494 (fun ω => Y ω = a))) := Finset.sum_le_sum w167635
    _ = ∑ a ∈ I, w357961.w932335.v780494 (fun ω => Y ω = a) * Φ a + Real.log Z
        + ((∑ a ∈ I, Real.exp (-Φ a)) / Z - 1) := by
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul,
        w313712, ← Finset.sum_div, one_mul]
    _ ≤ ∑ a ∈ I, w357961.w932335.v780494 (fun ω => Y ω = a) * Φ a + Real.log Z := by
      have : (∑ a ∈ I, Real.exp (-Φ a)) / Z ≤ 1 := (div_le_one w247349).mpr w310101
      linarith

end w920300.Filter.w166840
