import Mathlib
import P.M51130

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace w099071.P

open Filter Topology UpperHalfPlane Metric w171634
open scoped MatrixGroups Modular

theorem w104335 (hJ1 : w585370) (hJ2 : w153466) (w368823 : w239012) : w210908 := by
  classical
  intro n V ⟨i, hi⟩
  obtain ⟨Y, w808137, w689326, w166508, w541273, -⟩ := w368823.2 n V i hi
  choose w992903 w127671 w439279 w834242 w814770 w998202 w558141 using w368823.1 n V i hi
  let U : ℂ → Set ℂ := fun z0 => if h : z0 ∈ v017302 then ball z0 (w992903 z0 h) else Set.univ
  let K : Set ℂ := UpperHalfPlane.coe '' ModularGroup.truncatedFundamentalDomain Y
  have hK : IsCompact K :=
    (ModularGroup.isCompact_truncatedFundamentalDomain Y).image UpperHalfPlane.continuous_coe
  have w562863 : K ⊆ v017302 := by
    rintro _ ⟨τ, -, rfl⟩
    exact τ.im_pos
  obtain ⟨t, w858620, hcov⟩ := hK.elim_nhds_subcover U (fun z0 w333658 => by
    have h := w562863 w333658
    simp only [U, dif_pos h]
    exact ball_mem_nhds z0 (w127671 z0 h))
  let w269095 : ℂ → Set (w558414 n) := fun z0 => if h : z0 ∈ v017302 then w439279 z0 h else ∅
  refine ⟨w808137 ∪ ⋃ z0 ∈ t, w269095 z0, ?_, ?_, ⋃ z0 ∈ t, {x | x ∈ V.V ∧ x i = w478872 z0}, ?_, ?_⟩
  · refine w689326.union (t.finite_toSet.biUnion fun z0 _ => ?_)
    simp only [w269095]
    split_ifs with h
    exacts [w834242 z0 h, Set.finite_empty]
  · intro β hβ
    rcases hβ with hβ | hβ
    · exact (w166508 β hβ).1
    · simp only [Set.mem_iUnion] at hβ
      obtain ⟨z0, -, hβ⟩ := hβ
      simp only [w269095] at hβ
      split_ifs at hβ with h
      · exact w814770 z0 h β hβ
      · exact absurd hβ (Set.notMem_empty _)
  · exact t.finite_toSet.biUnion fun z0 _ => V.fibre i hi (w478872 z0)
  · intro x hx
    obtain ⟨w416359, w551961⟩ := hJ2 (x i)
    obtain ⟨g, hg⟩ := ModularGroup.exists_smul_mem_fd w416359
    have hτ : w796585 (g • w416359) = x i := by rw [(hJ1.2.1 g w416359).1, w551961]
    let z : Fin n → ℂ := fun k =>
      if k = i then ((g • w416359 : ℍ) : ℂ) else ((Classical.choose (hJ2 (x k)) : ℍ) : ℂ)
    have w787437 : ∀ k, z k ∈ v017302 := by
      intro k
      simp only [z]
      split_ifs
      exacts [(g • w416359).im_pos, (Classical.choose (hJ2 (x k))).im_pos]
    have w261566 : w289926 z = x := by
      funext k
      simp only [w289926, z]
      split_ifs with hk
      · subst hk
        rw [w018188, hτ]
      · rw [w018188, Classical.choose_spec (hJ2 (x k))]
    have hzi : z i = ((g • w416359 : ℍ) : ℂ) := by simp [z]
    have hxV : w289926 z ∈ V.V := w261566 ▸ hx
    have key : ∀ β : w558414 n, ∀ u ∈ R, ∀ γ : Fin n → SL(2, ℤ), z = v089970 γ (β.β u) →
        x ∈ w289926 '' (β.β '' R) := by
      intro β u hu γ h
      refine ⟨β.β u, ⟨u, hu, rfl⟩, ?_⟩
      rw [← w261566, h, w732839 hJ1 γ (fun k => w857373 β (w788328 hu) k)]
    by_cases hY : Y < (g • w416359).im
    · obtain ⟨β, hβ, u, hu, γ, -, h⟩ := w541273 z w787437 hxV (by rw [hzi]; exact hY)
      exact Or.inr (Set.mem_biUnion (Or.inl hβ) (key β u hu γ h))
    · have w855932 : ((g • w416359 : ℍ) : ℂ) ∈ K := ⟨g • w416359, ⟨hg, not_lt.mp hY⟩, rfl⟩
      have h0 := hcov w855932
      simp only [Set.mem_iUnion] at h0
      obtain ⟨z0, w192344, w333658⟩ := h0
      have w772050 := w562863 (w858620 z0 w192344)
      simp only [U, dif_pos w772050] at w333658
      by_cases heq : ((g • w416359 : ℍ) : ℂ) = z0
      · left
        exact Set.mem_biUnion w192344 ⟨hx, by rw [← heq, w018188, hτ]⟩
      · have h1 : 0 < ‖z i - z0‖ := by
          rw [hzi]
          exact norm_pos_iff.mpr (sub_ne_zero.mpr heq)
        have h2 : ‖z i - z0‖ < w992903 z0 w772050 := by
          rw [hzi, ← dist_eq_norm]
          exact w333658
        obtain ⟨β, hβ, u, hu, γ, -, h⟩ := w998202 z0 w772050 z w787437 hxV h1 h2
        refine Or.inr (Set.mem_biUnion (Or.inr ?_) (key β u hu γ h))
        exact Set.mem_biUnion w192344 (by simp only [w269095, dif_pos w772050]; exact hβ)

end w099071.P
