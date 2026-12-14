import Mathlib
import P.M88753

set_option autoImplicit false

namespace w228282.K

open Topology Filter

theorem w744033 : w228282.w606974 := by
  intro κ _ D 𝓕 w767005 w058356 h𝓕 hA
  classical
  let W : ((κ → ℂ) → ℂ) → Set (κ → ℂ) := fun f =>
    if ∀ w ∈ D, f w = 0 then Set.univ else (D ∩ f ⁻¹' {0}ᶜ) ∪ (closure D)ᶜ
  have w909655 : ∀ f ∈ 𝓕, IsOpen (W f) := by
    intro f hf
    by_cases h : ∀ w ∈ D, f w = 0
    · simp only [W, if_pos h]
      exact isOpen_univ
    · simp only [W, if_neg h]
      exact ((hA f hf).continuousOn.isOpen_inter_preimage w767005 isOpen_compl_singleton).union
        isClosed_closure.isOpen_compl
  have w040182 : ∀ f ∈ 𝓕, Dense (W f) := by
    intro f hf
    by_cases h : ∀ w ∈ D, f w = 0
    · simp only [W, if_pos h]
      exact dense_univ
    · simp only [W, if_neg h]
      rw [dense_iff_inter_open]
      intro V hVo w536982
      by_cases hV : (V ∩ (closure D)ᶜ).Nonempty
      · obtain ⟨v, hv1, w291978⟩ := hV
        exact ⟨v, hv1, Or.inr w291978⟩
      · obtain ⟨v, w573381⟩ := w536982
        have hvc : v ∈ closure D := by
          by_contra hc
          exact hV ⟨v, w573381, hc⟩
        obtain ⟨z, hzV, w201816⟩ := (mem_closure_iff.mp hvc) V hVo w573381
        by_contra hno
        have w670016 : ∀ x ∈ V, x ∉ (D ∩ f ⁻¹' {0}ᶜ) ∪ (closure D)ᶜ := fun x hx hx' => hno ⟨x, hx, hx'⟩
        have w579418 : f =ᶠ[𝓝 z] 0 := by
          filter_upwards [(hVo.inter w767005).mem_nhds ⟨hzV, w201816⟩] with w hw
          by_contra hfw
          exact w670016 w hw.1 (Or.inl ⟨hw.2, hfw⟩)
        exact h fun w hw => (hA f hf).eqOn_zero_of_preconnected_of_eventuallyEq_zero w058356.isPreconnected w201816 w579418 hw
  have hS : (W '' 𝓕).Countable := h𝓕.image _
  have hden := dense_sInter_of_isOpen (S := W '' 𝓕) (by rintro _ ⟨f, hf, rfl⟩; exact w909655 f hf) hS
    (by rintro _ ⟨f, hf, rfl⟩; exact w040182 f hf)
  obtain ⟨w, w669210, w945463⟩ := hden.inter_open_nonempty D w767005 w058356.nonempty
  refine ⟨w, w669210, fun f hf hfw w' hw' => ?_⟩
  have w293587 : w ∈ W f := Set.mem_sInter.mp w945463 _ ⟨f, hf, rfl⟩
  by_contra w713276
  have h : ¬ ∀ w ∈ D, f w = 0 := fun h => w713276 (h w' hw')
  simp only [W, if_neg h] at w293587
  rcases w293587 with ⟨_, hfne⟩ | hc
  · exact hfne hfw
  · exact hc (subset_closure w669210)

end w228282.K
