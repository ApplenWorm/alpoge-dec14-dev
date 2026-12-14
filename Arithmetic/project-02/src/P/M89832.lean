import P.M82316

namespace w439130.w902588.w984841

open Module Polynomial IntermediateField
open scoped NNReal Classical

variable {L Ω F : Type} [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F] [w030724 Ω F] {t : Ω}

private def w762749 (C : v861911 L F t) (γ : Ω ≃ₐ[C.N.1] Ω) : w205338 Ω F F where
  σ := C.ρ γ
  τ := γ.toRingEquiv
  comm c := C.w144029 γ c

private theorem w102158 (hC : w325526) (hD : w387482) (C : v861911 L F t)
    (γ : Ω ≃ₐ[C.N.1] Ω) (y : w877358 Ω F) (hy : y.v494659 0 C.X.x) (hK : C.X.K y ≠ 0) :
    let y' := y.v412612 (w762749 C γ)
    y'.v494659 0 C.X.x ∧ C.X.K y' ≠ 0 ∧ y'.val C.X.x = γ (y.val C.X.x) := by
  intro y'
  have hT := hC.w716734 Ω F F (w762749 C γ) y
  have hσ : ∀ f, (w762749 C γ).σ f = C.ρ γ f := fun _ => rfl
  have hτ : ∀ c, (w762749 C γ).τ c = γ c := fun _ => rfl
  have hfix := C.fix γ
  obtain ⟨hx, -, w169777⟩ := hD Ω F C.X y
  obtain ⟨-, -, w282871⟩ := hD Ω F C.X y'
  have hx0 : C.X.x ≠ 0 := by simpa using hx 0
  refine ⟨?_, ?_, ?_⟩
  · right
    have h1 := (hT C.X.x).1
    rw [hσ, hfix] at h1
    rw [show y' = y.v412612 (w762749 C γ) from rfl, h1]
    exact (y.w428718 hx0).1 hy
  · set v := y.val C.X.x
    have he : y.v494659 1 (C.X.x - algebraMap Ω F v) := y.w086193 hC.w701526 hy
    have w713276 : C.X.x - algebraMap Ω F v ≠ 0 := sub_ne_zero.mpr (hx v)
    have w472461 : 1 ≤ y.v121985 (C.X.x - algebraMap Ω F v) := (y.w428718 w713276).1 he
    have w365541 : ∀ c : Ω, C.X.x - algebraMap Ω F c = (1 : Ω) • C.X.x + algebraMap Ω F (-c) := by
      intro c; rw [one_smul, map_neg, sub_eq_add_neg]
    have h0 : y.v121985 ((1 : Ω) • C.X.x + algebraMap Ω F (-v)) ≠ 0 := by
      rw [← w365541]; omega
    have w399197 : C.ρ γ ((1 : Ω) • C.X.x + algebraMap Ω F (-v)) =
        (1 : Ω) • C.X.x + algebraMap Ω F (-γ v) := by
      simp only [one_smul]
      rw [map_add, hfix, C.w144029, map_neg]
    have h2 := (hT ((1 : Ω) • C.X.x + algebraMap Ω F (-v))).1
    rw [hσ, w399197] at h2
    have h3 : y'.v121985 ((1 : Ω) • C.X.x + algebraMap Ω F (-γ v)) ≠ 0 := by
      rw [show y' = y.v412612 (w762749 C γ) from rfl, h2]; exact h0
    rw [w282871 1 (-γ v) one_ne_zero h3, show y' = y.v412612 (w762749 C γ) from rfl, h2,
      ← w169777 1 (-v) one_ne_zero h0]
    exact hK
  · have h1 := (hT C.X.x).2
    rw [hσ, hfix, hτ] at h1
    exact h1

theorem w696232 : w237993 := by
  intro hC hD L Ω F _ _ _ _ _ _ t _ C
  let B₀ : Finset Ω := ((C.X.K).support.filter fun y => y.v494659 0 C.X.x).image fun y => y.val C.X.x
  refine ⟨insert 0 (insert 1 B₀), ⟨(0, 1), by simp [Finset.mem_offDiag]⟩, ?_, ?_⟩
  · intro y hy hK
    refine Finset.mem_insert_of_mem (Finset.mem_insert_of_mem ?_)
    exact Finset.mem_image.mpr ⟨y, Finset.mem_filter.mpr ⟨Finsupp.mem_support_iff.mpr hK, hy⟩, rfl⟩
  · intro γ a ha
    rcases Finset.mem_insert.mp ha with rfl | ha
    · simp
    rcases Finset.mem_insert.mp ha with rfl | ha
    · simp
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨w275887, hy0⟩ := Finset.mem_filter.mp hy
    obtain ⟨w918091, hK', hv'⟩ := w102158 hC hD C γ y hy0 (Finsupp.mem_support_iff.mp w275887)
    refine Finset.mem_insert_of_mem (Finset.mem_insert_of_mem ?_)
    rw [← hv']
    exact Finset.mem_image.mpr ⟨_, Finset.mem_filter.mpr ⟨Finsupp.mem_support_iff.mpr hK', w918091⟩, rfl⟩

end w439130.w902588.w984841
