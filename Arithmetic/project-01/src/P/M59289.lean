import Mathlib
import P.M52385
import P.M19542
import P.M14486
import P.M34245
import P.M11101
import P.M64650
set_option autoImplicit false

noncomputable section
namespace w810138
open Matrix
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

variable {g : ℕ}

private def w891433 (t : v460876 g ℚ) : Set (w300491 g) :=
  {τ | τ ∈ w499241 g ∧ ∀ A : v460876 g ℚ, w238469 A → A * t = t * A → w040329 τ * toR A = toR A * w040329 τ}

private lemma w898610 (t : v460876 g ℚ) (ht : w238469 t) : ∃ 𝔠 : Lie g, ∀ τ ∈ w891433 t,
    w496948 𝔠 τ ∧ w040329 τ ∈ w398963 𝔠 ∧ w398963 𝔠 ⊓ v034485 τ = ⊥ := by
  obtain ⟨hinf, ⟨𝔰, w796640, w961229⟩, -, hz, -⟩ := w890549 g
  obtain ⟨w589733, w680700, w612243⟩ := hz {t}
  obtain ⟨w156999, -, w426563⟩ := hz {B | w238469 B ∧ B * t = t * B}
  refine ⟨sInf {w589733, w156999, 𝔰}, fun τ hτ => ?_⟩
  have hmem : ∀ A, A ∈ sInf ({w589733, w156999, 𝔰} : Set (Lie g)) → w238469 A ∧ A * t = t * A := by
    intro A hA
    rw [← SetLike.mem_coe, LieSubalgebra.coe_sInf] at hA
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.iInter_iInter_eq_or_left,
      Set.iInter_iInter_eq_left, Set.mem_inter_iff, SetLike.mem_coe] at hA
    exact ⟨(w796640 A).1 hA.2.2, (w680700 A).1 hA.1 t rfl⟩
  have hcomm : ∀ Y ∈ w398963 (sInf ({w589733, w156999, 𝔰} : Set (Lie g))), w040329 τ * Y = Y * w040329 τ := by
    intro Y hY
    have hle : w398963 (sInf ({w589733, w156999, 𝔰} : Set (Lie g))) ≤
        LinearMap.ker (LinearMap.mulLeft ℝ (w040329 τ) - LinearMap.mulRight ℝ (w040329 τ)) := by
      refine Submodule.span_le.mpr ?_
      rintro _ ⟨A, hA, rfl⟩
      obtain ⟨hAs, w552858⟩ := hmem A hA
      simp only [SetLike.mem_coe, LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.mulLeft_apply,
        LinearMap.mulRight_apply, sub_eq_zero]
      exact hτ.2 A hAs w552858
    have := hle hY
    simpa only [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.mulLeft_apply,
      LinearMap.mulRight_apply, sub_eq_zero] using this
  have w513829 := ((w550940 g).1 τ hτ.1)
  refine ⟨⟨hτ.1, fun A hA => (hmem A hA).1, fun A hA => ?_⟩, ?_, ?_⟩
  · have h := hcomm (toR A) (Submodule.subset_span ⟨A, hA, rfl⟩)
    rw [h, sub_self]
    exact Submodule.zero_mem _
  · rw [hinf, Submodule.mem_iInf]
    intro 𝔥
    rw [Submodule.mem_iInf]
    intro w707706
    rcases w707706 with h | h | h
    · rw [h, w612243]
      intro B hB
      rw [Set.mem_singleton_iff.mp hB]
      exact hτ.2 t ht rfl
    · rw [h, w426563]
      exact fun B hB => hτ.2 B hB.1 hB.2
    · rw [Set.mem_singleton_iff.mp h, w961229]
      exact w513829.2.1
  · refine eq_bot_iff.mpr fun Y hY => ?_
    obtain ⟨w776505, w817816⟩ := Submodule.mem_inf.mp hY
    have hsum : w040329 τ * Y + Y * w040329 τ = 0 := by
      simpa only [v034485, LinearMap.mem_ker, LinearMap.add_apply, LinearMap.mulLeft_apply,
        LinearMap.mulRight_apply] using w817816
    rw [← hcomm Y w776505, ← two_smul ℝ] at hsum
    have h0 : w040329 τ * Y = 0 := (smul_eq_zero.mp hsum).resolve_left two_ne_zero
    have : Y = 0 := calc
      Y = -(w040329 τ * w040329 τ) * Y := by rw [w513829.1, neg_neg, Matrix.one_mul]
      _ = -(w040329 τ * (w040329 τ * Y)) := by rw [neg_mul, Matrix.mul_assoc]
      _ = 0 := by rw [h0, Matrix.mul_zero, neg_zero]
    rw [this]
    exact Submodule.zero_mem _

theorem w224820 : w467448 := by
  intro g
  refine ⟨?_, ?_⟩
  · have hsub : {τ : w300491 g | w296332 τ} ⊆ ⋃ t : v460876 g ℚ, {τ | w238469 t ∧ τ ∈ w891433 t} := by
      rintro τ ⟨hs, t, ht, hτ⟩
      exact Set.mem_iUnion.mpr ⟨t, ht, hs, hτ⟩
    have : Countable (v460876 g ℚ) :=
      inferInstanceAs (Countable (Fin g ⊕ Fin g → Fin g ⊕ Fin g → ℚ))
    refine Set.Countable.mono hsub (Set.countable_iUnion fun t => Set.Subsingleton.countable ?_)
    rintro τ ⟨ht, hτ⟩ τ' ⟨-, hτ'⟩
    obtain ⟨𝔠, w014629⟩ := w898610 t ht
    obtain ⟨w504272, hcx, hbot⟩ := w014629 τ hτ
    obtain ⟨w282190, w125194, -⟩ := (w764068 g τ).2.2.2 hτ.1
    obtain ⟨-, -, -, h4, -⟩ := w504161 g 𝔠 τ w504272
    have w330307 : v460018 𝔠 τ ⊆ v460018 ⊥ τ := (h4 ⊥ w282190).1.mpr (by rw [hbot]; exact bot_le)
    have hmem : τ' ∈ v460018 𝔠 τ := ⟨hτ'.1, Submodule.sub_mem _ (w014629 τ' hτ').2.1 hcx⟩
    have := w330307 hmem
    rw [w125194, Set.mem_singleton_iff] at this
    exact this.symm
  · rintro τ ⟨hs, t, ht, hτ⟩
    obtain ⟨𝔠, w014629⟩ := w898610 t ht
    obtain ⟨-, hcx, hbot⟩ := w014629 τ ⟨hs, hτ⟩
    have hmt : v804134 τ ≤ 𝔠 := ((w890549 g).2.2.2.2 τ hs).2 𝔠 hcx
    have hrs : w398963 (v804134 τ) ≤ w398963 𝔠 :=
      Submodule.span_mono (Set.image_mono (SetLike.coe_subset_coe.mpr hmt))
    have heq : w398963 (v804134 τ) ⊓ v034485 τ = ⊥ := eq_bot_iff.mpr (hbot ▸ inf_le_inf_right _ hrs)
    unfold sd w457948
    rw [Submodule.finrank_eq_zero.mpr heq, Nat.zero_div]

end w810138
