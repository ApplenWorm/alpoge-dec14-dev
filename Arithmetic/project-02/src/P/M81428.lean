import P.M20203
import P.M85140

noncomputable section

namespace w439130.w902588.v349236

open Module
open scoped NNReal Classical

theorem w134023 {L : Type} [Field L] (S : w753444 L) {β : S.w931005} (hβ : β ∈ S.v259673) (h : S.val (S.w224517 β).1 = 2) :
    S.w278090 β ∈ S.v259673 ∧ S.w278090 β ≠ β ∧ ∀ γ ∈ S.v259673, γ.1 = (S.w224517 β).1 ↔ γ = S.w224517 β ∨ γ = S.w224517 (S.w278090 β) := by
  have ex : ∃ β' ∈ S.v259673, β' ≠ β ∧ (S.w224517 β').1 = (S.w224517 β).1 := by
    obtain ⟨γ, h1, h2⟩ := Finset.exists_mem_ne (show 1 < S.val (S.w224517 β).1 by omega) (S.w224517 β)
    exact ⟨S.w224517 γ, S.w093545.mpr (Finset.mem_filter.mp h1).1, fun e => h2 (by rw [← e, S.w460929]),
      by rw [S.w460929]; exact (Finset.mem_filter.mp h1).2⟩
  obtain ⟨f1, f2, w207706⟩ := ex.choose_spec
  rw [show ex.choose = S.w278090 β from (dif_pos ex).symm] at f1 f2 w207706
  have e : ({S.w224517 β, S.w224517 (S.w278090 β)} : Finset S.w931005) = S.v259673.filter fun γ => γ.1 = (S.w224517 β).1 := by
    refine Finset.eq_of_subset_of_card_le (Finset.insert_subset ?_ (Finset.singleton_subset_iff.mpr ?_)) ?_
    · exact Finset.mem_filter.mpr ⟨S.w093545.mpr hβ, rfl⟩
    · exact Finset.mem_filter.mpr ⟨S.w093545.mpr f1, w207706⟩
    · rw [Finset.card_pair fun e => f2 (S.w818513 e).symm]
      exact h.le
  exact ⟨f1, f2, fun γ hγ => by simpa [hγ] using (Finset.ext_iff.mp e γ).symm⟩

theorem w085470 : w314735 := by
  intro hC hA L _ S
  obtain ⟨a1, a2, a3, w560602⟩ := hA L S
  refine ⟨a1, a2, a3, fun β hβ h => ?_, fun hS β hβ => ?_, w560602, fun S' I => ?_⟩
  · obtain ⟨f1, f2, w207706⟩ := w134023 S hβ h
    have tt := (w207706 _ (S.w093545.mpr f1)).mpr (.inr rfl)
    exact ⟨f1, f2, (S.w818513 ((((w134023 S f1 (tt ▸ h)).2.2 _ (S.w093545.mpr hβ)).mp
      tt.symm).resolve_left fun e => f2 (S.w818513 e).symm)).symm, w207706⟩
  · have w570428 := S.w093545.mpr hβ
    have h1 := hS.2 β hβ
    have h2 := (hS.1 β.1).1
    simp only [w753444.w076362, Finset.mem_filter, hβ, w570428, true_and]
    refine ⟨by omega, fun h => ?_⟩
    have d0 : S.d (S.w224517 β).1 = 0 := by
      have := (hS.1 (S.w224517 β).1).1
      omega
    have v2 : S.val (S.w224517 β).1 = 2 := by
      have := a1 (S.w224517 β).1
      rw [d0, (hS.1 _).2 d0] at this
      omega
    obtain ⟨f1, -, w207706⟩ := w134023 S hβ v2
    have w074350 := S.w093545.mpr f1
    exact ⟨v2, f1, S.w460929 (S.w278090 β) ▸ (hS.2 _ w074350).mp ((w207706 _ w074350).mpr (.inr rfl) ▸ d0)⟩
  have bij : Function.Bijective I.w059037 :=
    have tb := fun i => w877358.w455234 ⟨(I.φ i).toRingEquiv, .refl L, (I.φ i).commutes⟩
    ⟨I.π.injective.sigma_map (β₂ := fun i => w877358 L (S'.K i)) fun i => (tb i).1,
      I.π.surjective.sigma_map (β₂ := fun i => w877358 L (S'.K i)) fun i => (tb i).2⟩
  refine ⟨bij, fun h => ?_⟩
  have nd : ∀ β, I.w059037 β ∈ S'.v259673 ↔ β ∈ S.v259673 := fun β => by
    rw [S.w842525, S'.w842525, ← h, bij.1.ne_iff]
  refine ⟨nd, fun i => ?_⟩
  have g := (hC.w415979 _ _ _ ⟨(I.φ i).toRingEquiv, .refl L, (I.φ i).commutes⟩).2
  have v : S'.val (I.π i) = S.val i := (Finset.card_bijective _ bij fun β => by
    rw [Finset.mem_filter, Finset.mem_filter, nd]
    exact and_congr_right' I.π.injective.eq_iff.symm).symm
  exact ⟨by rw [(hA L S').1, a1, g, v], v, g⟩

end w439130.w902588.v349236
