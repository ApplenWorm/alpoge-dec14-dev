import Mathlib
import P.M33870
import P.M62015
import P.M90195

namespace v648205
namespace w636409

open NumberField IsDedekindDomain
open scoped Pointwise

noncomputable section

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
  [IsGalois K L]

theorem w652832 (σ : Gal(L/K)) (v : HeightOneSpectrum (𝓞 K))
    (w573381 : v ∈ w698405 σ) :
    {Q : HeightOneSpectrum (𝓞 L) | Q.asIdeal.under (𝓞 K) = v.asIdeal ∧
        Q.asIdeal.inertia Gal(L/K) = ⊥ ∧ IsArithFrobAt (𝓞 K) σ Q.asIdeal}.ncard * orderOf σ =
      Nat.card (Subgroup.centralizer ({σ} : Set Gal(L/K))) := by
  classical
  obtain ⟨w828684, w356388, w446361, w171414, w238355⟩ := w573381
  have : w828684.IsPrime := w356388.isPrime
  have w269267 : w828684 ≠ ⊥ := by
    intro h
    apply v.ne_bot
    rw [← w446361, h]
    exact Ideal.comap_bot_of_injective _ (FaithfulSMul.algebraMap_injective (𝓞 K) (𝓞 L))
  have w565787 : ∀ g : Gal(L/K), g • w828684 ≠ ⊥ := by
    intro g h
    apply w269267
    have h' := congrArg (fun I : Ideal (𝓞 L) => g⁻¹ • I) h
    simpa using h'
  have w304882 : Subgroup.zpowers σ ≤ Subgroup.centralizer ({σ} : Set Gal(L/K)) :=
    (Subgroup.zpowers_le).mpr (Subgroup.mem_centralizer_singleton_iff.mpr rfl)
  have key : HeightOneSpectrum.asIdeal ''
      {Q : HeightOneSpectrum (𝓞 L) | Q.asIdeal.under (𝓞 K) = v.asIdeal ∧
        Q.asIdeal.inertia Gal(L/K) = ⊥ ∧ IsArithFrobAt (𝓞 K) σ Q.asIdeal} =
      MulAction.orbit (Subgroup.centralizer ({σ} : Set Gal(L/K))) w828684 := by
    ext I
    constructor
    · rintro ⟨Q, ⟨w715335, w687786, w004607⟩, rfl⟩
      obtain ⟨g, hg⟩ := Algebra.IsInvariant.exists_smul_of_under_eq (𝓞 K) (𝓞 L) Gal(L/K)
        w828684 Q.asIdeal (by rw [w446361, w715335])
      have h1 := w238355.conj g
      rw [← hg] at h1
      have h2 : g * σ * g⁻¹ = σ := w625445 w687786 h1 w004607
      have w455624 : g ∈ Subgroup.centralizer ({σ} : Set Gal(L/K)) := by
        rw [Subgroup.mem_centralizer_singleton_iff]
        calc g * σ = g * σ * g⁻¹ * g := by group
          _ = σ * g := by rw [h2]
      exact ⟨⟨g, w455624⟩, hg.symm⟩
    · rintro ⟨⟨g, w455624⟩, rfl⟩
      have hc : g * σ * g⁻¹ = σ := by
        rw [Subgroup.mem_centralizer_singleton_iff.mp w455624, mul_inv_cancel_right]
      refine ⟨⟨g • w828684, inferInstance, w565787 g⟩, ⟨?_, ?_, ?_⟩, rfl⟩
      · change (g • w828684).under (𝓞 K) = v.asIdeal
        rw [Ideal.under_smul]
        exact w446361
      · change (g • w828684).inertia Gal(L/K) = ⊥
        rw [Ideal.inertia_smul, w171414, Subgroup.map_bot]
      · change IsArithFrobAt (𝓞 K) σ (g • w828684)
        have h3 := w238355.conj g
        rwa [hc] at h3
  have hstab : MulAction.stabilizer (Subgroup.centralizer ({σ} : Set Gal(L/K))) w828684 =
      (Subgroup.zpowers σ).subgroupOf (Subgroup.centralizer ({σ} : Set Gal(L/K))) := by
    ext g
    rw [Subgroup.mem_subgroupOf, ← w423428 w171414 w238355, MulAction.mem_stabilizer_iff,
      MulAction.mem_stabilizer_iff]
    rfl
  rw [← Set.ncard_image_of_injective _ HeightOneSpectrum.asIdeal_injective, key,
    ← MulAction.index_stabilizer, hstab, ← Nat.card_zpowers,
    ← Nat.card_congr (Subgroup.subgroupOfEquivOfLe w304882).toEquiv, Subgroup.index_mul_card]

end

end w636409
end v648205
