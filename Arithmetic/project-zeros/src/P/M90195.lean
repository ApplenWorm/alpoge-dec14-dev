import Mathlib
import P.M33870
import P.M20871

namespace v648205
namespace w636409

open NumberField IsDedekindDomain
open scoped Pointwise

noncomputable section

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
  [IsGalois K L]

theorem w625445 {σ τ : Gal(L/K)} {Q : Ideal (𝓞 L)}
    (hI : Q.inertia Gal(L/K) = ⊥) (h1 : IsArithFrobAt (𝓞 K) σ Q)
    (h2 : IsArithFrobAt (𝓞 K) τ Q) : σ = τ := by
  have h := h1.mul_inv_mem_inertia h2
  rw [hI, Subgroup.mem_bot] at h
  exact mul_inv_eq_one.mp h

private theorem w146064 {σ : Gal(L/K)} {Q : Ideal (𝓞 L)} [Q.IsMaximal]
    (hI : Q.inertia Gal(L/K) = ⊥) (hσ : IsArithFrobAt (𝓞 K) σ Q) :
    orderOf σ = Q.inertiaDeg (𝓞 K) := by
  classical
  have : (Q.under (𝓞 K)).IsMaximal := Ideal.IsMaximal.under (𝓞 K) Q
  let : Field ((𝓞 K) ⧸ Q.under (𝓞 K)) := Ideal.Quotient.field _
  let : Field ((𝓞 L) ⧸ Q) := Ideal.Quotient.field Q
  have : Finite ((𝓞 K) ⧸ Q.under (𝓞 K)) :=
    Finite.of_injective _ Ideal.algebraMap_quotient_injective
  let : Fintype ((𝓞 K) ⧸ Q.under (𝓞 K)) := Fintype.ofFinite _
  let φ := Ideal.Quotient.stabilizerHom Q (Q.under (𝓞 K)) Gal(L/K)
  have hinj : Function.Injective φ := by
    rw [← MonoidHom.ker_eq_bot_iff, Ideal.Quotient.ker_stabilizerHom]
    ext g
    constructor
    · intro hg
      have hg' : (g : Gal(L/K)) ∈ Q.inertia Gal(L/K) := fun x => hg x
      rw [hI, Subgroup.mem_bot] at hg'
      exact (Subgroup.mem_bot).mpr (Subtype.ext hg')
    · intro hg
      rw [Subgroup.mem_bot] at hg
      rw [hg]
      exact Subgroup.one_mem _
  have hφ : φ ⟨σ, hσ.mem_stabilizer⟩ =
      FiniteField.frobeniusAlgEquivOfAlgebraic ((𝓞 K) ⧸ Q.under (𝓞 K)) ((𝓞 L) ⧸ Q) := by
    ext x
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
    rw [FiniteField.coe_frobeniusAlgEquivOfAlgebraic]
    have h := hσ.mk_apply x
    rw [Nat.card_eq_fintype_card] at h
    exact h
  have hc : orderOf σ =
      orderOf (⟨σ, hσ.mem_stabilizer⟩ : MulAction.stabilizer Gal(L/K) Q) :=
    Subgroup.orderOf_coe (⟨σ, hσ.mem_stabilizer⟩ : MulAction.stabilizer Gal(L/K) Q)
  rw [hc, ← orderOf_injective φ hinj, hφ, FiniteField.orderOf_frobeniusAlgEquivOfAlgebraic,
    Ideal.inertiaDeg_eq_of_isMaximal (Q.under (𝓞 K)) Q]

theorem w423428 {σ : Gal(L/K)} {Q : Ideal (𝓞 L)} [Q.IsMaximal]
    (hI : Q.inertia Gal(L/K) = ⊥) (hσ : IsArithFrobAt (𝓞 K) σ Q) :
    MulAction.stabilizer Gal(L/K) Q = Subgroup.zpowers σ := by
  have hcard := Ideal.card_stabilizer_eq_card_inertia_mul_finrank (G := Gal(L/K))
    (Q.under (𝓞 K)) Q
  rw [hI, Subgroup.card_bot, one_mul] at hcard
  symm
  apply Subgroup.eq_of_le_of_card_ge
  · exact (Subgroup.zpowers_le (G := Gal(L/K))).mpr hσ.mem_stabilizer
  · rw [hcard, Nat.card_zpowers, w146064 hI hσ]

theorem w702568 {σ : Gal(L/K)} {Q : Ideal (𝓞 L)} [Q.IsMaximal]
    (hI : Q.inertia Gal(L/K) = ⊥) (hσ : IsArithFrobAt (𝓞 K) σ Q) :
    orderOf σ = Q.inertiaDeg (𝓞 K) :=
  w146064 hI hσ

theorem w561362 {Q : Ideal (𝓞 L)} [Q.IsMaximal] :
    Q.inertia Gal(L/K) = ⊥ ↔ Q.ramificationIdx (𝓞 K) = 1 := by
  rw [← Subgroup.card_eq_one,
    Ideal.card_inertia_eq_ramificationIdxIn (Q.under (𝓞 K)) Q,
    Ideal.ramificationIdxIn_eq_ramificationIdx (Q.under (𝓞 K)) Q Gal(L/K)]

end

end w636409
end v648205
