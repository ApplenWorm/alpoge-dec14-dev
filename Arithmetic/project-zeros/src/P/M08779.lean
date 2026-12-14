module

public import P.M55825

@[expose] public section

namespace w920300

open scoped Classical

open Module


theorem w227504 {G : Type*} [Group G] [Fintype G] (H : Subgroup G) (g : G) :
    ∃ m : ℕ, w780900 H 1 g = m := by
  have hconj : ∀ x : G, ∀ h ∈ H, ((x * h)⁻¹ * g * (x * h) ∈ H ↔ x⁻¹ * g * x ∈ H) := by
    intro x h hh
    have e : (x * h)⁻¹ * g * (x * h) = h⁻¹ * (x⁻¹ * g * x) * h := by simp [mul_assoc]
    rw [e]
    constructor
    · intro hm
      have := H.mul_mem (H.mul_mem hh hm) (H.inv_mem hh)
      simpa [mul_assoc] using this
    · intro hm
      exact H.mul_mem (H.mul_mem (H.inv_mem hh) hm) hh
  let t : Set (G ⧸ H) := {q | (q.out)⁻¹ * g * q.out ∈ H}
  have hmem : ∀ x : G, x⁻¹ * g * x ∈ H ↔ x ∈ QuotientGroup.mk ⁻¹' t := by
    intro x
    show _ ↔ ((QuotientGroup.mk x : G ⧸ H).out)⁻¹ * g * (QuotientGroup.mk x : G ⧸ H).out ∈ H
    obtain ⟨h, hh⟩ := QuotientGroup.mk_out_eq_mul H x
    rw [hh]
    exact (hconj x h h.2).symm
  have hcard : Nat.card {x : G // x⁻¹ * g * x ∈ H} = Nat.card H * Nat.card t := by
    rw [← Nat.card_prod]
    exact Nat.card_congr ((Equiv.subtypeEquivRight hmem).trans
      (QuotientGroup.preimageMkEquivSubgroupProdSet H t))
  refine ⟨Nat.card t, ?_⟩
  have hH : (Nat.card H : ℂ) ≠ 0 := by exact_mod_cast Nat.card_pos.ne'
  simp only [w780900, w376962, MonoidHom.one_apply, Units.val_one, dite_eq_ite]
  rw [Finset.sum_boole, ← Fintype.card_subtype, ← Nat.card_eq_fintype_card, hcard]
  push_cast
  rw [← mul_assoc, inv_mul_cancel₀ hH, one_mul]

end w920300
