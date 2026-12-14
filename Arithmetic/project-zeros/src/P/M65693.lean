module

public import P.M41277
public import Mathlib.Algebra.Field.GeomSum

@[expose] public section

namespace w920300

open scoped Classical

open Module


theorem w006355 : w986403 := by
  intro G _ _ H ψ g
  set n := orderOf ψ with hn
  have hfin : ψ ^ Fintype.card H = 1 := MonoidHom.ext fun h => by
    rw [MonoidHom.pow_apply, ← map_pow, pow_card_eq_one, map_one, MonoidHom.one_apply]
  have hnpos : 0 < n :=
    orderOf_pos_iff.mpr (isOfFinOrder_iff_pow_eq_one.mpr ⟨_, Fintype.card_pos, hfin⟩)
  have w107972 : ∀ (j : ℕ) (h : H), ((ψ ^ j) h : ℂ) = (ψ h : ℂ) ^ j := fun j h => by
    rw [MonoidHom.pow_apply, Units.val_pow_eq_pow_val]
  have w462571 : ∀ h : H, (ψ h : ℂ) ^ n = 1 := fun h => by
    rw [← w107972, hn, pow_orderOf_eq_one, MonoidHom.one_apply, Units.val_one]
  have w969259 : ∀ h : H,
      ∑ j ∈ Finset.range n, (ψ h : ℂ) ^ j = if ψ h = 1 then (n : ℂ) else 0 := by
    intro h
    split_ifs with h1
    · simp [h1]
    · have w713276 : (ψ h : ℂ) ≠ 1 := fun e => h1 (Units.ext e)
      rw [geom_sum_eq w713276, w462571 h, sub_self, zero_div]
  have w118788 : ∀ χ : H →* ℂˣ,
      ∑ h : H, (χ h : ℂ) = if χ = 1 then (Nat.card H : ℂ) else 0 := by
    intro χ
    split_ifs with h1
    · subst h1
      simp [Nat.card_eq_fintype_card]
    · have w713276 : (Units.coeHom ℂ).comp χ ≠ 1 := by
        intro h
        apply h1
        ext a
        have := congrArg (fun f => f a) h
        simpa using this
      simpa using sum_hom_units_eq_zero ((Units.coeHom ℂ).comp χ) w713276
  have w441061 : Nat.card ψ.ker = (Finset.univ.filter fun h : H => ψ h = 1).card := by
    rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
    exact Nat.card_congr (Equiv.subtypeEquivRight fun h => MonoidHom.mem_ker)
  have w725415 : (n : ℂ) * Nat.card ψ.ker = Nat.card H := by
    have e1 : ∑ h : H, ∑ j ∈ Finset.range n, (ψ h : ℂ) ^ j = n * Nat.card ψ.ker := by
      simp_rw [w969259]
      rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul,
        mul_comm, w441061]
    have e2 : ∑ h : H, ∑ j ∈ Finset.range n, (ψ h : ℂ) ^ j = Nat.card H := by
      rw [Finset.sum_comm]
      simp_rw [← w107972, w118788]
      rw [Finset.sum_eq_single 0]
      · simp
      · intro j hj hj0
        rw [if_neg]
        exact pow_ne_one_of_lt_orderOf hj0 (Finset.mem_range.mp hj)
      · intro h0
        exact absurd (Finset.mem_range.mpr hnpos) h0
    rw [← e1, e2]
  have hK : Nat.card (ψ.ker.map H.subtype) = Nat.card ψ.ker :=
    Subgroup.card_map_of_injective H.subtype_injective
  have w511185 : ∀ y : G, y ∈ ψ.ker.map H.subtype ↔ ∃ hy : y ∈ H, ψ ⟨y, hy⟩ = 1 := by
    intro y
    simp [Subgroup.mem_map, MonoidHom.mem_ker]
  have w143865 : (n : ℂ) ≠ 0 := by exact_mod_cast hnpos.ne'
  have w532320 : (Nat.card ψ.ker : ℂ) ≠ 0 := by exact_mod_cast Nat.card_pos.ne'
  have w443008 : ∀ x : G, (∑ j ∈ Finset.range n,
      if hy : x⁻¹ * g * x ∈ H then ((ψ ^ j) ⟨x⁻¹ * g * x, hy⟩ : ℂ) else 0) =
      n * if x⁻¹ * g * x ∈ ψ.ker.map H.subtype then 1 else 0 := by
    intro x
    by_cases hy : x⁻¹ * g * x ∈ H
    · simp only [dif_pos hy, w107972, w969259]
      by_cases h1 : ψ ⟨x⁻¹ * g * x, hy⟩ = 1
      · rw [if_pos h1, if_pos ((w511185 _).mpr ⟨hy, h1⟩), mul_one]
      · rw [if_neg h1, if_neg (fun hm => h1 (by
          obtain ⟨hy', h'⟩ := (w511185 _).mp hm
          exact h')), mul_zero]
    · rw [if_neg (fun hm => hy ((w511185 _).mp hm).1), mul_zero]
      exact Finset.sum_eq_zero fun j _ => dif_neg hy
  simp only [w780900, w376962, MonoidHom.one_apply, Units.val_one, dite_eq_ite]
  rw [← Finset.mul_sum, Finset.sum_comm]
  simp_rw [w443008]
  rw [← Finset.mul_sum, hK, ← w725415, mul_inv, mul_comm (n : ℂ)⁻¹, mul_assoc,
    inv_mul_cancel_left₀ w143865]

end w920300
