module

public import P.M41277
public import Mathlib.GroupTheory.FiniteAbelian.Duality
public import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
public import Mathlib.Analysis.Complex.Polynomial.Basic

@[expose] public section

namespace w920300

open scoped Classical IsMulCommutative

open Module

namespace w542880

variable {H : Type*} [Group H] [IsMulCommutative H] [Finite H]

theorem w498246 : HasEnoughRootsOfUnity ℂ (Monoid.exponent H) := by
  haveI : NeZero ((Monoid.exponent H : ℕ) : ℂ) :=
    ⟨Nat.cast_ne_zero.mpr Monoid.exponent_ne_zero_of_finite⟩
  infer_instance

theorem w210180 : Nat.card (H →* ℂˣ) = Nat.card H := by
  haveI := w498246 (H := H)
  exact CommGroup.card_monoidHom_of_hasEnoughRootsOfUnity H ℂ

theorem w828331 : Finite (H →* ℂˣ) := by
  apply Nat.finite_of_card_ne_zero
  rw [w210180]
  exact Nat.card_pos.ne'

theorem v726842 (ψ : H →* ℂˣ) (h : H) : ‖(ψ h : ℂ)‖ = 1 := by
  have w462571 : (ψ h : ℂ) ^ Nat.card H = 1 := by
    rw [← Units.val_pow_eq_pow_val, ← map_pow, pow_card_eq_one', map_one, Units.val_one]
  exact Complex.norm_eq_one_of_pow_eq_one w462571 Nat.card_pos.ne'

theorem w583053 (ψ : H →* ℂˣ) (a b : H) :
    starRingEnd ℂ (ψ a : ℂ) * ψ b = (ψ (a⁻¹ * b) : ℂ) := by
  rw [← Complex.inv_eq_conj (v726842 ψ a), map_mul, Units.val_mul, map_inv,
    Units.val_inv_eq_inv_val]

theorem v964026 (k : H) :
    ∑ᶠ ψ : H →* ℂˣ, (ψ k : ℂ) = if k = 1 then (Nat.card H : ℂ) else 0 := by
  haveI := w498246 (H := H)
  haveI := w828331 (H := H)
  letI := Fintype.ofFinite (H →* ℂˣ)
  rw [finsum_eq_sum_of_fintype]
  split_ifs with hk
  · subst hk
    simp only [map_one, Units.val_one, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      mul_one]
    rw [← Nat.card_eq_fintype_card, w210180]
  · obtain ⟨φ, hφ⟩ := CommGroup.exists_apply_ne_one_of_hasEnoughRootsOfUnity H ℂ hk
    have hs : ∑ ψ : H →* ℂˣ, (ψ k : ℂ) = (φ k : ℂ) * ∑ ψ : H →* ℂˣ, (ψ k : ℂ) := by
      rw [Finset.mul_sum]
      exact (Fintype.sum_equiv (Equiv.mulLeft φ) _ _ fun ψ => by simp).symm
    have h1 : (φ k : ℂ) ≠ 1 := fun h => hφ (Units.ext h)
    have h2 : (1 - (φ k : ℂ)) * ∑ ψ : H →* ℂˣ, (ψ k : ℂ) = 0 := by
      rw [sub_mul, one_mul, ← hs, sub_self]
    exact (mul_eq_zero.mp h2).resolve_left (sub_ne_zero.mpr h1.symm)

theorem w775305 (s h : H) :
    ∑ᶠ ψ : H →* ℂˣ, starRingEnd ℂ (ψ s : ℂ) * ψ h =
      if h = s then (Nat.card H : ℂ) else 0 := by
  simp_rw [w583053]
  rw [v964026]
  exact if_congr (inv_mul_eq_one.trans eq_comm) rfl rfl

end w542880

theorem w625770 {G : Type*} [Group G] [Fintype G] (σ g : G) :
    ((Finset.univ.filter fun x : G => x⁻¹ * g * x = σ).card : ℂ) =
      if IsConj σ g then (Nat.card (Subgroup.centralizer {σ}) : ℂ) else 0 := by
  split_ifs with hc
  · obtain ⟨c, rfl⟩ := isConj_iff.mp hc
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    congr 1
    refine Finset.card_nbij' (fun x => c⁻¹ * x) (fun y => c * y) ?_ ?_ ?_ ?_
    · intro x hx
      simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq] at hx ⊢
      rw [Subgroup.mem_centralizer_singleton_iff]
      calc c⁻¹ * x * σ = c⁻¹ * x * (x⁻¹ * (c * σ * c⁻¹) * x) := by rw [hx]
        _ = σ * (c⁻¹ * x) := by group
    · intro y hy
      simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq] at hy ⊢
      rw [Subgroup.mem_centralizer_singleton_iff] at hy
      calc (c * y)⁻¹ * (c * σ * c⁻¹) * (c * y) = y⁻¹ * (σ * y) := by group
        _ = σ := by rw [← hy]; group
    · intro x _
      simp only [mul_inv_cancel_left]
    · intro y _
      simp only [inv_mul_cancel_left]
  · rw [Nat.cast_eq_zero, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro x _ hx
    exact hc (isConj_iff.mpr ⟨x, by rw [← hx]; group⟩)

theorem w305324 : w052810 := by
  intro G _ _ σ g
  haveI : Finite (Subgroup.zpowers σ →* ℂˣ) := w542880.w828331
  letI : Fintype (Subgroup.zpowers σ →* ℂˣ) := Fintype.ofFinite _
  have hn : (Nat.card (Subgroup.zpowers σ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  have key : ∀ x : G, ∑ ψ : Subgroup.zpowers σ →* ℂˣ,
      starRingEnd ℂ (ψ ⟨σ, Subgroup.mem_zpowers σ⟩ : ℂ) *
        (if hx : x⁻¹ * g * x ∈ Subgroup.zpowers σ then (ψ ⟨x⁻¹ * g * x, hx⟩ : ℂ) else 0) =
      if x⁻¹ * g * x = σ then (Nat.card (Subgroup.zpowers σ) : ℂ) else 0 := by
    intro x
    by_cases hx : x⁻¹ * g * x ∈ Subgroup.zpowers σ
    · simp only [dif_pos hx]
      have ho := w542880.w775305 (H := Subgroup.zpowers σ) ⟨σ, Subgroup.mem_zpowers σ⟩
        ⟨x⁻¹ * g * x, hx⟩
      rw [← finsum_eq_sum_of_fintype, ho]
      split_ifs with h1 h2 h2
      · rfl
      · exact absurd (congrArg Subtype.val h1) h2
      · exact absurd (Subtype.ext h2) h1
      · rfl
    · simp only [dif_neg hx, mul_zero, Finset.sum_const_zero]
      rw [if_neg]
      intro h
      exact hx (h ▸ Subgroup.mem_zpowers σ)
  rw [finsum_eq_sum_of_fintype]
  simp only [w780900, w376962]
  simp_rw [Finset.mul_sum, mul_left_comm (starRingEnd ℂ _) ((Nat.card _ : ℂ)⁻¹)]
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum, key]
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul,
    mul_left_comm, inv_mul_cancel₀ hn, mul_one, w625770]

end w920300
