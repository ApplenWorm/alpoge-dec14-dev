module

public import P.M70825
public import P.M05420

@[expose] public section

namespace w920300.w620515

noncomputable section

namespace w604901

def w099778 {G X : Type*} [Group G] [AddCommGroup X] [Module ℂ X] (ρ : Representation ℂ G X)
    (Y : Submodule ℂ X) (hY : ∀ g, ∀ x ∈ Y, ρ g x ∈ Y) : Representation ℂ G Y where
  toFun g := (ρ g).restrict (hY g)
  map_one' := LinearMap.ext fun x => Subtype.ext (by simp)
  map_mul' g h := LinearMap.ext fun x => Subtype.ext (by simp [Module.End.mul_apply])

def w468125 {G Y : Type*} [Group G] [AddCommGroup Y] [Module ℂ Y] (σ : Representation ℂ G Y)
    (U : Submodule ℂ Y) (hU : ∀ g, U ≤ U.comap (σ g)) : Representation ℂ G (Y ⧸ U) where
  toFun g := U.mapQ U (σ g) (hU g)
  map_one' := Submodule.linearMap_qext _ (LinearMap.ext fun x => by simp)
  map_mul' g h := Submodule.linearMap_qext _ (LinearMap.ext fun x => by
    simp [Module.End.mul_apply])

end w604901

open w604901

theorem w807072 {G : Type*} [Group G] [Fintype G] {X : Type} [AddCommGroup X]
    [Module ℂ X] [FiniteDimensional ℂ X] (ρ : Representation ℂ G X) (U Y : Submodule ℂ X)
    (hUY : U ≤ Y) (hU : ∀ g, ∀ x ∈ U, ρ g x ∈ U) (hY : ∀ g, ∀ x ∈ Y, ρ g x ∈ Y)
    (hinv : ∀ y ∈ Y, (∀ g, ρ g y = y) → y ∈ U) :
    ∃ (W : Type) (_ : AddCommGroup W) (_ : Module ℂ W) (_ : FiniteDimensional ℂ W)
      (ρ' : Representation ℂ G W),
      (∀ g, ρ'.character g = w800957 Y (ρ g) - w800957 U (ρ g)) ∧
        Module.finrank ℂ ρ'.invariants = 0 := by
  classical
  set σ := w099778 ρ Y hY with hσ
  set U' : Submodule ℂ Y := U.comap Y.subtype with hU'
  have w372342 : ∀ g, U' ≤ U'.comap (σ g) := fun g x hx => hU g x.1 hx
  refine ⟨Y ⧸ U', inferInstance, inferInstance, inferInstance, w468125 σ U' w372342, fun g => ?_, ?_⟩
  ·
    have w592256 := w238218 (σ g) U' (w372342 g)
    have w757708 : LinearMap.trace ℂ U ((ρ g).restrict (hU g)) =
        LinearMap.trace ℂ U' ((σ g).restrict (w372342 g)) := by
      rw [← LinearMap.trace_conj' ((σ g).restrict (w372342 g)) (Submodule.comapSubtypeEquivOfLe hUY)]
      congr 1
    rw [w800957, dif_pos (hY g), w800957, dif_pos (hU g), w757708]
    have w149527 : LinearMap.trace ℂ Y ((ρ g).restrict (hY g)) = LinearMap.trace ℂ Y (σ g) := rfl
    rw [w149527, w592256]
    simp only [Representation.character]
    ring_nf
    rfl
  ·
    rw [Submodule.finrank_eq_zero, eq_bot_iff]
    intro w hw
    rw [Submodule.mem_bot]
    have hw' : ∀ g, w468125 σ U' w372342 g w = w := ((w468125 σ U' w372342).mem_invariants w).1 hw
    obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective U' w
    have hc : (Fintype.card G : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    set v : X := (Fintype.card G : ℂ)⁻¹ • ∑ g, ρ g (y : X) with w573381
    have w482259 : v ∈ Y := Y.smul_mem _ (Y.sum_mem fun g _ => hY g _ y.2)
    have w660710 : ∀ h, ρ h v = v := fun h => by
      rw [w573381, map_smul, map_sum]
      congr 1
      simp only [← Module.End.mul_apply, ← map_mul]
      exact Equiv.sum_comp (Equiv.mulLeft h) (fun g => ρ g (y : X))
    have hvU : v ∈ U := hinv v w482259 w660710
    have w961853 : (Submodule.Quotient.mk (⟨v, w482259⟩ : Y) : Y ⧸ U') = 0 :=
      (Submodule.Quotient.mk_eq_zero U').2 hvU
    have w120694 : (⟨v, w482259⟩ : Y) = (Fintype.card G : ℂ)⁻¹ • ∑ g, σ g y := by
      apply Subtype.ext
      simp [w573381, σ, w099778, Submodule.coe_sum]
    have w062960 : ∀ g, (Submodule.Quotient.mk (σ g y) : Y ⧸ U') = Submodule.Quotient.mk y :=
      fun g => hw' g
    rw [w120694, ← Submodule.mkQ_apply, map_smul, map_sum] at w961853
    simp only [Submodule.mkQ_apply, w062960, Finset.sum_const, Finset.card_univ] at w961853
    rw [← Nat.cast_smul_eq_nsmul ℂ, smul_smul, inv_mul_cancel₀ hc, one_smul] at w961853
    exact w961853

end

end w920300.w620515
