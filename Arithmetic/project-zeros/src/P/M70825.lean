module

public import P.M82919
public import Mathlib.LinearAlgebra.Trace
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic

@[expose] public section

namespace w920300.w620515

noncomputable section

variable {G : Type*} [Group G]

def w001676 : Representation ℂ G (G → ℂ) where
  toFun x := LinearMap.funLeft ℂ ℂ (· * x)
  map_one' := LinearMap.ext fun f => funext fun g => by simp [LinearMap.funLeft_apply]
  map_mul' x y := LinearMap.ext fun f => funext fun g => by
    simp [LinearMap.funLeft_apply, Module.End.mul_apply, mul_assoc]

def w905217 (H : Subgroup G) : Submodule ℂ (G → ℂ) where
  carrier := {f | ∀ h ∈ H, ∀ g, f (h * g) = f g}
  add_mem' {a b} ha hb h hh g := by
    simp only [Pi.add_apply]
    rw [ha h hh g, hb h hh g]
  zero_mem' _ _ _ := rfl
  smul_mem' c f hf h hh g := by
    simp only [Pi.smul_apply]
    rw [hf h hh g]

variable {X : Type*} [AddCommGroup X] [Module ℂ X]

open Classical in
def w800957 (U : Submodule ℂ X) (f : X →ₗ[ℂ] X) : ℂ :=
  if h : ∀ x ∈ U, f x ∈ U then LinearMap.trace ℂ U (f.restrict h) else 0

def w898837 {M₀ : Type*} [Field M₀] [CharZero M₀] (K : IntermediateField ℚ M₀) (M : Type*)
    [Field M] [CharZero M] [Algebra M₀ M] : Subgroup Gal(M/ℚ) where
  carrier := {σ | ∀ x ∈ K, σ (algebraMap M₀ M x) = algebraMap M₀ M x}
  mul_mem' {a b} ha hb x hx := by
    change a (b (algebraMap M₀ M x)) = _
    rw [hb x hx, ha x hx]
  one_mem' _ _ := rfl
  inv_mem' {a} ha x hx := by
    change a.symm (algebraMap M₀ M x) = _
    conv_lhs => rw [← ha x hx]
    exact a.symm_apply_apply _


end

end w920300.w620515
