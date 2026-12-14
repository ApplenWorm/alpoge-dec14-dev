module
public import P.M48645
import P.M59150
import P.M13905

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w357961
open w903466 v767560
namespace w904492
variable {K : Type} [Field K] {M : w322504.{0} K}

theorem w889322.v813164.w091628 {a : w889322 M} (h : a.v813164) : a.w002886.v795985 := w151658.w091628 h
theorem w889322.v795985.mul {a : w889322 M} (h : a.v795985) : a.v813164 := fun α β e => by
  by_cases w713276 : (α, β) = 0
  · simp [(Prod.mk_eq_zero.1 w713276).1, (Prod.mk_eq_zero.1 w713276).2,
      show w271316 (0 : K) 0 e = 0 by ext; simp [w271316]]
  · exact v747052.Sub.w122697.2 (h α β e w713276).ge
theorem w889322.v813164.v479243 {a a' : w889322 M} (h : a.v813164) (h' : a'.v813164) : w889322.v813164 fun e => a e ⊔ a' e :=
  fun α β e => (v747052.Sub.v732127 _ _ _).trans_le (sup_le_sup (h α β e) (h' α β e))
theorem w889322.v795985.v467638 {a a' : w889322 M} (h : a.v795985) (h' : a'.v795985) : w889322.v795985 fun e => a e ⊓ a' e :=
  fun α β e w713276 => by
    rw [v747052.Sub.v584414, h α β e w713276, h' α β e w713276]
theorem w889322.w878201 (S : M.Sub Unit) : w889322.v795985 fun e => w264436 fun _ : Fin e => S :=
  w151658.w878201 S
theorem w889322.v813164.w954380 {N : w322504.{0} K} (d : w322504.w976979 M N) {a : w889322 M} (h : a.v813164) :
    w889322.v813164 fun e => d.w779923 (Fin e) (a e) :=
  fun α β e => (d.map_le _ _).trans ((d.w779923 _).mono (h α β e))
theorem w889322.v795985.hom {N : w322504.{0} K} (φ : M.tov747052.Hom N.tov747052) {a : w889322 M} (h : a.v795985) :
    w889322.v795985 (M := N) fun e => φ.app (Fin e) (a e) := fun α β e w713276 =>
  (φ.w884161 _ _).symm.trans (congrArg _ (h α β e w713276))
theorem w889322.v795985.w091073 (γ : GL (Fin 2) K) {a : w889322 M} (h : a.v795985) :
    w889322.v795985 fun e => (a e).map (w741098 (γ : Matrix (Fin 2) (Fin 2) K) e) :=
  w151658.w696362 γ h
theorem w889322.v795985.pull (Λ : w143928 K) {a : w889322 M} (h : a.v795985) : (a.pull Λ.q).v795985 :=
  w042289.w549745 Λ h

@[ext] structure w657597 (M : w322504.{0} K) where
  b : w889322 M
  sat : b.v795985

namespace w657597
instance : PartialOrder (w657597 M) := PartialOrder.lift w657597.b fun _ _ => w657597.ext
theorem v186788 {𝔟 w359321 : w657597 M} : 𝔟 ≤ w359321 ↔ ∀ e, 𝔟.b e ≤ w359321.b e := Iff.rfl
def const (S : M.Sub Unit) : w657597 M := ⟨_, w889322.w878201 S⟩
def v467638 (𝔟 w359321 : w657597 M) : w657597 M := ⟨_, 𝔟.sat.v467638 w359321.sat⟩
def gen (a : w889322 M) (h : a.v813164) : w657597 M := ⟨_, h.w091628⟩
def v769418 (𝔟 w359321 : w657597 M) : w657597 M := gen _ (𝔟.sat.mul.v479243 w359321.sat.mul)
def pull (Λ : w143928 K) (𝔟 : w657597 M) : w657597 M := ⟨_, 𝔟.sat.pull Λ⟩
def hom {N : w322504.{0} K} (φ : M.tov747052.Hom N.tov747052) (𝔟 : w657597 M) : w657597 N := ⟨_, 𝔟.sat.hom φ⟩
def w091073 (γ : GL (Fin 2) K) (𝔟 : w657597 M) : w657597 M := ⟨_, 𝔟.sat.w091073 γ⟩
def w954380 {N : w322504.{0} K} (d : w322504.w976979 M N) (𝔟 : w657597 M) : w657597 N := gen _ (𝔟.sat.mul.w954380 d)

variable (𝔟 w359321 : w657597 M)
def v892529 (p : K × K) : M.Sub Unit := ⨆ e, (𝔟.b e).map (w781849 p e)
def v857391 : ℝ := ⨆ e, (w322504.w553964 (𝔟.b (e + 1)) - w322504.w553964 (𝔟.b e))
def w015542 : Prop := BddAbove (Set.range fun e : ℕ => e * 𝔟.v857391 - w322504.w553964 (𝔟.b e))
def v201174 : ℝ := ⨆ e : ℕ, (e * 𝔟.v857391 - w322504.w553964 (𝔟.b e))
def w324956 (g : Matrix (Fin 2) (Fin 2) K) (q : ℕ) : M.Sub (Fin q) :=
  ⨆ e, ((𝔟.b e).v663963 (w741098 g e)).map (trunc K q e)

end w657597
end w904492
end w357961
