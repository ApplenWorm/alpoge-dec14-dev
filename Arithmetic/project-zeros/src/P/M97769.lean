module

public import P.M28268
public import P.M47320
public import P.M27881
public import P.M65867
public import P.M21443
public import P.M22305

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace w920300.w296662.w565755
open w920300.w296662 w357961 w357961.w075803 w903466 w357961.w560388
open w357961.w080701 (w702044 w617383 w234091 v663444 w630197 v873289 Core)

namespace w507401

theorem w514767 {Γ : Type} (a b : w354531) (Z : w131897 → Γ) : w205776 (a * b) Z = w205776 a (w205776 b Z) := by
  rfl

theorem w455801 {Γ : Type} (a : w354531) (Z : w131897 → Γ) : w205776 a⁻¹ (w205776 a Z) = Z := by
  rw [← w514767, inv_mul_cancel]
  rfl

end w507401

open w507401 in
theorem w559507 : w507401 := by
  intro w646408 p _ _ W _ D S U lam m hU hUI w112801 R h h' g v j w961853 hvu hj hg0 hgh w994600
  have key := w646408 w373451 p W D S U lam m hU hUI w112801 (Function.Embedding.refl ℕ) R.Ω _ R.X R.φ R.hφ R.Λ (h⁻¹ * h') g v j
    R.val w961853 hvu hj hg0 hgh (fun l hl => by rw [w514767, w994600 l hl, w455801])
  rw [← key, smul_smul, mul_inv_cancel_left]

end w920300.w296662.w565755
