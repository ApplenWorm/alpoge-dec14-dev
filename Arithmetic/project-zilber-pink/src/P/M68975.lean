import Mathlib
import P.M98769

namespace v648205

namespace w507089

namespace w413431

variable {A : Type*} [AddCommGroup A]

private lemma w318844 {G H : Type*} [AddCommGroup G] [AddCommGroup H]
    (f : G →+ H) : Nat.card G = Nat.card f.ker * Nat.card f.range := by
  rw [← AddSubgroup.index_ker, AddSubgroup.card_mul_index]

private lemma w199732 {G₀ G₁ G₂ : Type*} [AddCommGroup G₀] [AddCommGroup G₁]
    [AddCommGroup G₂] (f : G₀ →+ G₁) (g : G₁ →+ G₂) (h : Function.Exact f g) :
    g.ker = f.range := by
  ext y
  rw [AddMonoidHom.mem_ker, AddMonoidHom.mem_range, h y, Set.mem_range]

theorem w320791 {G₀ G₁ G₂ G₃ w915132 w695096 : Type*} [AddCommGroup G₀] [AddCommGroup G₁]
    [AddCommGroup G₂] [AddCommGroup G₃] [AddCommGroup w915132] [AddCommGroup w695096]
    [Finite G₀] [Finite G₁] [Finite G₂] [Finite G₃] [Finite w915132] [Finite w695096]
    (f₀ : G₀ →+ G₁) (f₁ : G₁ →+ G₂) (f₂ : G₂ →+ G₃) (f₃ : G₃ →+ w915132) (f₄ : w915132 →+ w695096)
    (f₅ : w695096 →+ G₀) (h₀ : Function.Exact f₀ f₁) (h₁ : Function.Exact f₁ f₂)
    (h₂ : Function.Exact f₂ f₃) (h₃ : Function.Exact f₃ f₄) (h₄ : Function.Exact f₄ f₅)
    (h₅ : Function.Exact f₅ f₀) :
    Nat.card G₀ * Nat.card G₂ * Nat.card w915132 = Nat.card G₁ * Nat.card G₃ * Nat.card w695096 := by
  rw [w318844 f₀, w318844 f₁,
    w318844 f₂, w318844 f₃,
    w318844 f₄, w318844 f₅,
    w199732 f₅ f₀ h₅, w199732 f₀ f₁ h₀,
    w199732 f₁ f₂ h₁, w199732 f₂ f₃ h₂,
    w199732 f₃ f₄ h₃, w199732 f₄ f₅ h₄]
  ring

theorem w903576 {G₀ G₁ G₂ : Type*} [AddCommGroup G₀] [AddCommGroup G₁] [AddCommGroup G₂]
    [Finite G₀] [Finite G₂] (f : G₀ →+ G₁) (g : G₁ →+ G₂) (h : Function.Exact f g) :
    Finite G₁ := by
  have : Finite f.range := Finite.of_surjective f.rangeRestrict f.rangeRestrict_surjective
  have h1 : Nat.card g.ker ≠ 0 := by
    rw [w199732 f g h]
    exact Nat.card_pos.ne'
  have h2 : Nat.card g.range ≠ 0 := Nat.card_pos.ne'
  apply Nat.finite_of_card_ne_zero
  rw [w318844 g]
  exact mul_ne_zero h1 h2

end w413431

end w507089

end v648205
