import P.M21856
import P.M69190
set_option autoImplicit false

noncomputable section
namespace w228282.w954241
open Matrix Complex w810138 w810138.w994896 w810138.w527224 w228282.w642562
variable {g M : ℕ}

theorem w014161 : @w317680 g = w150603 := by
  funext M τ c z
  rw [w317680, w151571, w150603, w204303, w734081]
  congr 1; ext n; congr 1
  simp [dotProduct, mulVec, w252276, w175595, sub_eq_add_neg, neg_div, div_eq_inv_mul]

theorem w058165 : w760297 := fun g M h4 h a b c d e => by
  rw [w014161]
  exact w636031 (.trans ⟨2, rfl⟩ h4) h a b c d fun i => by have := e i; simp only [Pi.add_apply, w175595]; omega

theorem w384616 : w642562.w078078 := fun g M h4 h Z c₀ c₁ => by
  obtain ⟨D, a⟩ := w561243 h4 h Z c₀ c₁
  obtain ⟨W, b⟩ := w905714 h4 h Z c₀ c₁
  unfold v974390 v720774
  rw [w014161]
  exact ⟨D, W, fun τ p q s z v t => ⟨a τ p q s z v 0 t, b τ p q s z v t⟩⟩

theorem w391699 : w564309 := fun g M h4 h => (w177334 h4 h).imp fun n H τ hτ k c₀ c₁ z u x v κ hζ => by
  unfold v974390
  rw [w014161]
  exact H τ hτ k (algebraMap k ℂ) c₀ c₁ z u x v κ ⟨_, hζ⟩ rfl

end w228282.w954241
