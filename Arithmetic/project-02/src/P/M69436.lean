module
public import P.M96793

@[expose] public section

namespace w387988.w607049

theorem w616305 {k : Type} [Field k] {r : ℕ} {ι : Type}
    {ρ : ι → MvPolynomial (Fin (r + 1)) k} (ω : w352902 ρ) {E : Type} [Field E] [Algebra k E]
    (z : Fin (r + 1) → E) {c : E} (hc : c ≠ 0) :
    ω.w733592 (c • z) ↔ ω.w733592 z := by
  have w713276 : ∀ b, (c • z) b ≠ 0 ↔ z b ≠ 0 := fun b => by simp [hc]
  have w502249 : ∀ b, (fun l => (c • z) l / (c • z) b) = fun l => z l / z b := fun b => by
    funext l
    exact mul_div_mul_left _ _ hc
  unfold w352902.w733592
  simp_rw [w713276, w502249]

end w387988.w607049
