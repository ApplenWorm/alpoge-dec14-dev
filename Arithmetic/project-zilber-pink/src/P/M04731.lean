import P.M91164
import P.M24192

set_option autoImplicit false
noncomputable section
namespace w228282.w018871
open w810138 Matrix
variable {g r : ℕ}

theorem w419421 : ∀ (j : ℕ) (p : Fin j → w300491 (g + r)), (∀ i, p i ∈ w982834 g r) → w283160 j p ∈ w982834 (g * j) (r * j)
  | 0, _, _ => ⟨isSymm_zero, isSymm_zero, PosDef.of_dotProduct_mulVec_pos (Matrix.ext fun i => i.elim0)
      fun _ h => absurd (funext fun i => i.elim0) h⟩
  | j + 1, p, h => (LT.w605654.w505129 (w283160 j (Fin.init p)) (p (Fin.last j))).2 ⟨w419421 j _ fun _ => h _, h _⟩

theorem w700908 (w747348 : w971503) : w384032 := by
  intro g r j M
  refine ⟨?_, ?_⟩
  · induction j with
    | zero =>
      refine ⟨Fin.elim0, fun p h => ⟨w419421 _ p h, fun k => ?_⟩⟩
      have e : ∀ u v : Fin (g * 0 + r * 0) → ℂ, u ⬝ᵥ v = 0 := fun u v => Finset.sum_eq_zero fun i => i.elim0
      rw [Fin.prod_univ_zero, co, v956908, tsum_eq_single 0 fun n hn => absurd (funext fun i => i.elim0) hn]
      simp only [e, zero_div, add_zero, sub_zero, ex, mul_zero, Complex.exp_zero]
    | succ j ih =>
      obtain ⟨π, hπ⟩ := ih
      obtain ⟨π₁, π₂, h1, -⟩ := (w747348 g r).2 (g * j) (r * j) M
      refine ⟨fun i k => Fin.lastCases (π₂ k) (fun i => π i (π₁ k)) i, fun p h => ⟨w419421 _ p h, fun k => ?_⟩⟩
      obtain ⟨a1, a2⟩ := hπ (Fin.init p) fun _ => h _
      refine (h1 _ a1 _ (h _) k).trans ?_
      simp only [a2, Fin.prod_univ_castSucc, Fin.lastCases_last, Fin.lastCases_castSucc, Fin.init]
  · rintro _ h ⟨d, rfl⟩
    have d0 : 0 < d := Nat.pos_of_mul_pos_left h
    refine ⟨fun k => (k.1, fun i => ⟨k.2 i * d, Nat.mul_lt_mul_of_pos_right (k.2 i).2 d0⟩), fun T k => ?_⟩
    simp only [co, Nat.cast_mul, mul_div_mul_right _ _ (Nat.cast_ne_zero.2 d0.ne' : (d : ℚ) ≠ 0)]

end w228282.w018871
