import P.M68923

noncomputable section

namespace w439130.v861911.w063824

open MvPolynomial

namespace w209464

variable {F τ : Type} [Field F]

theorem w776112 {Λ : Set τ} (s : v329938 F Λ) (z : τ → F) {q : ℕ} (y : Fin q → τ → F) (b : τ)
    (a : Fin s.N) (t : Fin q → F) :
    eval t (w563317 s z y b a) = s.v080867 a b z (fun l => ∑ j, t j * y j l) := by
  classical
  unfold w563317 v329938.v080867
  rw [← coe_aeval_eq_eval]
  change aeval t (aeval _ _) = _
  rw [← AlgHom.comp_apply, comp_aeval]
  refine congrArg (fun f => aeval f (s.σ (a, b))) (funext fun i => ?_)
  cases i with
  | inl l => simp
  | inr l =>
    by_cases h : l ∈ Λ
    · simp [h, div_eq_mul_inv, mul_comm]
    · simp [h, mul_comm]

theorem w645529 {ι : Type} [Fintype τ] (ρ : ι → MvPolynomial τ F) (z : τ → F) {q : ℕ} (y : Fin q → τ → F)
    (hy : ∀ j, v864413 ρ z (y j)) (t : Fin q → F) : v864413 ρ z (fun l => ∑ j, t j * y j l) := by
  intro i
  simp_rw [Finset.sum_mul, mul_assoc]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun j _ => ?_
  rw [← Finset.mul_sum, hy j i, mul_zero]

end w209464

open w209464 in
theorem w485137 : w209464 := by
  intro F ι τ _ _ _ Λ ρ s z q y hs hy b b' a
  have : Infinite F := Infinite.of_injective (Nat.cast : ℕ → F) Nat.cast_injective
  apply MvPolynomial.funext
  intro t
  simp only [map_mul, map_pow, eval_C, w776112]
  exact hs.glue _ (w645529 ρ z y hy t) a b b'

end w439130.v861911.w063824
