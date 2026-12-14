module
public import P.M25666

@[expose] public section

namespace w387988

open UpperHalfPlane Matrix Real
open scoped MatrixGroups

theorem w518567 (w350212 : w039463) {p : ℕ} [Fact p.Prime] {ι : Type}
    [Finite ι] [MulAction SL(2, ℤ) ι] (f : ι → ℍ → ℂ) (M : ℕ)
    (hf : ∀ a, ∃ β : ℕ → ℂ, (∀ k, β k ∈ w012249 p) ∧ w899367 p M (f a) β)
    (hinv : ∀ (g : SL(2, ℤ)) a τ, f (g • a) (g • τ) = f a τ) (F : Subfield ℂ)
    (hF : ∀ x ∈ w012249 p, x ∈ F) (τ : ℍ) (hj : w949631 τ ∈ F) (a : ι) :
    ∃ P : Polynomial ℂ, P.Monic ∧ (∀ i, P.coeff i ∈ F) ∧ P.eval (f a τ) = 0 := by
  classical
  have := Fintype.ofFinite ι
  obtain ⟨H, hH⟩ := w350212 (w012249 p) ι p M f (Fact.out : p.Prime).pos hf hinv
  let φ : MvPolynomial (Option ι) ℂ →ₐ[ℂ] Polynomial ℂ :=
    MvPolynomial.aeval fun o => Option.elim o Polynomial.X fun b => if b = a then 1 else 0
  let Q := MvPolynomial.map (Polynomial.eval₂RingHom (w012249 p).subtype (w949631 τ)) H
  have hQ : φ Q = ∏ e ∈ Finset.univ.filter
      (fun e : Equiv.Perm ι => ∃ g : SL(2, ℤ), ∀ a, g • a = e a),
      (Polynomial.X - Polynomial.C (f (e a) τ)) := by
    rw [show Q = _ from (hH τ).symm, map_prod]
    refine Finset.prod_congr rfl fun e _ => ?_
    simp [φ, map_sub, map_sum, map_mul, MvPolynomial.aeval_X,
      Polynomial.algebraMap_eq]
  have hcoeff : ∀ m, Q.coeff m ∈ F := by
    intro m
    rw [MvPolynomial.coeff_map, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_eq_sum_range]
    exact F.sum_mem fun i _ => F.mul_mem (hF _ ((H.coeff m).coeff i).2) (F.pow_mem hj _)
  refine ⟨φ Q, ?_, ?_, ?_⟩
  · rw [hQ]
    exact Polynomial.monic_prod_of_monic _ _ fun e _ => Polynomial.monic_X_sub_C _
  · intro i
    have hmem : φ Q ∈ Polynomial.lifts F.subtype := by
      rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq]
      refine Subsemiring.sum_mem _ fun d _ => Subsemiring.mul_mem _ ?_ ?_
      · exact ⟨Polynomial.C ⟨_, hcoeff d⟩, by simp⟩
      · refine Subsemiring.prod_mem _ fun o _ => Subsemiring.pow_mem _ ?_ _
        cases o with
        | none => exact Polynomial.X_mem_lifts _
        | some b =>
          by_cases hb : b = a
          · simp only [Option.elim, hb, ite_true]; exact Subsemiring.one_mem _
          · simp only [Option.elim, hb, ite_false]; exact Subsemiring.zero_mem _
    obtain ⟨c, hc⟩ := (Polynomial.lifts_iff_coeff_lifts _).1 hmem i
    rw [← hc]
    exact c.2
  · rw [hQ, Polynomial.eval_prod]
    refine Finset.prod_eq_zero (i := 1) ?_ (by simp)
    simpa using ⟨1, fun b => one_smul _ b⟩

end w387988
