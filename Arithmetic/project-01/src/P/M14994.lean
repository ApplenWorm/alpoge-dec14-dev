import P.M55674
import P.M15399
import P.M11873
import P.M86665
import P.M28078
import P.M10177
import P.M42234
set_option autoImplicit false
set_option linter.deprecated false

namespace w249175.P.w617209
open MvPolynomial hiding funext
open Filter w955610 E291425 Matrix w740347
noncomputable section
variable {K L τ : Type} [Field K] [Field L] [Algebra K L] {M : ℕ}

theorem v432864 [Fintype τ] {x : τ → L} {a : L} (h : ∀ O : ValuationSubring L, Over K O → O.valuation a ≤ w874281 O x) :
    ∃ (n : ℕ) (c : Fin n → MvPolynomial τ K), (∀ i, (c i).IsHomogeneous (n - i)) ∧ a ^ n + ∑ i, aeval x (c i) * a ^ i.1 = 0 := by
  obtain ⟨N, _, _, j, hj⟩ : ∃ (N : Type) (_ : Field N) (_ : Algebra K N) (j : Polynomial L →ₐ[K] N), Function.Injective j :=
    ⟨FractionRing (Polynomial L), _, _, IsScalarTower.toAlgHom K _ _, IsFractionRing.injective _ _⟩
  obtain ⟨p, m, e⟩ := (D.w466619 (j.comp (aeval fun i => Polynomial.C (x i) * Polynomial.X)).range (j (.C a * .X))).2 fun O o => by
    have := h (O.comap (j.toRingHom.comp Polynomial.C)) fun c => (congrArg (· ∈ O) (j.commutes c)).mpr (o _ (algebraMap_mem _ c))
    obtain ⟨l, t⟩ := w816080.w918058 (O.comap (j.toRingHom.comp Polynomial.C)) x
    rw [t, w307492.v888293] at this
    refine O.mem_of_valuation_le_one _ ((congrArg _ (map_mul j _ _)).trans_le ((map_mul _ _ _).trans_le ((mul_le_mul_left this _).trans ?_)))
    cases l with
    | none => simp
    | some l => exact ((map_mul _ _ _).symm.trans_le ((O.valuation_le_one_iff _).2 (o _ ⟨X l, by simp⟩)))
  choose c hc using fun i => (p.coeff i).2
  refine ⟨p.natDegree, fun i => homogeneousComponent _ (c i), fun i => homogeneousComponent_isHomogeneous _ _, ?_⟩
  have : (Polynomial.C a * .X) ^ p.natDegree + ∑ i : Fin p.natDegree, w761908.w617739 x (c i) * (.C a * .X) ^ i.1 = 0 := hj (by
    rw [Polynomial.eval₂_eq_sum_range, Finset.sum_range_succ, m.coeff_natDegree, map_one, one_mul, add_comm, Finset.sum_range] at e
    rw [map_zero, ← e, map_add, map_pow, map_sum]
    exact congrArg _ (Finset.sum_congr rfl fun i _ => by rw [map_mul, map_pow]; exact congrArg (· * _) (hc i)))
  have := congrArg (Polynomial.coeff · p.natDegree) this
  simp only [mul_pow, ← Polynomial.C_pow, Polynomial.coeff_add, Polynomial.finset_sum_coeff, ← mul_assoc, Polynomial.coeff_mul_X_pow',
    Fin.is_le', le_refl, if_true, Polynomial.coeff_mul_C, w761908.w156598, Nat.sub_self, Polynomial.coeff_C_zero, Polynomial.coeff_zero] at this
  exact this
theorem w136503 {k : Type} [Field k] [IsAlgClosed k] {I : Ideal (w387038 M k)} [I.IsPrime] (h : Hom I) (m : 1 ≤ M)
    (l : ∀ P ∈ I, P.IsHomogeneous 1 → P = 0) (r : ∀ P, (∀ z : _ → k, I ≤ w001567 k z → eval z P = 0) → P ∈ I) :
    ∃ κ : ℕ, 0 < κ ∧ Algebra.trdeg k (w387038 M k ⧸ I) = (κ + 1 : ℕ) := by
  have x0 : X 0 ∉ I := fun a => X_ne_zero _ (l _ a (isHomogeneous_X _ _))
  replace r : ∀ P, (∀ z : _ → k, z ≠ 0 ∧ I ≤ w001567 k z → eval z P = 0) → P ∈ I := fun P a => (Ideal.IsPrime.mem_or_mem ‹_› (r (P * X 0)
    fun z b => (eq_or_ne z 0).elim (fun e => by simp [e]) fun e => by rw [map_mul, a z ⟨e, b⟩, zero_mul])).resolve_right x0
  have e : v035323.w684590 {z | z ≠ 0 ∧ I ≤ w001567 k z} = I :=
    le_antisymm (fun P a => r P fun z b => v035323.w924401 a b) fun P a => v035323.w069638.2 fun z b c => w886707.w174310 h b.2 c a
  rw [← e]
  refine v035323.dim (fun _ a => a.1) fun ⟨T, t, u⟩ => ?_
  have n : Fin.last M ≠ 0 := fun z => by have := congrArg Fin.val z; simp at this; omega
  have g : ∀ y : Fin (M + 1) → k, (X (Fin.last M) - C (y (Fin.last M) / y 0) * X 0 : w387038 M k).IsHomogeneous 1 := fun y =>
    (isHomogeneous_X _ _).sub ((isHomogeneous_X _ 0).C_mul _)
  obtain ⟨y, -, v⟩ := Ideal.IsPrime.prod_mem_iff.1 ((Ideal.IsPrime.mem_or_mem ‹_› (r (X 0 * ∏ y ∈ t.toFinset,
    (X (Fin.last M) - C (y (Fin.last M) / y 0) * X 0)) fun z a => by
      obtain ⟨y, b, c, rfl⟩ := u z a
      rw [map_mul, map_prod, mul_eq_zero, or_iff_not_imp_left]
      exact fun s => Finset.prod_eq_zero (t.mem_toFinset.2 b) (by
        rw [v035323.w615984 (g y), map_sub, map_mul, eval_C, eval_X, eval_X, div_mul_cancel₀ _ fun w => s (by simp [w]), sub_self,
          mul_zero]))).resolve_left x0)
  simpa [n.symm] using congrArg (eval (Pi.single (Fin.last M) 1)) (l _ v (g y))

end
end w249175.P.w617209
