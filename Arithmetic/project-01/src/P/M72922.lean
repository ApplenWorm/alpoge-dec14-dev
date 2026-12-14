import Mathlib

namespace w341306.v191352
open MvPolynomial hiding funext
open Set
variable {R L : Type} [CommRing R] [Field L]
theorem v015178 {ι : Type} [Fintype ι] (S : Submodule R (ι → R)) (f : R →+* L) (h : ∀ W : Submodule L (ι → L), (∀ v ∈ S, f ∘ v ∈ W) → ⊤ ≤ W) : ∃ φ, f φ ≠ 0 ∧ ∀ v, φ • v ∈ S := by
  classical
  obtain ⟨κ, a, -, sp, li⟩ := exists_linearIndependent' L fun v : S => f ∘ v.1
  obtain ⟨e⟩ : Nonempty (ι ≃ κ) := ⟨(Pi.basisFun L ι).indexEquiv (Module.Basis.mk li (h _ fun v w573381 => sp.ge (Submodule.subset_span ⟨⟨v, w573381⟩, rfl⟩)))⟩
  let A : Matrix ι ι R := Matrix.of fun i => (a (e i)).1
  refine ⟨A.det, ?_, fun v => ?_⟩
  · rw [f.map_det]
    exact ((Matrix.isUnit_iff_isUnit_det _).1 (Matrix.linearIndependent_rows_iff_isUnit.1 (li.comp e e.injective))).ne_zero
  · rw [show A.det • v = Matrix.vecMul (Matrix.vecMul v A.adjugate) A by rw [Matrix.vecMul_vecMul, Matrix.adjugate_mul, Matrix.vecMul_smul, Matrix.vecMul_one], Matrix.vecMul_eq_sum]
    exact sum_mem fun i _ => S.smul_mem _ (a (e i)).2
variable {n m e : ℕ}
theorem v509008 {α : Fin n →₀ ℕ} : α ∈ Finset.finsuppAntidiag Finset.univ e ↔ α.degree = e := by simp [Finset.mem_finsuppAntidiag, Finsupp.degree_eq_sum]
theorem v804236 {Q : MvPolynomial (Fin n) R} (h : Q.IsHomogeneous m) : ∑ α : Finset.finsuppAntidiag (Finset.univ : Finset (Fin n)) e, monomial α.1 (Q.coeff α.1) = if m = e then Q else 0 := by
  rw [Finset.sum_coe_sort _ fun α => monomial α (Q.coeff α)]
  refine MvPolynomial.ext _ _ fun β => ?_
  simp only [coeff_sum, coeff_monomial, Finset.sum_ite_eq', v509008]
  split_ifs with a b b
  exacts [rfl, h.coeff_eq_zero fun c => b (c.symm.trans a), (h.coeff_eq_zero fun c => a (c.trans b)).symm, rfl]
theorem v122109 {U : Fin n → MvPolynomial (Fin n) R} (hU : ∀ j, (U j).IsHomogeneous m) (f : R →+* L) (h : ∀ i, X i ∈ (Ideal.span (range fun j => map f (U j))).radical) :
    ∃ φ, f φ ≠ 0 ∧ ∃ e, ∀ i, C φ * X i ^ e ∈ Ideal.span (range U) := by
  classical
  choose k hk using h
  obtain ⟨N, hN⟩ := Finite.exists_le k
  let T : (Finset.finsuppAntidiag (Finset.univ : Finset (Fin n)) (n * N + 1) → R) →ₗ[R] MvPolynomial (Fin n) R := ∑ α, (monomial α.1).comp (LinearMap.proj α)
  have hT : ∀ v, T v = ∑ α, monomial α.1 (v α) := fun v => LinearMap.sum_apply _ _ _
  obtain ⟨φ, w425015, hφ⟩ := v015178 (((Ideal.span (range U)).restrictScalars R).comap T) f (by
    intro W hW
    have w456038 : ∀ j (G : MvPolynomial (Fin n) L), (fun α => (G * map f (U j)).coeff α.1) ∈ W := fun j G => by
      induction G using MvPolynomial.induction_on' with
      | monomial β c =>
        have := W.smul_mem c (hW (fun α => (monomial β 1 * U j).coeff α.1) (by
          show T _ ∈ Ideal.span (range U)
          rw [hT, v804236 ((isHomogeneous_monomial 1 rfl).mul (hU j))]
          split_ifs
          exacts [Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨j, rfl⟩), zero_mem _]))
        convert this using 1
        funext α
        rw [Pi.smul_apply, Function.comp_apply, ← coeff_map, map_mul, map_monomial, map_one, smul_eq_mul, ← coeff_C_mul, ← mul_assoc, C_mul_monomial, mul_one]
      | add p q hp hq => simp only [add_mul, MvPolynomial.coeff_add]; exact add_mem hp hq
    rw [← (Pi.basisFun L _).span_eq, Submodule.span_le]
    rintro _ ⟨α, rfl⟩
    obtain ⟨i, -, hi⟩ := Finset.exists_lt_of_sum_lt (s := Finset.univ) (f := fun _ => N) (g := α.1) (by rw [← Finsupp.degree_eq_sum, v509008.1 α.2]; simp)
    obtain ⟨G, hG⟩ := Ideal.mem_span_range_iff_exists_fun.1 (Ideal.mul_mem_left _ (monomial (α.1 - Finsupp.single i (k i)) 1) (hk i))
    rw [X_pow_eq_monomial, monomial_mul_monomial, tsub_add_cancel_of_le (Finsupp.single_le_iff.2 ((hN i).trans hi.le)), mul_one] at hG
    have := W.sum_mem fun j (_ : j ∈ Finset.univ) => w456038 j (G j)
    rw [SetLike.mem_coe]
    convert this using 1
    funext β
    rw [Finset.sum_apply, ← coeff_sum, hG, coeff_monomial, Pi.basisFun_apply, Pi.single_apply]
    simp only [Subtype.ext_iff, eq_comm])
  refine ⟨φ, w425015, n * N + 1, fun i => ?_⟩
  have : T _ ∈ Ideal.span (range U) := hφ fun α => (X i ^ (n * N + 1) : MvPolynomial (Fin n) R).coeff α.1
  rwa [map_smul, hT, v804236 (isHomogeneous_X_pow i _), if_pos rfl, smul_eq_C_mul] at this
theorem elim [IsNoetherianRing R] {U : Fin n → MvPolynomial (Fin n) R} (hU : ∀ j, (U j).IsHomogeneous m) : ∃ (s N : ℕ) (φ : Fin s → R) (G : Fin s → Fin n → Fin n → MvPolynomial (Fin n) R),
    (∀ l i, ∑ j, G l i j * U j = C (φ l) * X i ^ N) ∧ ∀ (L : Type) [Field L] (f : R →+* L), (∀ i, X i ∈ (Ideal.span (range fun j => map f (U j))).radical) → ∃ l, f (φ l) ≠ 0 := by
  have up : ∀ {φ : R} {a b : ℕ}, a ≤ b → (∀ i, C φ * X i ^ a ∈ Ideal.span (range U)) → ∀ i, C φ * X i ^ b ∈ Ideal.span (range U) := fun l h i =>
    Ideal.mem_of_dvd _ (mul_dvd_mul_left _ (pow_dvd_pow _ l)) (h i)
  let I : Ideal R :=
    { carrier := {φ | ∃ e, ∀ i, C φ * X i ^ e ∈ Ideal.span (range U)}
      add_mem' := fun ⟨a, ha⟩ ⟨b, hb⟩ => ⟨a + b, fun i => by rw [map_add, add_mul]; exact add_mem (up (Nat.le_add_right a b) ha i) (up (Nat.le_add_left b a) hb i)⟩
      zero_mem' := ⟨0, fun i => by simp⟩
      smul_mem' := fun c _ ⟨a, ha⟩ => ⟨a, fun i => by rw [smul_eq_mul, map_mul, mul_assoc]; exact Ideal.mul_mem_left _ _ (ha i)⟩ }
  obtain ⟨s, φ, hφ⟩ := Submodule.fg_iff_exists_fin_generating_family.1 (IsNoetherian.noetherian I)
  choose k hk using fun l => hφ.le (Submodule.subset_span ⟨l, rfl⟩)
  obtain ⟨N, hN⟩ := Finite.exists_le k
  choose G hG using fun l i => Ideal.mem_span_range_iff_exists_fun.1 (up (hN l) (hk l) i)
  refine ⟨s, N, φ, G, hG, fun L _ f h => by_contra fun z => ?_⟩
  obtain ⟨ψ, w155750, hψ⟩ := v122109 hU f h
  exact w155750 ((Submodule.span_le (p := RingHom.ker f)).2 (range_subset_iff.2 fun l => not_not.1 (not_exists.1 z l)) (hφ.ge hψ))
theorem w570589 {F : MvPolynomial (Fin n) L} (h0 : (m : L) ≠ 0) (hF : F.IsHomogeneous m) (i : Fin n)
    (h : ∀ (k : Type) [Field k] (ψ : MvPolynomial (Fin n) L →+* k), ψ F = 0 → (∀ j, ψ (pderiv j F) = 0) → ψ (X i) = 0) : X i ∈ (Ideal.span (range fun j => pderiv j F)).radical := by
  rw [Ideal.radical_eq_sInf, Ideal.mem_sInf]
  rintro p ⟨le, hp⟩
  have a : ∀ j, pderiv j F ∈ p := fun j => le (Ideal.subset_span ⟨j, rfl⟩)
  have b : C (m : L) * F ∈ p := by
    rw [map_natCast, ← nsmul_eq_mul, ← hF.sum_X_mul_pderiv]
    exact sum_mem fun j _ => p.mul_mem_left _ (a j)
  exact Ideal.algebraMap_residueField_eq_zero.1 (h p.ResidueField _ (Ideal.algebraMap_residueField_eq_zero.2 ((p.unit_mul_mem_iff_mem (h0.isUnit.map C)).1 b))
    fun j => Ideal.algebraMap_residueField_eq_zero.2 (a j))
theorem ev {k : Type} [CommRing k] (ψ : MvPolynomial (Fin n) L →+* k) (Q : MvPolynomial (Fin n) L) : eval₂ (ψ.comp C) (ψ ∘ X) Q = ψ Q := by
  rw [← eval₂_comp_left, eval₂_eta]
end w341306.v191352
