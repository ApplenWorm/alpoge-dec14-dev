import Mathlib
set_option autoImplicit false

noncomputable section
namespace w675311.C.w792351
open MvPolynomial Set
variable {k R ι : Type} [Field k] [Field R] [Algebra k R] (x : ι → R)

theorem co (f : MvPolynomial ι k) (j : ℕ) : (aeval (fun i => Polynomial.monomial 1 (x i)) f).coeff j = aeval x (homogeneousComponent j f) := by
  induction f using MvPolynomial.induction_on' with
  | add p q a b => simp only [map_add, Polynomial.coeff_add, a, b]
  | monomial α c =>
    have e : aeval (fun i => Polynomial.monomial 1 (x i)) (monomial α c) = Polynomial.monomial α.degree (aeval x (monomial α c)) := by
      simp only [aeval_monomial, ← Polynomial.C_mul_X_pow_eq_monomial, Finsupp.prod, pow_one, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, map_mul, map_prod, map_pow,
        Polynomial.algebraMap_apply, mul_assoc]
      rfl
    rw [e, Polynomial.coeff_monomial, homogeneousComponent_of_mem (n := α.degree) (isHomogeneous_monomial c rfl), apply_ite (aeval x), map_zero]
    simp only [eq_comm]
variable {x} {L : Type} [Field L] [Algebra k L] [Algebra R L] [IsScalarTower k R L] {T : L}
theorem top (h : IntermediateField.adjoin k {w | ∃ i j, w = x i / x j} = ⊤) {l : ι} (n : x l ≠ 0) (w744651 : T ≠ 0) (t : IntermediateField.adjoin R {T} = ⊤) :
    IntermediateField.adjoin k (range fun i => algebraMap R L (x i) * T) = ⊤ := by
  have m := fun i => IntermediateField.subset_adjoin k (range fun i => algebraMap R L (x i) * T) (mem_range_self i)
  generalize IntermediateField.adjoin k (range fun i => algebraMap R L (x i) * T) = F at m ⊢
  have r : ∀ a, algebraMap R L a ∈ F := fun a => (IntermediateField.adjoin_le_iff (T := F.comap (IsScalarTower.toAlgHom k R L))).2 (by
    rintro _ ⟨i, j, rfl⟩
    have := div_mem (m i) (m j)
    rwa [mul_div_mul_right _ _ w744651, ← map_div₀] at this) (h.ge trivial)
  refine top_le_iff.1 fun a _ => (IntermediateField.adjoin_simple_le_iff (K := F.toSubfield.toIntermediateField r)).2 ?_ (t.ge trivial)
  have := div_mem (m l) (r (x l))
  rwa [mul_div_cancel_left₀ _ ((map_ne_zero _).2 n)] at this
theorem int [Finite ι] {l : ι} (n : x l ≠ 0) {s : ℕ} {σ : R} (h : ∀ (O : ValuationSubring R) l, (∀ c, algebraMap k R c ∈ O) → (∀ j, x j / x l ∈ O) → σ / x l ^ s ∈ O) :
    IsIntegral (Algebra.adjoin k (range fun i => algebraMap R L (x i) * T)) (algebraMap R L σ * T ^ s) := by
  have e := iInf_valuationSubring_superset (s := ((Algebra.adjoin k (range fun i => algebraMap R L (x i) * T)).toSubring : Set L))
  rw [Subring.closure_eq] at e
  refine e.le (Subring.mem_iInf.2 fun ⟨V, v⟩ => ?_)
  have : Nonempty ι := ⟨l⟩
  obtain ⟨a, m⟩ := Finite.exists_max fun j => V.valuation (algebraMap R L (x j))
  have p := (zero_lt_iff.2 (by simpa using n)).trans_le (m l)
  have q : algebraMap R L (σ / x a ^ s) ∈ V := h (V.comap (algebraMap R L)) a (fun c => v ((IsScalarTower.algebraMap_apply k R L c) ▸ Subalgebra.algebraMap_mem _ c)) fun j =>
    (V.valuation_le_one_iff _).1 (by rw [map_div₀, map_div₀]; exact (div_le_one₀ p).2 (m j))
  have := mul_mem q (pow_mem (show _ ∈ V from v (Algebra.subset_adjoin (mem_range_self a))) s)
  rwa [map_div₀, map_pow, mul_pow, ← mul_assoc, div_mul_cancel₀ _ (pow_ne_zero s ((map_ne_zero _).1 p.ne'))] at this
theorem v439092 (x : ι → R) : ∃ j : Polynomial R →ₐ[k] RatFunc R, Function.Injective j ∧ (∀ m a, j (Polynomial.monomial m a) = algebraMap R (RatFunc R) a * RatFunc.X ^ m) ∧
    ∀ f : MvPolynomial ι k, aeval (fun i => algebraMap R (RatFunc R) (x i) * RatFunc.X) f = j (aeval (fun i => Polynomial.monomial 1 (x i)) f) := by
  have w874362 : ∀ m a, IsScalarTower.toAlgHom k _ (RatFunc R) (Polynomial.monomial m a) = algebraMap R (RatFunc R) a * RatFunc.X ^ m := fun m a => RatFunc.algebraMap_monomial m a
  exact ⟨_, IsFractionRing.injective _ _, w874362, fun f => by simp only [comp_aeval_apply, w874362, pow_one]⟩
theorem v665726 (f : MvPolynomial ι k) : aeval (fun i => algebraMap R (RatFunc R) (x i) * RatFunc.X) f = 0 ↔ ∀ m, aeval x (homogeneousComponent m f) = 0 := by
  obtain ⟨j, i, -, ev⟩ := v439092 (k := k) x
  simp only [ev, map_eq_zero_iff _ i, Polynomial.ext_iff, co, Polynomial.coeff_zero]
theorem v105279 {κ : Type} {H : κ → MvPolynomial ι k} {e s : ℕ} {σ : R} {l : ι} (he : X l ^ e ∈ Ideal.span (range H)) (h : ∀ a, aeval (fun i => algebraMap R (RatFunc R) (x i) * RatFunc.X) (H a) *
    (algebraMap R (RatFunc R) σ * RatFunc.X ^ s) ∈ Algebra.adjoin k (range fun i => algebraMap R (RatFunc R) (x i) * RatFunc.X)) :
    ∃ f : MvPolynomial ι k, f.IsHomogeneous (e + s) ∧ aeval x f = x l ^ e * σ := by
  obtain ⟨j, i, w874362, ev⟩ := v439092 (k := k) x
  have u : ∀ f ∈ Ideal.span (range H), aeval (fun i => algebraMap R (RatFunc R) (x i) * RatFunc.X) f * (algebraMap R (RatFunc R) σ * RatFunc.X ^ s) ∈
      Algebra.adjoin k (range fun i => algebraMap R (RatFunc R) (x i) * RatFunc.X) := fun f m => by
    induction m using Submodule.span_induction with
    | mem f m => exact m.elim fun a q => q ▸ h a
    | zero => rw [map_zero, zero_mul]; exact zero_mem _
    | add a b _ _ p q => rw [map_add, add_mul]; exact add_mem p q
    | smul a b _ p => rw [smul_eq_mul, map_mul, mul_assoc]; exact mul_mem ((Algebra.adjoin_range_eq_range_aeval k _).ge ⟨a, rfl⟩) p
  obtain ⟨g, q⟩ := (Algebra.adjoin_range_eq_range_aeval k _).le (u _ he)
  refine ⟨_, homogeneousComponent_isHomogeneous (e + s) g, ?_⟩
  rw [← co, i ((ev g).symm.trans (q.trans (Eq.trans ?_ (w874362 (e + s) (x l ^ e * σ)).symm))), Polynomial.coeff_monomial_same]
  rw [map_pow, aeval_X, map_mul, map_pow]
  ring
end w675311.C.w792351
