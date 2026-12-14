import Mathlib

set_option autoImplicit false
noncomputable section
namespace w341306.w618655.v601280
open MvPolynomial hiding funext
open Set
variable {R : Type} [CommRing R] {n m N : ℕ}
abbrev v593690 (n N : ℕ) := {α : Fin n →₀ ℕ // α.degree = N}
def v042171 (α : v593690 n N) (i : Fin n) : Fin (N + 1) := ⟨α.1 i, Nat.lt_succ_of_le ((Finsupp.le_degree i α.1).trans_eq α.2)⟩
theorem w912418 : Function.Injective (v042171 (n := n) (N := N)) := fun _ _ h => Subtype.ext (Finsupp.ext fun i => congrArg Fin.val (congrFun h i))
instance : Fintype (v593690 n N) := Fintype.ofInjective v042171 w912418
theorem v728609 : Fintype.card (v593690 n N) ≤ (N + 1) ^ n := (Fintype.card_le_of_injective _ w912418).trans_eq (by simp)
theorem w466488 {ι : Type} [Fintype ι] [DecidableEq ι] (f : R →+* ℂ) (A : Matrix ι ι R) {B : ℝ} {M : ℕ} (b : 1 ≤ B) (l : Fintype.card ι ≤ M) (h : ∀ i j, ‖f (A i j)‖ ≤ B) :
    ‖f A.det‖ ≤ M.factorial * B ^ M := by
  rw [f.map_det]
  refine (Matrix.det_le (abv := NormedField.toAbsoluteValue ℂ) (A := f.mapMatrix A) h).trans ?_
  rw [nsmul_eq_mul]
  exact mul_le_mul (Nat.cast_le.2 (Nat.factorial_le l)) (pow_le_pow_right₀ b l) (by positivity) (by positivity)
theorem v707840 {U : Fin n → MvPolynomial (Fin n) R} (hU : ∀ j, (U j).IsHomogeneous m) (l : m ≤ N) :
    ∃ (s : ℕ) (φ : Fin s → R) (G : Fin s → Fin n → Fin n → MvPolynomial (Fin n) R), (∀ l i, ∑ j, G l i j * U j = C (φ l) * X i ^ N) ∧
      (∀ l i j, (G l i j).IsHomogeneous (N - m)) ∧
      (∀ (L : Type) [Field L] (f : R →+* L) (K : ℕ), n * K < N → (∀ i, X i ^ K ∈ Ideal.span (range fun j => map f (U j))) → ∃ l, f (φ l) ≠ 0) ∧
      ∀ (f : R →+* ℂ) (B : ℝ) (M : ℕ), 1 ≤ B → (N + 1) ^ n ≤ M → (∀ j γ, ‖f ((U j).coeff γ)‖ ≤ B) →
        ∀ l, ‖f (φ l)‖ ≤ M.factorial * B ^ M ∧ ∀ i j β, ‖f ((G l i j).coeff β)‖ ≤ M * (M.factorial * B ^ M) := by
  classical
  let r : Fin n × v593690 n (N - m) → MvPolynomial (Fin n) R := fun k => monomial k.2.1 1 * U k.1
  have hr : ∀ k, (r k).IsHomogeneous N := fun k => by
    have := (isHomogeneous_monomial (1 : R) k.2.2).mul (hU k.1)
    rwa [Nat.sub_add_cancel l] at this
  let A : (v593690 n N → Fin n × v593690 n (N - m)) → Matrix (v593690 n N) (v593690 n N) R := fun l => Matrix.of fun a α => (r (l a)).coeff α.1
  let o : Fin n → v593690 n N := fun i => ⟨Finsupp.single i N, Finsupp.degree_single _ _⟩
  obtain ⟨s, ⟨e⟩⟩ : ∃ s, Nonempty (Fin s ≃ (v593690 n N → Fin n × v593690 n (N - m))) := ⟨_, ⟨(Fintype.equivFin _).symm⟩⟩
  refine ⟨s, fun l => (A (e l)).det, fun l i j => ∑ a, if (e l a).1 = j then monomial (e l a).2.1 ((A (e l)).adjugate (o i) a) else 0, fun l i => ?_, fun l i j => ?_,
    fun L _ f K hK h => ?_, fun f B M b hM h l => ?_⟩
  · refine Eq.trans (b := ∑ a, C ((A (e l)).adjugate (o i) a) * r (e l a)) ?_ ?_
    · simp only [Finset.sum_mul, ite_mul, zero_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.sum_ite_eq, if_pos (Finset.mem_univ _), ← mul_assoc, C_mul_monomial, mul_one]
    rw [X_pow_eq_monomial, C_mul_monomial, mul_one]
    refine MvPolynomial.ext _ _ fun α => ?_
    simp only [coeff_sum, coeff_C_mul, coeff_monomial]
    by_cases d : α.degree = N
    · have := congrFun (congrFun (Matrix.adjugate_mul (A (e l))) (o i)) ⟨α, d⟩
      rw [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, mul_ite, mul_one, mul_zero] at this
      exact this.trans (if_congr Subtype.ext_iff rfl rfl)
    · rw [if_neg fun q : Finsupp.single i N = α => d (by rw [← q]; exact (o i).2)]
      exact Finset.sum_eq_zero fun a _ => by rw [(hr _).coeff_eq_zero d, mul_zero]
  · refine IsHomogeneous.sum _ _ _ fun a _ => ?_
    split_ifs
    exacts [isHomogeneous_monomial _ (e l a).2.2, isHomogeneous_zero _ _ _]
  · let v : Fin n × v593690 n (N - m) → v593690 n N → L := fun k α => f ((r k).coeff α.1)
    have w456038 : ∀ j (G : MvPolynomial (Fin n) L), (fun α : v593690 n N => (G * map f (U j)).coeff α.1) ∈ Submodule.span L (range v) := fun j G => by
      induction G using MvPolynomial.induction_on' with
      | monomial β c =>
        by_cases d : β.degree = N - m
        · convert (Submodule.span L (range v)).smul_mem c (Submodule.subset_span ⟨(j, ⟨β, d⟩), rfl⟩) using 1
          funext α
          show _ = c * f ((monomial β 1 * U j).coeff α.1)
          rw [← coeff_map, map_mul, map_monomial, map_one, ← coeff_C_mul, ← mul_assoc, C_mul_monomial, mul_one]
        · convert (Submodule.span L (range v)).zero_mem using 1
          exact funext fun α => ((isHomogeneous_monomial c rfl).mul ((hU j).map f)).coeff_eq_zero fun q => d (Nat.eq_sub_of_add_eq (q.symm.trans α.2))
      | add p q hp hq => simp only [add_mul, MvPolynomial.coeff_add]; exact add_mem hp hq
    have top : ⊤ ≤ Submodule.span L (range v) := by
      rw [← (Pi.basisFun L _).span_eq, Submodule.span_le]
      rintro _ ⟨α, rfl⟩
      obtain ⟨i, -, hi⟩ := Finset.exists_lt_of_sum_lt (s := Finset.univ) (f := fun _ => K) (g := α.1) (by rw [← Finsupp.degree_eq_sum, α.2]; simpa using hK)
      obtain ⟨G, hG⟩ := Ideal.mem_span_range_iff_exists_fun.1 (Ideal.mul_mem_left _ (monomial (α.1 - Finsupp.single i K) 1) (h i))
      rw [X_pow_eq_monomial, monomial_mul_monomial, tsub_add_cancel_of_le (Finsupp.single_le_iff.2 hi.le), mul_one] at hG
      have := Submodule.sum_mem _ fun j (_ : j ∈ Finset.univ) => w456038 j (G j)
      rw [SetLike.mem_coe]
      convert this using 1
      funext β
      rw [Finset.sum_apply, ← coeff_sum, hG, coeff_monomial, Pi.basisFun_apply, Pi.single_apply]
      simp only [Subtype.ext_iff, eq_comm]
    obtain ⟨κ, a, -, sp, li⟩ := exists_linearIndependent' L v
    obtain ⟨q⟩ : Nonempty (v593690 n N ≃ κ) := ⟨(Pi.basisFun L _).indexEquiv (Module.Basis.mk li (top.trans sp.ge))⟩
    refine ⟨e.symm (a ∘ q), ?_⟩
    simp only [Equiv.apply_symm_apply]
    rw [f.map_det]
    exact ((Matrix.isUnit_iff_isUnit_det _).1 (Matrix.linearIndependent_rows_iff_isUnit.1 (li.comp q q.injective))).ne_zero
  · have w277002 : ‖f 0‖ ≤ B := by
      rw [map_zero, norm_zero]
      exact zero_le_one.trans b
    have w335936 := (v728609 (n := n) (N := N)).trans hM
    have hA : ∀ a α, ‖f (A (e l) a α)‖ ≤ B := fun a α => by
      show ‖f ((monomial _ 1 * U _).coeff _)‖ ≤ B
      rw [coeff_monomial_mul']
      split_ifs
      exacts [by rw [one_mul]; exact h _ _, w277002]
    have ad : ∀ a a', ‖f ((A (e l)).adjugate a a')‖ ≤ M.factorial * B ^ M := fun a a' => by
      rw [Matrix.adjugate_apply]
      refine w466488 f _ b w335936 fun x y => ?_
      rw [Matrix.updateRow_apply, Pi.single_apply]
      split_ifs
      exacts [by rwa [map_one, norm_one], w277002, hA x y]
    refine ⟨w466488 f _ b w335936 hA, fun i j β => ?_⟩
    have p : (0 : ℝ) ≤ M.factorial * B ^ M := by positivity
    simp only [coeff_sum, map_sum]
    refine (norm_sum_le _ _).trans ((Finset.sum_le_card_nsmul _ _ (M.factorial * B ^ M) fun a _ => ?_).trans ?_)
    · split_ifs
      · rw [coeff_monomial]
        split_ifs
        exacts [ad _ _, by rwa [map_zero, norm_zero]]
      · exact ((congrArg norm (map_zero f)).trans norm_zero).trans_le p
    · rw [nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.2 w335936) p
theorem w107538 {d : ℕ} {U : MvPolynomial (Fin n) R} (hU : U.IsHomogeneous d) (f : R →+* ℂ) {H : ℝ} (H0 : 0 ≤ H) (h : ∀ α, ‖f (U.coeff α)‖ ≤ H) (j : Fin n) (γ : Fin n →₀ ℕ) :
    ‖f ((pderiv j U).coeff γ)‖ ≤ d * H := by
  classical
  rw [coeff_pderiv, map_mul, norm_mul]
  by_cases c : (γ + Finsupp.single j 1).degree = d
  · have := (Finsupp.le_degree j _).trans_eq c
    rw [Finsupp.add_apply, Finsupp.single_eq_same] at this
    rw [← Nat.cast_succ, map_natCast, Complex.norm_natCast, mul_comm]
    exact mul_le_mul (Nat.cast_le.2 this) (h _) (norm_nonneg _) (Nat.cast_nonneg _)
  · rw [hU.coeff_eq_zero c, map_zero, norm_zero, zero_mul]
    positivity
theorem fin {σ d M c : ℕ} {H x : ℝ} (h1 : 1 ≤ H) (l : d ≤ σ) (hc : M + (M + 1) * M.factorial * σ ^ M ≤ c) {k : ℝ} (hk : k ≤ M + 1) (h : x ≤ k * (M.factorial * (d * H) ^ M)) :
    x ≤ c * H ^ c := by
  have H0 : 0 ≤ H := zero_le_one.trans h1
  calc x ≤ (M + 1) * (M.factorial * (σ * H) ^ M) := h.trans (by gcongr)
    _ = ((M + 1) * M.factorial * σ ^ M : ℕ) * H ^ M := by push_cast; ring
    _ ≤ _ := mul_le_mul (Nat.cast_le.2 (by omega)) (pow_le_pow_right₀ h1 (by omega)) (by positivity) (by positivity)
end w341306.w618655.v601280
