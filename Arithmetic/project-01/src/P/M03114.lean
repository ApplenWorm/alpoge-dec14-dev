import Mathlib

noncomputable section

open MvPolynomial

namespace w341306.w776185.w029086

variable {n : ℕ}

theorem comp {f : MvPolynomial (Fin n) ℂ} {e : ℕ} (h : f.IsHomogeneous e) (m : ℕ) (c : MvPolynomial (Fin n) ℂ) :
    homogeneousComponent (m + e) (c * f) = homogeneousComponent m c * f := by
  induction c using MvPolynomial.induction_on' with
  | monomial u a =>
    have k : (monomial u a : MvPolynomial (Fin n) ℂ).IsHomogeneous u.degree := isHomogeneous_monomial a rfl
    rw [homogeneousComponent_of_mem (k.mul h), homogeneousComponent_of_mem k]
    by_cases q : m = u.degree
    · simp [q]
    · simp [q]
  | add p q hp hq => rw [add_mul, map_add, map_add, hp, hq, add_mul]

theorem w641148 {J : Ideal (MvPolynomial (Fin n) ℂ)} {N : Fin n → ℕ} (h : ∀ i, (X i : MvPolynomial (Fin n) ℂ) ^ N i ∈ J) {M : ℕ} (l : ∑ i, N i < M) {p : MvPolynomial (Fin n) ℂ}
    (hp : p.IsHomogeneous M) : p ∈ J := by
  rw [p.as_sum]
  refine J.sum_mem fun α m => ?_
  have e := hp (mem_support_iff.1 m)
  rw [Finsupp.weight_eq_sum] at e
  simp only [Pi.one_apply, smul_eq_mul, mul_one] at e
  obtain ⟨i, -, hi⟩ := Finset.exists_lt_of_sum_lt (l.trans_eq e.symm)
  have := J.mul_mem_left (monomial (α - Finsupp.single i (N i)) (p.coeff α)) (h i)
  rwa [X_pow_eq_monomial, monomial_mul, mul_one, tsub_add_cancel_of_le (Finsupp.single_le_iff.2 hi.le)] at this

theorem fin {f z : Fin n → MvPolynomial (Fin n) ℂ} {e : ℕ} (hf : ∀ i, (f i).IsHomogeneous e) (hz : ∀ i, (z i).IsHomogeneous e)
    (h : ∀ i, ∃ N : ℕ, (X i : MvPolynomial (Fin n) ℂ) ^ N ∈ Ideal.span (Set.range f)) :
    {t : ℂ | ¬ ∀ x : Fin n → ℂ, (∀ i, eval x (f i + t • z i) = 0) → x = 0}.Finite := by
  choose N hN using h
  let V := homogeneousSubmodule (Fin n) ℂ (∑ i, N i + 1 + e)
  have : FiniteDimensional ℂ V := Submodule.finiteDimensional_of_le (S₂ := restrictTotalDegree (Fin n) ℂ (∑ i, N i + 1 + e))
    fun p m => (mem_restrictTotalDegree _ _ _).2 (IsHomogeneous.totalDegree_le m)
  let Γ : Submodule ℂ (V × V) :=
    { carrier := {q | ∀ (t : ℂ) x, (∀ i, eval x (f i + t • z i) = 0) → eval x (q.1 + t • q.2).1 = 0}
      add_mem' := fun {a b} p q t x m => by
        rw [Prod.fst_add, Prod.snd_add, smul_add, add_add_add_comm, Submodule.coe_add, map_add, p t x m, q t x m, add_zero]
      zero_mem' := fun t x _ => by simp
      smul_mem' := fun c a p t x m => by
        rw [Prod.smul_fst, Prod.smul_snd, smul_comm t, ← smul_add, Submodule.coe_smul, smul_eval, p t x m, mul_zero] }
  obtain ⟨S, hS⟩ := (LinearMap.fst ℂ V V ∘ₗ Γ.subtype).exists_rightInverse_of_surjective (LinearMap.range_eq_top.2 fun p => by
    obtain ⟨c, hc⟩ := Ideal.mem_span_range_iff_exists_fun.1 (w641148 hN (by omega) p.2)
    have e1 := congrArg (homogeneousComponent (∑ i, N i + 1 + e)) hc
    rw [map_sum, homogeneousComponent_eq_self p.2, Finset.sum_congr rfl fun i _ => comp (hf i) _ (c i)] at e1
    refine ⟨⟨(p, ⟨_, V.sum_mem fun i (_ : i ∈ Finset.univ) => (homogeneousComponent_isHomogeneous (∑ i, N i + 1) (c i)).mul (hz i)⟩),
      fun t x m => ?_⟩, rfl⟩
    show eval x (p.1 + t • ∑ i, _) = 0
    rw [← e1, Finset.smul_sum, ← Finset.sum_add_distrib, map_sum]
    exact Finset.sum_eq_zero fun i _ => by rw [← mul_smul_comm, ← mul_add, map_mul, m i, mul_zero])
  let M : Module.End ℂ V := LinearMap.snd ℂ V V ∘ₗ Γ.subtype ∘ₗ S
  refine ((M.finite_spectrum.image fun μ => -μ⁻¹).insert 0).subset fun t ht => or_iff_not_imp_left.2 fun t0 =>
    ⟨-t⁻¹, fun u => ht fun x m => funext fun i => ?_, by simp⟩
  obtain ⟨p, hp⟩ := ((Module.End.isUnit_iff _).1 u).2 ⟨X i ^ _, isHomogeneous_X_pow i _⟩
  have k := (S p).2 t x m
  have e1 : (S p).1.1 + t • (S p).1.2 = (-t) • (algebraMap ℂ (Module.End ℂ V) (-t⁻¹) - M) p := by
    rw [show (S p).1.1 = p from LinearMap.congr_fun hS p, LinearMap.sub_apply, Module.algebraMap_end_apply, smul_sub, smul_smul, neg_mul_neg,
      mul_inv_cancel₀ t0, one_smul, neg_smul, sub_neg_eq_add]
    rfl
  rw [e1, hp, Submodule.coe_smul, smul_eval, map_pow, eval_X] at k
  exact (pow_eq_zero_iff'.1 ((mul_eq_zero.1 k).resolve_left (neg_ne_zero.2 t0))).1

end w341306.w776185.w029086
