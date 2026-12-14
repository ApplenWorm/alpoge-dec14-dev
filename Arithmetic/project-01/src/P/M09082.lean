import P.M43982

noncomputable section
namespace w439130.w000119.w851393
open w357961 w357961.w560388.w846893 MvPolynomial

namespace w378666

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {ι : Type} {dep : ι → ℕ} {ω : ι → ℝ}

theorem w333856 {γ γ' : ℝ} (hγ : γ ≤ γ') {Q : v129527 K dep} (hQ : Q ∈ w271546 p dep K ω γ) : Q ∈ w271546 p dep K ω γ' :=
  w606670.2 fun a ha => (w606670.1 hQ a ha).trans hγ

theorem w203962 (m : ℕ) (v : v973332 (w158898 2 (m + 1))) (k : ℕ) :
    v957260 p 1 (Finsupp.single v k) = k * ((p : ℝ) ^ v.1.2 / (p : ℝ) ^ m) := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  rw [v957260, Finsupp.weight_single, nsmul_eq_mul, Pi.one_apply, one_mul, w269440]
  congr 1
  simp only [w158898, pow_succ]
  field_simp

theorem w942560 (m : ℕ) (x : w300491 p (Fin 2) (v129527 K dep)) (Λ : ℝ)
    (hx : ∀ i, ∀ j ≤ m, (x i).coeff j ∈ w271546 p dep K ω (Λ * p ^ j / p ^ m)) (a : v174850 (w158898 2 (m + 1))) :
    ev K (w158898 2 (m + 1)) x (monomial a 1) ∈ w271546 p dep K ω (Λ * v957260 p 1 a) := by
  induction a using Finsupp.induction with
  | zero =>
    have h := w539713 (Submodule.zero_mem (w271546 p dep K ω 0)) 0
    rw [pow_zero, Nat.cast_zero, zero_mul] at h
    rw [monomial_zero', C_1, map_one, v957260, map_zero, mul_zero]
    exact h
  | single_add v k a _ _ ih =>
    have w573381 : ev K (w158898 2 (m + 1)) x (X v) ∈ w271546 p dep K ω (Λ * p ^ v.1.2 / p ^ m) := by
      rw [ev, aeval_X]
      exact hx _ _ (Nat.lt_succ_iff.1 v.2)
    have h := w294710 (w539713 w573381 k) ih
    rw [← mul_one (1 : K), ← monomial_mul_monomial, ← X_pow_eq_monomial, map_mul, map_pow]
    rw [w763942, w203962]
    refine w333856 (le_of_eq ?_) h
    ring

theorem w047497 (m : ℕ) (x : w300491 p (Fin 2) (v129527 K dep)) (Λ δ : ℝ) (hΛ : 0 ≤ Λ)
    (hx : ∀ i, ∀ j ≤ m, (x i).coeff j ∈ w271546 p dep K ω (Λ * p ^ j / p ^ m)) (Q : v129527 K (w158898 2 (m + 1)))
    (hQ : Q ∈ w271546 p _ K 1 δ) : ev K (w158898 2 (m + 1)) x Q ∈ w271546 p dep K ω (Λ * δ) := by
  rw [Q.as_sum, map_sum]
  refine Submodule.sum_mem _ fun a ha => ?_
  have hm : monomial a (Q.coeff a) = Q.coeff a • monomial a (1 : K) := by
    rw [smul_monomial, smul_eq_mul, mul_one]
  rw [hm, map_smul]
  exact Submodule.smul_mem _ _
    (w333856 (mul_le_mul_of_nonneg_left (w606670.1 hQ a ha) hΛ) (w942560 m x Λ hx a))

end w378666

open w378666 in
theorem w646540 : w378666 := by
  intro p _ K _ ι dep m ω P x e Λ D' hΛ _ hxe hP
  refine Submodule.sum_mem _ fun I _ => ?_
  have h := w294710
    (w047497 m x Λ _ hΛ (fun i j hj => (hxe i j hj).1) _ (w780248 I hP))
    (w047497 m e Λ _ hΛ (fun i j hj => (hxe i j hj).2) (monomial I 1)
      (w606670.2 fun a ha => by rw [Finset.mem_singleton.1 (support_monomial_subset ha)]))
  rw [← mul_add, sub_add_cancel] at h
  exact h

end w439130.w000119.w851393
