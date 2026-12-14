import P.M60893

noncomputable section

open Set Filter Polynomial
open scoped LaurentSeries

namespace w439130.w705092.w742786
open w541206

variable {A : Subalgebra ℂ ℂ⸨X⸩} {γ k d : ℕ} {φ f : A} {b : Fin k → A} {u : w209440 k d}

def w661581 (u : w209440 k d) : ℂ[X][X] :=
  X ^ k - C (X ^ (k + 1)) + ∑ p : v167553 k, C (C (u.1 p) * X ^ (p.1.1 : ℕ)) * X ^ (p.1.2 : ℕ)

def subst (φ f : A) : ℂ[X][X] →+* A := eval₂RingHom (aeval φ : ℂ[X] →ₐ[ℂ] A) f

theorem w532943 (u : w209440 k d) (T : ℂ) : (w661581 u).map (evalRingHom T) = u.F T := by
  simp only [w661581, w209440.F, Polynomial.map_add, Polynomial.map_sub, Polynomial.map_sum, Polynomial.map_mul,
    Polynomial.map_pow, map_X, map_C, coe_evalRingHom, eval_pow, eval_X, eval_mul, eval_C]

private theorem w917604 (u : w209440 k d) : w661581 u =
    X ^ k + (-C (X ^ (k + 1) : ℂ[X]) + ∑ p : v167553 k, C (C (u.1 p) * X ^ (p.1.1 : ℕ)) * X ^ (p.1.2 : ℕ)) := by
  rw [w661581, sub_eq_add_neg, add_assoc]

private theorem w582811 (hk : 0 < k) (u : w209440 k d) : (-C (X ^ (k + 1) : ℂ[X]) +
    ∑ p : v167553 k, C (C (u.1 p) * X ^ (p.1.1 : ℕ)) * X ^ (p.1.2 : ℕ) : ℂ[X][X]).degree < k := by
  rw [← mem_degreeLT]
  refine add_mem (neg_mem ?_) (sum_mem fun p _ => ?_) <;> rw [mem_degreeLT]
  · exact degree_C_le.trans_lt (by exact_mod_cast hk)
  · exact (degree_C_mul_X_pow_le _ _).trans_lt (by exact_mod_cast p.1.2.2)

theorem w066519 (hk : 0 < k) (u : w209440 k d) : (w661581 u).Monic := by
  rw [w917604]
  exact monic_X_pow_add (w582811 hk u)

theorem w575817 (hk : 0 < k) (u : w209440 k d) : (w661581 u).natDegree = k := by
  rw [w917604, natDegree_add_eq_left_of_degree_lt, natDegree_X_pow]
  rw [degree_X_pow]
  exact w582811 hk u

theorem w874483 (hk : 0 < k) (u : w209440 k d) (T : ℂ) : (u.F T).Monic := by
  rw [← w532943]
  exact (w066519 hk u).map _

theorem w626644 (hk : 0 < k) (u : w209440 k d) (T : ℂ) : (u.F T).natDegree = k := by
  rw [← w532943, (w066519 hk u).natDegree_map, w575817 hk]

theorem w403905 (u : w209440 k d) (φ f : A) : subst φ f (w661581 u) = v294300 u.1 φ f := by
  simp only [subst, w661581, v294300, map_add, map_sub, map_sum, map_mul, map_pow, coe_eval₂RingHom, eval₂_X, eval₂_C,
    RingHom.coe_coe, aeval_X, aeval_C, Algebra.smul_def, mul_assoc]

theorem w518873 (x : A →ₐ[ℂ] ℂ) (φ f : A) (P : ℂ[X][X]) :
    x (subst φ f P) = (P.map (evalRingHom (x φ))).eval (x f) := by
  rw [subst, coe_eval₂RingHom, eval_map]
  refine (hom_eval₂ P _ (x : A →+* ℂ) f).trans ?_
  congr 1
  exact RingHom.ext fun q => w801214 x φ q

theorem w346508 (hk : 0 < k) (hφ : w371391 k φ.1) (hf : w371391 (k + 1) f.1) (hu : v294300 u.1 φ f = 0)
    (P : ℂ[X][X]) : subst φ f P = 0 ↔ w661581 u ∣ P := by
  have hm := w066519 hk u
  refine ⟨fun h => ?_, fun ⟨Q, hQ⟩ => by rw [hQ, map_mul, w403905, hu, zero_mul]⟩
  rw [← modByMonic_eq_zero_iff_dvd hm]
  set r := P %ₘ w661581 u with hr
  have w795580 : r.natDegree < k := by
    have := natDegree_modByMonic_lt P hm fun e => by
      have := w575817 hk u
      rw [e, natDegree_one] at this
      omega
    rwa [w575817 hk] at this
  have h0 : subst φ f r = 0 := by
    rw [← modByMonic_add_div P (w661581 u), map_add, map_mul, w403905, hu, zero_mul, add_zero] at h
    exact h
  rw [subst, coe_eval₂RingHom, eval₂_eq_sum_range' _ w795580, Finset.sum_range] at h0
  have h1 := (w751457 hf).v500185 (q := fun j : Fin k => r.coeff j) hφ (by
    simpa only [AddSubmonoidClass.coe_finsetSum, Subalgebra.coe_mul, Subalgebra.coe_pow, RingHom.coe_coe, w219833,
      Subalgebra.coe_zero] using congrArg Subtype.val h0)
  ext1 j
  by_cases hj : j < k
  · exact congrFun h1 ⟨j, hj⟩
  · exact coeff_eq_zero_of_natDegree_lt (by omega)

end w439130.w705092.w742786
