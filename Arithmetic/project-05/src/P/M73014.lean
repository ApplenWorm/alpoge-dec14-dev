module

public import P.M73293

@[expose] public section

namespace w387988

open Polynomial

private theorem w364094 {K : Type*} [Field K] [IsAlgClosed K] (f h : K[X])
    (k : K) (n : ℕ) (hn : h.natDegree ≤ n) :
    resultant (f.comp (X + C k)) (h.comp (X + C k)) f.natDegree n =
      resultant f h f.natDegree n := by
  have w795580 : (f.comp (X + C k)).natDegree = f.natDegree := by
    rw [natDegree_comp, natDegree_X_add_C, mul_one]
  have hlc : (f.comp (X + C k)).leadingCoeff = f.leadingCoeff := by
    rw [leadingCoeff_comp (by rw [natDegree_X_add_C]; exact one_ne_zero),
      leadingCoeff_X_add_C, one_pow, mul_one]
  have hroots : (f.comp (X + C k)).roots = f.roots.map (· - k) := by
    simpa using roots_comp_C_mul_X_add_C f 1 k isUnit_one
  have w427098 : (h.comp (X + C k)).natDegree ≤ n := by simpa [natDegree_comp] using hn
  have key := resultant_eq_prod_eval _ _ _ w427098 (IsAlgClosed.splits (f.comp (X + C k)))
  rw [w795580] at key
  rw [key, resultant_eq_prod_eval _ _ _ hn (IsAlgClosed.splits f), hlc, hroots, Multiset.map_map]
  simp

theorem w499857 : w399381 := by
  intro g k
  rcases Nat.eq_zero_or_pos g.natDegree with h0 | hpos
  · obtain ⟨c, rfl⟩ := natDegree_eq_zero.mp h0
    simp
  have w795580 : (g.comp (X + C k)).natDegree = g.natDegree := by
    rw [natDegree_comp, natDegree_X_add_C, mul_one]
  have hlc : (g.comp (X + C k)).leadingCoeff = g.leadingCoeff := by
    rw [leadingCoeff_comp (by rw [natDegree_X_add_C]; exact one_ne_zero),
      leadingCoeff_X_add_C, one_pow, mul_one]
  have hres : resultant (g.comp (X + C k)) (derivative (g.comp (X + C k))) g.natDegree
      (g.natDegree - 1) = resultant g (derivative g) g.natDegree (g.natDegree - 1) := by
    have hφ : Function.Injective (Int.castRingHom ℂ) := (Int.castRingHom ℂ).injective_int
    apply hφ
    have := w364094 (g.map (Int.castRingHom ℂ))
      ((derivative g).map (Int.castRingHom ℂ)) (k : ℂ) (g.natDegree - 1)
      (natDegree_map_le.trans (natDegree_derivative_le g))
    rw [natDegree_map_eq_of_injective hφ] at this
    rw [← resultant_map_map, ← resultant_map_map, ← this, derivative_comp,
      Polynomial.map_comp, Polynomial.map_mul, Polynomial.map_comp, derivative_X_add_C,
      Polynomial.map_one, one_mul,
      Polynomial.map_add, map_X, map_C, eq_intCast]
  have h1 := resultant_deriv (f := g) (natDegree_pos_iff_degree_pos.mp hpos)
  have h2 := resultant_deriv (f := g.comp (X + C k))
    (natDegree_pos_iff_degree_pos.mp (w795580 ▸ hpos))
  rw [w795580, hlc, hres, h1] at h2
  have hg : g ≠ 0 := by
    rintro rfl
    simp at hpos
  exact (mul_left_cancel₀ (mul_ne_zero (pow_ne_zero _ (by norm_num))
    (leadingCoeff_ne_zero.mpr hg)) h2).symm

end w387988
