import P.M20525
import P.M54790

set_option autoImplicit false
noncomputable section
namespace w581521.w851932.w057085
open Matrix Polynomial Top.w959494
open w692049 (w793557 w277309)
variable {n : ℕ} {δ : w427199 n ℚ}

theorem spec (s : (minpoly ℚ δ).Separable) : ∃ (S : Finset ℂ) (E : ℂ → w427199 n ℂ), (∀ a ∈ S, a ∈ w022064 δ) ∧
    ∀ (j : ℕ) i k, ((δ ^ j) i k : ℂ) = ∑ a ∈ S, E a i k * a ^ j := by
  classical
  let S := ((minpoly ℚ δ).rootSet_finite ℂ).toFinset
  let φ : w427199 n ℚ →ₐ[ℚ] w427199 n ℂ := (Algebra.ofId ℚ ℂ).mapMatrix
  refine ⟨S, fun a => aeval (φ δ) (Lagrange.basis S id a), fun a => (Set.Finite.mem_toFinset _).1, fun j i k => ?_⟩
  obtain ⟨c, hc⟩ := (w377413 s (P := X ^ j - Lagrange.interpolate S id (· ^ j)) fun a m => by
    rw [eval_sub, eval_pow, eval_X, sub_eq_zero]
    exact (Lagrange.eval_interpolate_at_node (· ^ j) (Set.injOn_id _) ((Set.Finite.mem_toFinset _).2 m)).symm)
  have := congrArg (aeval (φ δ)) hc
  rw [map_mul, aeval_map_algebraMap, aeval_algHom_apply φ δ (minpoly ℚ δ), minpoly.aeval, map_zero, zero_mul, map_sub, sub_eq_zero, map_pow, aeval_X, ← map_pow, Lagrange.interpolate_apply, map_sum] at this
  refine (congrFun₂ this i k).trans ((Matrix.sum_apply _ _ _ _).trans (Finset.sum_congr rfl fun a _ => ?_))
  rw [C_mul', map_smul, Matrix.smul_apply, smul_eq_mul, mul_comm]
variable (v : w793557 3)
theorem v230723 : v.ν 3 < 1 := by simpa using v176317 v
theorem w654060 {z : ℂ} (l : v.ν (z - 1) ≤ v.ν 3) : v.ν z = 1 := by simpa using v547905 v.w173738 (l.trans_lt (v230723 v))
def Γ : Subgroup ℂˣ where
  carrier := {z | v.ν (z - 1) ≤ v.ν 3}
  mul_mem' {a b} x y := by
    have : ((a * b : ℂˣ) : ℂ) - 1 = a * (b - 1) + (a - 1) := by rw [Units.val_mul]; ring
    exact (congrArg v.ν this).trans_le ((v.w173738 _ _).trans (max_le (by rw [map_mul, w654060 v x, one_mul]; exact y) x))
  one_mem' := by simp
  inv_mem' {a} x := by
    have : v.ν a * v.ν (((a⁻¹ : ℂˣ) : ℂ) - 1) = v.ν (a - 1) := by rw [← map_mul, mul_sub, Units.mul_inv, mul_one, v.ν.map_sub]
    rw [w654060 v x, one_mul] at this
    exact this.trans_le x
theorem w589363 {m : ℕ} (m0 : m ≠ 0) : ∀ z ∈ (Γ v).toSubmonoid, z ^ m = 1 → z = 1 := v777704 _ (fun q p z x k => Units.ext (by
  have x : v.ν (z - 1) ≤ v.ν 3 := x
  have k' : (z : ℂ) ^ q = 1 := by rw [← Units.val_pow_eq_pow_val, k, Units.val_one]
  rw [Units.val_one]
  by_cases c : 3 ∣ q
  · obtain rfl := (Nat.prime_dvd_prime_iff_eq Nat.prime_three p).1 c
    refine sub_eq_zero.1 (by_contra fun t => ?_)
    have : (3 : ℂ) = -((z - 1) * (3 + (z - 1))) := mul_left_cancel₀ t (by linear_combination k')
    have l := congrArg v.ν this
    rw [v.ν.map_neg, map_mul] at l
    exact (l.trans_le (mul_le_mul x ((v.w173738 _ _).trans (max_le le_rfl x)) (v.ν.nonneg _) (v.ν.nonneg _))).not_gt
      (mul_lt_of_lt_one_left (v.ν.pos three_ne_zero) (v230723 v))
  · exact w881054 v c (k'.trans (one_pow q).symm) v.ν.map_one (x.trans_lt (v230723 v)))) m m0
def χ (γ : Γ v) (j : ℕ) : ℂ := (γ.1 : ℂ) ^ j
def G : Submonoid (ℕ → ℂ) where
  carrier := Set.range (χ v)
  mul_mem' := by
    rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩
    exact ⟨a * b, funext fun j => mul_pow (a.1 : ℂ) b.1 j⟩
  one_mem' := ⟨1, funext fun j => one_pow j⟩
theorem v233583 {m : ℕ} (m0 : m ≠ 0) {g : ℕ → ℂ} (x : g ∈ Algebra.adjoin ℂ (G v : Set (ℕ → ℂ))) (z : ∀ j, g (m * j) = 0) : g = 0 := by
  rw [← Subalgebra.mem_toSubmodule, Algebra.adjoin_eq_span, Submonoid.closure_eq] at x
  obtain ⟨c, rfl⟩ := (Finsupp.mem_span_range_iff_exists_finsupp (v := χ v)).1 x
  have li := (linearIndependent_monoidHom (Multiplicative ℕ) ℂ).comp (fun γ : Γ v => powersHom ℂ ((γ.1 : ℂ) ^ m)) fun a b q =>
    Subtype.ext (mul_inv_eq_one.1 (w589363 v m0 _ ((Γ v).mul_mem a.2 ((Γ v).inv_mem b.2)) (by
      rw [mul_pow, inv_pow, mul_inv_eq_one, Units.ext_iff, Units.val_pow_eq_pow_val, Units.val_pow_eq_pow_val]
      exact (powersHom ℂ).injective q)))
  rw [linearIndependent_iff.1 li c (funext fun j => Eq.trans ?_ (z j.toAdd)), Finsupp.sum_zero_index]
  simp only [Finsupp.linearCombination_apply, Finsupp.sum, Finset.sum_apply, Pi.smul_apply, Function.comp_apply, powersHom_apply, χ,
    pow_mul]
theorem w305471 (o : w293723.w686899 v) (h : w153377 3 δ 1) {a : ℂ} (x : a ∈ w022064 δ) : v.ν (a - 1) ≤ v.ν 3 := by
  obtain ⟨d, A, cp, e⟩ := h
  obtain ⟨_, J, w513829⟩ := o
  have t : aeval δ (((d : ℚ) / 3) • (X - 1) : ℚ[X]) = A.map (Int.castRingHom ℚ) := by
    rw [map_smul, map_sub, aeval_X, map_one, div_eq_inv_mul, mul_smul, e, Nat.cast_ofNat, inv_smul_smul₀ three_ne_zero]; rfl
  have := w648953 (P := (A.charpoly.map (Int.castRingHom ℚ)).comp (((d : ℚ) / 3) • (X - 1))) (by
    rw [aeval_comp, t, ← charpoly_map]; exact aeval_self_charpoly _) x
  rw [aeval_comp, ← algebraMap_int_eq, aeval_map_algebraMap] at this
  have l := w581521.E.w628956.w265827 (map_isIntegral_int J ⟨_, A.charpoly_monic, this⟩)
  rwa [← w513829, map_smul, map_sub, aeval_X, map_one, Rat.smul_def, map_mul, Rat.cast_div, map_div₀, Rat.cast_natCast, Rat.cast_ofNat,
    ← Int.cast_natCast, v791575 v.w173738 Nat.prime_three (v176317 v) fun q => (Nat.prime_three.coprime_iff_not_dvd.1 cp.symm)
      (Int.natCast_dvd_natCast.1 q), one_div, inv_mul_le_iff₀ (v.ν.pos three_ne_zero), mul_one] at l
theorem v954721 : w035105 := by
  intro n m δ F _ _ Q m0 s c h j
  obtain ⟨v, o⟩ := w578716 Nat.prime_three
  obtain ⟨S, E, hS, hE⟩ := spec s
  have w536605 : ∀ i : Fin n × Fin n, (fun j : ℕ => ((δ ^ j) i.1 i.2 : ℂ)) ∈ Algebra.adjoin ℂ (G v : Set (ℕ → ℂ)) := fun i => by
    rw [show (fun j : ℕ => ((δ ^ j) i.1 i.2 : ℂ)) = ∑ a ∈ S, E a i.1 i.2 • fun j : ℕ => a ^ j from funext fun j => by
      simp only [hE, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]]
    refine sum_mem fun a x => Subalgebra.smul_mem _ (Algebra.subset_adjoin ?_) _
    have l := w305471 v o c (hS a x)
    exact ⟨⟨Units.mk0 a (v.ν.ne_zero_iff.1 ((w654060 v l).trans_ne one_ne_zero)), l⟩, rfl⟩
  refine (Module.forall_dual_apply_eq_zero_iff ℚ _).1 fun φ => ?_
  have e : ∀ j : ℕ, (∑ μ ∈ Q.support, (φ (Q.coeff μ) : ℂ) • ∏ i : Fin n × Fin n, (fun j : ℕ => ((δ ^ j) i.1 i.2 : ℂ)) ^ μ i) j =
      φ (MvPolynomial.eval (fun i => ((δ ^ j) i.1 i.2 : F)) Q) := fun j => by
    simp only [MvPolynomial.eval_eq', map_sum, Rat.cast_sum, Finset.sum_apply, Pi.smul_apply, Finset.prod_apply, Pi.pow_apply,
      smul_eq_mul, ← Rat.cast_pow, ← Rat.cast_prod, ← Rat.cast_mul]
    exact Finset.sum_congr rfl fun μ _ => by rw [mul_comm (Q.coeff μ), ← Rat.smul_def, map_smul, smul_eq_mul, mul_comm]
  have := v233583 v m0.ne' (sum_mem fun μ _ => Subalgebra.smul_mem _ (prod_mem fun i _ => pow_mem (w536605 i) _) _)
    fun j => (e _).trans (by rw [h, map_zero, Rat.cast_zero])
  exact Rat.cast_eq_zero.1 ((e j).symm.trans (congrFun this j))

end w581521.w851932.w057085
