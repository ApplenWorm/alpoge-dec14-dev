import Mathlib
set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace w581521.w527224.w408519
open IntermediateField IsUltrametricDist
noncomputable section
variable {K C : Type} [Field K] [NormedField C] [IsUltrametricDist C] [Algebra K C] {p : ℕ}

structure w302175 (K C : Type) [Field K] [NormedField C] [Algebra K C] (p : ℕ) : Prop where
  prime : p.Prime
  lt : ‖(p : C)‖ < 1
  w739387 : ∀ a : K, a ≠ 0 → ∃ n : ℤ, ‖algebraMap K C a‖ = ‖(p : C)‖ ^ n
structure Base (K C : Type) [Field K] [NormedField C] [Algebra K C] (p : ℕ) : Prop extends w302175 K C p where
  w323419 : ∀ a : K, ‖algebraMap K C a‖ ≤ 1 → ∃ b : K, ‖algebraMap K C (a - b ^ p)‖ < 1
  iso : ∀ (σ : C ≃ₐ[K] C) x, ‖σ x‖ = ‖x‖
def w049559 (K C : Type) [Field K] [Field C] [Algebra K C] (p : ℕ) : IntermediateField K C := adjoin K {z | ∃ n, z ^ p ^ n = 1}

theorem v707039 {a b : C} {t : ℝ} (x : ‖a‖ ≤ t) (y : ‖b‖ ≤ t) : ‖a + b‖ ≤ t := (norm_add_le_max a b).trans (max_le x y)
theorem v796781 {a b : C} {t : ℝ} (x : ‖a‖ ≤ t) (y : ‖b‖ ≤ t) : ‖a - b‖ ≤ t := by
  rw [sub_eq_add_neg]; exact v707039 x ((norm_neg b).trans_le y)
omit [IsUltrametricDist C] in
theorem v904578 {a b : C} {t : ℝ} (x : ‖a‖ ≤ t) (y : ‖b‖ ≤ 1) : ‖a * b‖ ≤ t :=
  (norm_mul a b).trans_le ((mul_le_of_le_one_right (norm_nonneg a) y).trans x)
omit [IsUltrametricDist C] in
theorem v049081 {a : C} (x : ‖a‖ ≤ 1) (n : ℕ) : ‖a ^ n‖ ≤ 1 := (norm_pow a n).trans_le (pow_le_one₀ (norm_nonneg a) x)
theorem v202846 {a b : C} (h : ‖b‖ < ‖a‖) : ‖a + b‖ = ‖a‖ := (norm_add_eq_max_of_norm_ne_norm h.ne').trans (max_eq_left h.le)
def v129527 (C : Type) [NormedField C] [IsUltrametricDist C] : Subring C where
  carrier := {x | ‖x‖ ≤ 1}
  mul_mem' := v904578
  one_mem' := norm_one.le
  add_mem' := v707039
  zero_mem' := norm_zero.trans_le zero_le_one
  neg_mem' {x} h := (norm_neg x).trans_le h
theorem v099498 (hp : p.Prime) {a b : C} (x : ‖a‖ ≤ 1) (y : ‖b‖ ≤ 1) : ‖(a + b) ^ p - a ^ p - b ^ p‖ ≤ ‖(p : C)‖ * ‖b‖ := by
  obtain ⟨r, hr⟩ := exists_add_pow_prime_eq hp (⟨a, x⟩ : v129527 C) ⟨b, y⟩
  have e : (a + b) ^ p = a ^ p + b ^ p + p * a * b * r := congrArg Subtype.val hr
  rw [show (a + b) ^ p - a ^ p - b ^ p = p * b * (a * r) by rw [e]; ring]
  exact v904578 (norm_mul _ _).le (v904578 x r.2)
theorem v038025 {ι : Type} (s : Finset ι) (f : ι → C) {y : C} {t : ℝ} (t0 : 0 ≤ t) (hy : ‖y‖ ≤ 1)
    (h : ∀ i, ‖f i‖ ≤ 1 ∧ ‖f i - y‖ ≤ t) : ‖∏ i ∈ s, f i - y ^ s.card‖ ≤ t := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using t0
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha, show f a * ∏ i ∈ s, f i - y ^ (s.card + 1) =
      (∏ i ∈ s, f i - y ^ s.card) * f a + (f a - y) * y ^ s.card by ring]
    exact v707039 (v904578 ih (h a).1) (v904578 (h a).2 (v049081 hy _))
theorem w159593 {u : C} (h : ‖u‖ ≤ 1) (n : ℕ) : ‖u ^ n - 1‖ ≤ ‖u - 1‖ := by
  simpa using v038025 (Finset.range n) (fun _ => u) (norm_nonneg _) norm_one.le fun _ => ⟨h, le_rfl⟩
theorem w318352 {ζ μ : C} {n : ℕ} (n0 : n ≠ 0) (h : IsPrimitiveRoot ζ n) (m : μ ^ n = 1) : ‖μ - 1‖ ≤ ‖ζ - 1‖ := by
  haveI := NeZero.mk n0
  obtain ⟨i, -, rfl⟩ := h.eq_pow_of_pow_eq_one m
  exact w159593 (h.isOfFinOrder n0).norm_eq_one.le i
theorem w090012 (hp : p.Prime) {ζ : C} {n : ℕ} (h : IsPrimitiveRoot ζ (p ^ (n + 1))) :
    ‖ζ - 1‖ ^ (p ^ n * (p - 1)) = ‖(p : C)‖ := by
  haveI := Fact.mk hp
  have n0 := pow_pos hp.pos (n + 1)
  rw [← Polynomial.eval_one_cyclotomic_prime_pow (R := C) n, Polynomial.cyclotomic_eq_prod_X_sub_primitiveRoots h,
    Polynomial.eval_prod, norm_prod, ← Nat.totient_prime_pow_succ hp, ← h.card_primitiveRoots, ← Finset.prod_const]
  refine Finset.prod_congr rfl fun μ m => ?_
  rw [mem_primitiveRoots n0] at m
  rw [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, norm_sub_rev 1]
  exact le_antisymm (w318352 n0.ne' m h.pow_eq_one) (w318352 n0.ne' h m.pow_eq_one)

variable [CharZero C]
section
variable (B : w302175 K C p)
include B
omit [IsUltrametricDist C] in
theorem w302175.v585129 : 0 < ‖(p : C)‖ := norm_pos_iff.2 (Nat.cast_ne_zero.2 B.prime.ne_zero)
theorem w302175.v485831 {ζ : C} {n : ℕ} (h : IsPrimitiveRoot ζ (p ^ (n + 1))) : 0 < ‖ζ - 1‖ ∧ ‖ζ - 1‖ < 1 := by
  have e := w090012 B.prime h
  have n0 : p ^ n * (p - 1) ≠ 0 := Nat.mul_ne_zero (pow_pos B.prime.pos n).ne' (by have := B.prime.two_le; omega)
  exact ⟨(norm_nonneg _).lt_of_ne' fun z => B.v585129.ne (by rw [← e, z, zero_pow n0]),
    (pow_lt_one_iff_of_nonneg (norm_nonneg _) n0).1 (e.trans_lt B.lt)⟩
theorem w302175.w578772 {r : ℝ} (hr : r < 1) : ∃ m, ∀ n ≥ m, ∀ ζ : C, IsPrimitiveRoot ζ (p ^ (n + 1)) → r < ‖ζ - 1‖ := by
  obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one B.v585129 hr
  refine ⟨m, fun n w544947 ζ h => not_le.1 fun c => hm.not_ge ?_⟩
  have := B.prime.two_le
  rw [← w090012 B.prime h]
  exact (pow_le_pow_of_le_one (norm_nonneg _) (B.v485831 h).2.le ((w544947.trans (Nat.lt_pow_self this).le).trans
    (Nat.le_mul_of_pos_right _ (by omega)))).trans (pow_le_pow_left₀ (norm_nonneg _) c m)
omit [IsUltrametricDist C] in
theorem w302175.rep {ζ : C} {n : ℕ} (h : IsPrimitiveRoot ζ (p ^ (n + 1))) {a : C} (ha : a ∈ K⟮ζ⟯) : ∃ g : Polynomial K,
    g.natDegree < p ^ n * (p - 1) ∧ a = ∑ i ∈ g.support, algebraMap K C (g.coeff i) * (ζ - 1) ^ i := by
  have w093081 : Polynomial.aeval ζ (Polynomial.cyclotomic (p ^ (n + 1)) K) = 0 := by
    rw [← Polynomial.eval_map_algebraMap, Polynomial.map_cyclotomic]
    exact h.isRoot_cyclotomic (pow_pos B.prime.pos _)
  have w174531 : IsIntegral K ζ := ⟨_, Polynomial.cyclotomic.monic _ K, w093081⟩
  obtain ⟨f, f1, f2⟩ := (adjoin.powerBasis w174531).exists_eq_aeval ⟨a, ha⟩
  replace f1 : f.natDegree < p ^ n * (p - 1) := f1.trans_le ((Polynomial.natDegree_le_natDegree
    (minpoly.min K ζ (Polynomial.cyclotomic.monic _ K) w093081)).trans_eq (by
      rw [Polynomial.natDegree_cyclotomic, Nat.totient_prime_pow_succ B.prime]))
  refine ⟨Polynomial.taylor 1 f, (Polynomial.natDegree_taylor f 1).trans_lt f1, ?_⟩
  refine Eq.trans ?_ ((Polynomial.aeval_def (ζ - 1) _).trans Polynomial.eval₂_eq_sum)
  rw [Polynomial.taylor_apply, Polynomial.aeval_comp]
  simpa using (congrArg Subtype.val f2).trans (Polynomial.aeval_algHom_apply (K⟮ζ⟯).val _ f).symm
theorem w302175.w775305 {ζ : C} {n : ℕ} (h : IsPrimitiveRoot ζ (p ^ (n + 1))) {g : Polynomial K} (g1 : g.natDegree < p ^ n * (p - 1)) :
    ‖∑ i ∈ g.support, algebraMap K C (g.coeff i) * (ζ - 1) ^ i‖₊ =
      g.support.sup fun i => ‖algebraMap K C (g.coeff i) * (ζ - 1) ^ i‖₊ :=
  nnnorm_sum_eq_sup_of_pairwise_ne fun i hi j hj w842588 e => w842588 (by
    obtain ⟨w702372, l1⟩ := B.v485831 h
    obtain ⟨x, hx⟩ := B.w739387 _ (Polynomial.mem_support_iff.1 hi)
    obtain ⟨y, hy⟩ := B.w739387 _ (Polynomial.mem_support_iff.1 hj)
    have w674330 := (Polynomial.le_natDegree_of_mem_supp i hi).trans_lt g1
    have w630743 := (Polynomial.le_natDegree_of_mem_supp j hj).trans_lt g1
    replace e := congrArg NNReal.toReal e
    simp only [coe_nnnorm, norm_mul, norm_pow, hx, hy, ← w090012 B.prime h] at e
    generalize p ^ n * (p - 1) = E at e w674330 w630743
    simp only [← zpow_natCast, ← zpow_mul, ← zpow_add₀ w702372.ne'] at e
    have := congrArg (· % (E : ℤ)) (zpow_right_injective₀ w702372 l1.ne e)
    simp only [Int.mul_add_emod_self_left, ← Int.natCast_mod, Nat.mod_eq_of_lt w674330, Nat.mod_eq_of_lt w630743] at this
    exact_mod_cast this)
end
omit [IsUltrametricDist C] in
theorem w302175.v376620 (hp : p.Prime) (lt : ‖(p : C)‖ < 1) (h : ∀ a : K, ‖algebraMap K C a‖ < 1 → ‖algebraMap K C a‖ ≤ ‖(p : C)‖) :
    w302175 K C p := ⟨hp, lt, fun a a0 => by
  have p0 : 0 < ‖(p : C)‖ := norm_pos_iff.2 (Nat.cast_ne_zero.2 hp.ne_zero)
  obtain ⟨n, n1, w570428⟩ := exists_mem_Ioc_zpow (norm_pos_iff.2 ((map_ne_zero (algebraMap K C)).2 a0)) ((one_lt_inv₀ p0).2 lt)
  rw [inv_zpow'] at n1 w570428
  refine ⟨_, w570428.eq_of_not_lt fun l => n1.not_ge ?_⟩
  have := h (a / p ^ (-(n + 1)))
  rw [map_div₀, map_zpow₀, map_natCast, norm_div, norm_zpow, div_lt_one (zpow_pos p0 _), div_le_iff₀ (zpow_pos p0 _),
    ← zpow_one_add₀ p0.ne', show 1 + -(n + 1) = -n by ring] at this
  exact this l⟩
theorem Base.v516095 (B : Base K C p) {ξ ζ : C} {n : ℕ} (h2 : IsPrimitiveRoot ξ (p ^ (1 + 1))) (h : IsPrimitiveRoot ζ (p ^ (n + 1 + 1)))
    (τ : C ≃ₐ[K] C) (ht : τ (ζ ^ p) = ζ ^ p) {a : C} (ha : a ∈ K⟮ζ⟯) : ‖τ a - a‖ ≤ ‖ξ - 1‖ * ‖a‖ := by
  classical
  have two := B.prime.two_le
  have n0 := pow_pos B.prime.pos (n + 1 + 1)
  obtain ⟨w702372, l1⟩ := B.v485831 h
  have w796452 := norm_pos_iff.1 w702372
  have z0 := h.ne_zero n0.ne'
  have e1 : ‖ξ - 1‖ = ‖ζ - 1‖ ^ p ^ n := (pow_left_inj₀ (norm_nonneg _) (by positivity)
    (Nat.mul_ne_zero (pow_pos B.prime.pos 1).ne' (by omega : p - 1 ≠ 0))).1 (by
      rw [w090012 B.prime h2, ← pow_mul, ← mul_assoc, ← pow_add, w090012 B.prime h])
  have h1 : IsPrimitiveRoot (ζ ^ p ^ (n + 1)) (p ^ (0 + 1)) := h.pow n0 (by ring)
  have e2 : ‖ζ ^ p ^ (n + 1) - 1‖ = ‖ζ - 1‖ ^ p ^ (n + 1) := (pow_left_inj₀ (norm_nonneg _) (by positivity)
    (Nat.mul_ne_zero (pow_pos B.prime.pos 0).ne' (by omega : p - 1 ≠ 0))).1 (by
      rw [w090012 B.prime h1, ← pow_mul, ← mul_assoc, ← pow_add, w090012 B.prime h])
  obtain ⟨u, hu⟩ : ∃ u, τ (ζ - 1) = u * (ζ - 1) := ⟨_, (div_mul_cancel₀ _ w796452).symm⟩
  have u1 : ‖u‖ = 1 := mul_right_cancel₀ w702372.ne' (by rw [← norm_mul, ← hu, B.iso, one_mul])
  have w780697 : ‖u - 1‖ ≤ ‖ξ - 1‖ := le_of_mul_le_mul_right (by
    rw [← norm_mul, sub_mul, ← hu, map_sub, map_one, show τ ζ - 1 - 1 * (ζ - 1) = (τ ζ / ζ - 1) * ζ by field_simp; ring, e1,
      ← pow_succ]
    refine v904578 ((w318352 (by positivity) h1 (by
      rw [zero_add, pow_one, div_pow, ← map_pow, ht, div_self (pow_ne_zero _ z0)])).trans (e2.trans_le
        (pow_le_pow_of_le_one w702372.le l1.le (Nat.pow_lt_pow_right two n.lt_succ_self)))) (h.isOfFinOrder n0.ne').norm_eq_one.le) w702372
  obtain ⟨g, g1, g2⟩ := B.rep h ha
  have o := B.w775305 h g1
  rw [← g2] at o
  conv_lhs => rw [g2, map_sum, ← Finset.sum_sub_distrib]
  refine norm_sum_le_of_forall_le_of_nonneg (by positivity) fun i hi => ?_
  rw [map_mul, map_pow, hu, τ.commutes, mul_pow, mul_left_comm, ← sub_one_mul, norm_mul]
  exact mul_le_mul ((w159593 u1.le i).trans w780697) (NNReal.coe_le_coe.2 ((Finset.le_sup (f := fun i =>
    ‖algebraMap K C (g.coeff i) * (ζ - 1) ^ i‖₊) hi).trans_eq o.symm)) (norm_nonneg _) (norm_nonneg _)

end
end w581521.w527224.w408519
