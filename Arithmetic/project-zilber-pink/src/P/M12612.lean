import P.M07519
import P.M49144

set_option autoImplicit false
namespace w837530.H.w542701
open MvPolynomial Set
open w810138 (w478944)
open w810138.F
open w581521.w406886 (w145791)
variable {P κ : Type} [Fintype κ] {X Y Z : Set P} {θ : P → κ → ℂ}

omit [Fintype κ] in
theorem v532100 (u : κ → ℂ) : ∃ q : Ideal (MvPolynomial κ ℂ), q.IsPrime ∧ ∀ f, ((∀ s : ℂ, s ≠ 0 → eval (s • u) f = 0) → f ∈ q) ∧
    (f ∈ q → ∀ k, eval u (homogeneousComponent k f) = 0) := by
  let φ : MvPolynomial κ ℂ →ₐ[ℂ] Polynomial ℂ := aeval fun i => .X * .C (u i)
  have e : ∀ f s, (φ f).eval s = eval (s • u) f := fun f s => by
    induction f using MvPolynomial.induction_on with
    | C => simp [φ]
    | add _ _ a b => rw [map_add, map_add, Polynomial.eval_add, a, b]
    | mul_X _ _ a => rw [map_mul, map_mul, Polynomial.eval_mul, a, aeval_X, eval_X, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_C]; rfl
  refine ⟨RingHom.ker φ, RingHom.ker_isPrime _, fun f => ⟨fun h => Polynomial.eq_zero_of_infinite_isRoot _
    ((finite_singleton 0).infinite_compl.mono fun s t => (e f s).trans (h s t)), fun h k => ?_⟩⟩
  rcases lt_or_ge f.totalDegree k with l | l
  · rw [homogeneousComponent_eq_zero _ _ l, map_zero]
  have : ∑ k ∈ Finset.range (f.totalDegree + 1), Polynomial.monomial k (eval u (homogeneousComponent k f)) = 0 := Polynomial.funext fun s => by
    rw [← show φ f = 0 from h, e]
    conv_rhs => rw [← sum_homogeneousComponent f, map_sum]
    simp only [Polynomial.eval_finset_sum, Polynomial.eval_monomial, w145791 (homogeneousComponent_isHomogeneous _ f), mul_comm]
  simpa [Polynomial.coeff_monomial, Nat.lt_succ_of_le l] using congrArg (Polynomial.coeff · k) this
theorem w534536 (n1 : w966260) (n : w937705 X (w357546 θ)) (y : v556251 X (w357546 θ) Y) (z : Maximal (fun W => w989219 X (w357546 θ) W ∧ W ⊆ Y) Z) :
    ∃ q ∈ (vanishingIdeal ℂ {x | ∃ p ∈ Y, w478944 (θ p) x}).minimalPrimes,
      ∀ x, (∃ p ∈ Z, w478944 (θ p) x) ↔ (∃ p ∈ Y, w478944 (θ p) x) ∧ ∀ f ∈ q, eval x f = 0 := by
  obtain ⟨-, c, u, -⟩ := n1 P X _ n
  obtain ⟨c1, c2⟩ := c Y y
  have yx : Y ⊆ X := let ⟨_, _, e⟩ := y; e ▸ sep_subset _ _
  obtain ⟨⟨T, t, e⟩, v⟩ := u _ (c1.diff (t := {Z})) fun W m => m.1.1.1.1
  obtain ⟨p₀, a, b⟩ := not_subset.1 fun s => let ⟨W, m, w⟩ := v Z z.1.1 s; m.2 (z.eq_of_le m.1.1 w).symm
  obtain ⟨h, m, h0⟩ : ∃ h ∈ T, h p₀ ≠ 0 := by
    by_contra! k
    exact b (e.ge ⟨yx (z.1.2 a), k⟩)
  obtain ⟨j, H, hH, -, rfl⟩ := t m
  obtain ⟨_, ⟨q, o, rfl⟩, w⟩ := (u _ ((Ideal.finite_minimalPrimes_of_isNoetherianRing _ (vanishingIdeal ℂ {x | ∃ p ∈ Y, w478944 (θ p) x})).image fun q =>
    {p ∈ X | ∀ g ∈ {g : P → ℂ | ∃ f ∈ q, ∃ k, g = fun p => eval (θ p) (homogeneousComponent k f)}, g p = 0}) (forall_mem_image.2 fun q _ =>
      ⟨_, by rintro _ ⟨f, -, k, rfl⟩; exact ⟨k, _, homogeneousComponent_isHomogeneous k f, fun _ => trivial, rfl⟩, rfl⟩)).2 Z z.1.1 fun p a => by
    obtain ⟨l, _, k⟩ := v532100 (θ p)
    obtain ⟨q, o, r⟩ := Ideal.exists_minimalPrimes_le (I := vanishingIdeal ℂ {x | ∃ p ∈ Y, w478944 (θ p) x}) (J := l)
      fun f i => (k f).1 fun s t => i _ ⟨p, z.1.2 a, s, t, rfl⟩
    exact ⟨_, ⟨q, o, rfl⟩, yx (z.1.2 a), by rintro _ ⟨f, i, j, rfl⟩; exact (k f).2 (r i) j⟩
  have k : ∀ p ∈ Z, ∀ f ∈ q, ∀ s : ℂ, eval (s • θ p) f = 0 := fun p a f i s => by
    rw [← sum_homogeneousComponent f, map_sum]
    exact Finset.sum_eq_zero fun j _ => by
      rw [w145791 (homogeneousComponent_isHomogeneous j f), show eval (θ p) _ = 0 from (w a).2 _ ⟨f, i, j, rfl⟩, mul_zero]
  refine ⟨q, o, fun x => ⟨by rintro ⟨p, a, s, t, rfl⟩; exact ⟨⟨p, z.1.2 a, s, t, rfl⟩, fun f i => k p a f i s⟩, ?_⟩⟩
  rintro ⟨⟨p, d, s, s0, rfl⟩, r⟩
  obtain ⟨T', t', e'⟩ := z.1.1.1
  refine ⟨p, e'.ge ⟨yx d, fun g i => ?_⟩, s, s0, rfl⟩
  obtain ⟨l, G, hG, -, rfl⟩ := t' i
  have := r G ((o.1.1.mem_or_mem (x := G) (y := H) (o.1.2 ?_)).resolve_right fun i => h0 (by simpa using k p₀ a H i 1))
  · exact (mul_eq_zero.1 ((w145791 hG _ _).symm.trans this)).resolve_left (pow_ne_zero _ s0)
  rintro _ ⟨p, d, s, -, rfl⟩
  obtain ⟨W, w247127, w187560⟩ := c2.le d
  rw [aeval_eq_eval, map_mul, w145791 hG, w145791 hH]
  by_cases c : W = Z
  · rw [show eval (θ p) G = 0 from (e'.le (c ▸ w187560)).2 _ i, mul_zero, zero_mul]
  · rw [show eval (θ p) H = 0 from (e.le ⟨W, ⟨w247127, c⟩, w187560⟩).2 _ m, mul_zero, mul_zero]
open NumberField Height in
theorem small {K : Type} [Field K] [NumberField K] {x : K} {d : ℕ} (l : Module.finrank ℚ K ≤ d) (h : logHeight₁ x ≤ d * d) :
    ∃ n : ℕ, n ≠ 0 ∧ n ≤ 3 ^ (d * d) ∧ ∃ p : Polynomial ℤ, p ≠ 0 ∧ p.natDegree ≤ d ∧
      (∀ i, |p.coeff i| ≤ ((3 ^ (d * d) * 3 ^ (d * d)) ^ d * 2 ^ d : ℕ)) ∧ Polynomial.aeval (n * x) p = 0 := by
  classical
  have b : mulHeight₁ x ≤ 3 ^ (d * d) := by
    rw [← Real.exp_log (mulHeight₁_pos x)]
    refine (Real.exp_le_exp.2 h).trans ?_
    rw [← Nat.cast_mul, ← Real.exp_one_pow]
    exact pow_le_pow_left₀ (Real.exp_pos 1).le (Real.exp_one_lt_d9.le.trans (by norm_num)) _
  obtain ⟨n, n0, a, i⟩ := exists_nat_le_mulHeight₁ x
  have e := minpoly.isIntegrallyClosed_eq_field_fractions' ℚ i
  refine ⟨n, n0, by exact_mod_cast a.trans b, _, minpoly.ne_zero i, ?_, fun k => ?_, minpoly.aeval _ _⟩
  · rw [← (minpoly.monic i).natDegree_map (algebraMap ℤ ℚ), ← e]
    exact (minpoly.natDegree_le _).trans l
  have o : (1 : ℝ) ≤ 3 ^ (d * d) * 3 ^ (d * d) := one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) (one_le_pow₀ (by norm_num))
  have := Embeddings.coeff_bdd_of_norm_le (A := ℂ) (B := 3 ^ (d * d) * 3 ^ (d * d)) (x := n * x) (fun φ => by
    rw [map_mul, norm_mul, map_natCast, Complex.norm_natCast]
    refine mul_le_mul (a.trans b) (le_trans ?_ b) (norm_nonneg _) (by positivity)
    rw [NumberField.mulHeight₁_eq, ← InfinitePlace.apply, ← Finset.mul_prod_erase _ _ (Finset.mem_univ (InfinitePlace.mk φ)), mul_assoc]
    exact ((le_max_left _ 1).trans (le_self_pow₀ (le_max_right _ _) InfinitePlace.mult_pos.ne')).trans (le_mul_of_one_le_right (by positivity)
      (one_le_mul_of_one_le_of_one_le (Finset.prod_induction _ (1 ≤ ·) (fun _ _ => one_le_mul_of_one_le_of_one_le) le_rfl fun _ _ =>
        one_le_pow₀ (le_max_right _ _)) (finprod_induction (1 ≤ ·) le_rfl (fun _ _ => one_le_mul_of_one_le_of_one_le) fun _ => le_max_right _ _)))) k
  rw [e, Polynomial.coeff_map, eq_intCast, Int.norm_cast_rat, Int.norm_eq_abs, max_eq_left o] at this
  exact_mod_cast this.trans (mul_le_mul (pow_le_pow_right₀ o l) (Nat.cast_le.2 ((Nat.choose_le_two_pow _ _).trans
    (Nat.pow_le_pow_right two_pos l))) (Nat.cast_nonneg _) (by positivity))

end w837530.H.w542701
