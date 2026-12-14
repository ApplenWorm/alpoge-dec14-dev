import P.M19253
import P.M81897
set_option autoImplicit false

namespace w258468.w119371.C
open Set w803620 w803620.w707630
variable {k K σ : Type} [Field k] [Field K] [Algebra k K] {O : ValuationSubring K}
open Polynomial in
theorem v807956 {θ : K} {χ : k[X]} (t : w862183 O θ χ) (top : IntermediateField.adjoin k {θ} = ⊤) (R : Subring K) (hF : ∀ x : k, algebraMap k K x ∈ O → algebraMap k K x ∈ R) (hθ : θ ∈ O → θ ∈ R)
    (inv : ∀ x ∈ R, O.valuation x = 1 → x⁻¹ ∈ R) (a : K) (ha : a ∈ O) : a ∈ R := by
  obtain ⟨m, e, c, d⟩ := t
  have w919495 : IsIntegral k θ := ⟨χ, m, e⟩
  have sj : ∀ a : K, a ∈ Algebra.adjoin k {θ} := fun a => (IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic w919495.isAlgebraic).le (top.ge trivial)
  obtain ⟨p, w855738, i, pi⟩ := v418731 (k := k) O (a := a) (IsIntegral.of_mem_of_fg _ w919495.fg_adjoin_singleton a (sj a)).isAlgebraic
  have hc : ∀ x : k, algebraMap k K x ∈ O ↔ x ∈ O.comap (algebraMap k K) := fun _ => Iff.rfl
  generalize O.comap (algebraMap k K) = A at p w855738 pi hc
  have hA : ∀ x : A, algebraMap A K x ∈ O := fun x => (hc x).2 x.2
  obtain ⟨χ₀, rfl, -, m₀⟩ := lifts_and_degree_eq_and_monic (f := algebraMap A k) ((lifts_iff_coeff_lifts _).2 fun j => ⟨⟨_, (hc _).1 (c j)⟩, rfl⟩) m
  have lift : ∀ g : k[X], (∀ i, IsIntegral A (g.coeff i)) → ∀ S : Subring K, (∀ x : A, algebraMap A K x ∈ S) → θ ∈ S → aeval θ g ∈ S := fun g hg S h h' => by
    rw [aeval_eq_sum_range]
    exact sum_mem fun j _ => (IsIntegrallyClosed.isIntegral_iff.1 (hg j)).elim fun x q => by rw [Algebra.smul_def, ← q]; exact mul_mem (h x) (pow_mem h' j)
  obtain ⟨q, hq⟩ := minpoly.dvd k θ e
  have w916811 := isIntegral_coeff_of_dvd χ₀ _ m₀ (minpoly.monic w919495) ⟨q, hq⟩
  have t0 : θ ∈ O := w566179 hA ⟨χ₀, m₀, by rwa [aeval_map_algebraMap] at e⟩
  have w505840 : O.valuation (aeval θ (derivative (minpoly k θ))) = 1 := by
    rw [hq, derivative_mul, map_add, map_mul, map_mul, minpoly.aeval, zero_mul, add_zero, map_mul] at d
    exact le_antisymm ((O.valuation_le_one_iff _).2 (lift _ (fun j => by rw [coeff_derivative]; exact (w916811 _).mul ((isIntegral_natCast _).add isIntegral_one)) O.toSubring hA t0))
      (d.ge.trans (mul_le_of_le_one_right' ((O.valuation_le_one_iff _).2 (lift _ (isIntegral_coeff_of_dvd χ₀ q m₀ ((minpoly.monic w919495).of_mul_monic_left (hq ▸ m)) ⟨_, hq.trans (mul_comm _ _)⟩)
        O.toSubring hA t0))))
  have G : ∀ y : integralClosure A K, aeval θ (derivative (minpoly k θ)) * y ∈ R := fun y => by
    obtain ⟨g, hg, w583643⟩ := exists_derivative_mul_eq_and_isIntegral_coeff (φ := (aeval θ : k[X] →ₐ[k] K).restrictScalars A) (fun a => (Algebra.adjoin_singleton_eq_range_aeval k θ).le (sj a))
      (minpoly.monic w919495) w916811 (Ideal.ext fun f => by rw [RingHom.mem_ker, Ideal.mem_span_singleton, minpoly.dvd_iff]; rfl) y.2
    exact mem_of_eq_of_mem hg (lift g w583643 R (fun x => hF _ (hA x)) (hθ t0))
  obtain ⟨s, b, w356495, hb⟩ := w348245 (B := integralClosure A K) (O := O) (fun b => w566179 hA b.2) ha (fun c hc => ⟨⟨c * a, isIntegral_trans (A := integralClosure A K) _ hc⟩, rfl⟩) _
    (p.map (algebraMap A _)) le_rfl (by rw [aeval_map_algebraMap, w855738]) ⟨i, by rw [coeff_map, pi, map_one, map_one, map_one]⟩
  have v : O.valuation (aeval θ (derivative (minpoly k θ)) * s) = 1 := by rw [map_mul, w505840, one_mul]; exact w356495
  have h := mul_mem (inv _ (G s) v) (G b)
  rwa [show (b : K) = s * a from hb, ← mul_assoc _ _ a, inv_mul_cancel_left₀ (O.valuation.ne_zero_iff.1 (v.trans_ne one_ne_zero))] at h
theorem w376406 (D : Derivation k K K) {S : Set K} {R : Subalgebra k K} (s : S ⊆ R) (h : ∀ a ∈ S, D a ∈ R) : ∀ a ∈ Algebra.adjoin k S, D a ∈ R := fun a m => by
  induction m using Algebra.adjoin_induction with
  | mem x m => exact h x m
  | algebraMap r => rw [D.map_algebraMap]; exact zero_mem _
  | add x y _ _ a b => rw [map_add]; exact add_mem a b
  | mul x y p q a b => rw [D.leibniz]; exact add_mem (mul_mem (Algebra.adjoin_le s p) b) (mul_mem (Algebra.adjoin_le s q) a)
theorem v449007 (D : Derivation k K K) {R : Subalgebra k K} {θ : K} (m : θ ∈ R) (g : Polynomial K) (h : ∀ n, D (g.coeff n) ∈ R) : D (g.eval θ) - g.derivative.eval θ * D θ ∈ R := by
  rw [Polynomial.derivative_eval, Polynomial.eval_eq_sum, Polynomial.sum, Polynomial.sum, map_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
  refine sum_mem fun n _ => mem_of_eq_of_mem ?_ (mul_mem (pow_mem m n) (h n))
  simp only [Derivation.leibniz, Derivation.leibniz_pow, smul_eq_mul, nsmul_eq_mul]
  ring
variable [Fintype σ] [DecidableEq σ] {u : σ → K} {i : σ}
open MvPolynomial in
theorem v236714 (d : w220459 k O u i) {p : MvPolynomial σ k} (n : p ≠ 0) : ∃ (a : ℕ) (q : MvPolynomial σ k), aeval u p = u i ^ a * aeval u q ∧ O.valuation (aeval u q) = 1 := by
  obtain ⟨a, p, z, rfl⟩ := WfDvdMonoid.max_power_factor n (X_prime (i := i)).irreducible
  refine ⟨a, p, by simp, ?_⟩
  have v := d.2.2 _ (mt X_dvd_iff_modMonomial_eq_zero.2 z) fun m => by
    obtain ⟨α, a, b⟩ := (mem_vars_iff_mem_support i).1 m
    exact mem_support_iff.1 a (coeff_modMonomial_of_le p (Finsupp.single_le_iff.2 (Nat.one_le_iff_ne_zero.2 (Finsupp.mem_support_iff.1 b))))
  rw [← divMonomial_add_modMonomial_single p i, map_add, ← v]
  refine O.valuation.map_add_eq_of_lt_right ?_
  rw [v, map_mul, map_mul, aeval_X]
  exact mul_lt_one_of_lt_of_le d.2.1 (w453556.W.w389279 d _)
theorem v121055 {O : ValuationSubring K} (o : w955610.Over k O) {S : Set K} (h : ∀ a ∈ S, a ∈ O) : ∀ a ∈ Algebra.adjoin k S, a ∈ O :=
  Algebra.adjoin_le (S := { O.toSubring with algebraMap_mem' := o }) h
theorem w050415 (d : w220459 k O u i) (o : w955610.Over k O) {D : σ → Derivation k K K} (f : w387038 u D) {θ : K} {χ : Polynomial (IntermediateField.adjoin k (range u))} (t : w862183 O θ χ)
    (top : IntermediateField.adjoin (IntermediateField.adjoin k (range u)) {θ} = ⊤) (T : Finset K) (hT : ∀ a ∈ T, a ∈ O) :
    ∃ A ⊇ T, ∀ a ∈ A, a ∈ O ∧ ∀ j, D j a ∈ Algebra.adjoin k (A : Set K) := by
  classical
  obtain ⟨B, hB⟩ : ∃ B : Set K, ∀ b, b ∈ B ↔ ∃ A : Finset K, b ∈ A ∧ ∀ a ∈ A, a ∈ O ∧ ∀ j, D j a ∈ Algebra.adjoin k (A : Set K) := ⟨{b | _}, fun _ => Iff.rfl⟩
  have w097175 : ∀ {A A' : Finset K}, A ⊆ A' → Algebra.adjoin k (A : Set K) ≤ Algebra.adjoin k (A' : Set K) := fun h => Algebra.adjoin_mono (Finset.coe_subset.2 h)
  have fin : ∀ T : Finset K, (∀ a ∈ T, a ∈ B) → ∃ A ⊇ T, ∀ a ∈ A, a ∈ O ∧ ∀ j, D j a ∈ Algebra.adjoin k (A : Set K) := fun T h => by
    choose! A a b using fun a m => (hB a).1 (h a m)
    exact ⟨T.biUnion A, fun x m => Finset.mem_biUnion.2 ⟨x, m, a x m⟩, fun x m => (Finset.mem_biUnion.1 m).elim fun y q => (b y q.1 x q.2).imp_right fun w j => w097175 (Finset.subset_biUnion_of_mem A q.1) (w j)⟩
  have add : ∀ T S : Finset K, (∀ a ∈ T, a ∈ B) → (∀ R : Subalgebra k K, ↑S ⊆ (R : Set K) → (∀ a ∈ T, a ∈ R ∧ ∀ j, D j a ∈ R) → (∀ a ∈ T, a ∈ O) → ∀ a ∈ S, a ∈ O ∧ ∀ j, D j a ∈ R) → ∀ a ∈ S, a ∈ B :=
    fun T S h w a m => by
      obtain ⟨A, s, q⟩ := fin T h
      exact (hB a).2 ⟨S ∪ A, Finset.mem_union_left _ m, Finset.forall_mem_union.2 ⟨w _ (fun x y => Algebra.subset_adjoin (Finset.mem_union_left _ y))
        (fun x y => ⟨Algebra.subset_adjoin (Finset.mem_union_right _ (s y)), fun j => w097175 Finset.subset_union_right ((q x (s y)).2 j)⟩) fun x y => (q x (s y)).1,
        fun x y => (q x y).imp_right fun z j => w097175 Finset.subset_union_right (z j)⟩⟩
  have cl : ∀ b ∈ Algebra.adjoin k B, b ∈ B := fun b m => by
    obtain ⟨T, s, m⟩ : ∃ T : Finset K, ↑T ⊆ B ∧ b ∈ Algebra.adjoin k (T : Set K) := by
      induction m using Algebra.adjoin_induction with
      | mem x m => exact ⟨{x}, by simpa using m, Algebra.subset_adjoin (by simp)⟩
      | algebraMap r => exact ⟨∅, by simp, algebraMap_mem _ r⟩
      | add x y _ _ a b => exact a.elim fun S a => b.elim fun T b => ⟨S ∪ T, by simp [a.1, b.1], add_mem (w097175 Finset.subset_union_left a.2) (w097175 Finset.subset_union_right b.2)⟩
      | mul x y _ _ a b => exact a.elim fun S a => b.elim fun T b => ⟨S ∪ T, by simp [a.1, b.1], mul_mem (w097175 Finset.subset_union_left a.2) (w097175 Finset.subset_union_right b.2)⟩
    exact add T {b} s (fun R _ h h' => by simpa using ⟨v121055 o h' b m, fun j => w376406 (D j) (fun a y => (h a y).1) (fun a y => (h a y).2 j) b m⟩) b (by simp)
  have w554971 : ∀ x, O.valuation x = 1 → x⁻¹ ∈ O := fun x v => (O.valuation_le_one_iff _).1 (by rw [map_inv₀, v, inv_one])
  have w845117 : ∀ (R : Subalgebra k K) j x, x⁻¹ ∈ R → D j x ∈ R → D j x⁻¹ ∈ R := fun R j x a b => (D j).leibniz_inv x ▸ mul_mem (neg_mem (pow_mem a 2)) b
  have inv : ∀ x ∈ Algebra.adjoin k B, O.valuation x = 1 → x⁻¹ ∈ Algebra.adjoin k B := fun x m v => Algebra.subset_adjoin
    (add {x} {x⁻¹} (by simpa using cl x m) (fun R s h _ => by simpa using ⟨w554971 x v, fun j => w845117 R j x (s (by simp)) ((h x (by simp)).2 j)⟩) _ (by simp))
  have ub : ∀ j, u j ∈ Algebra.adjoin k B := fun j => Algebra.subset_adjoin (add ∅ {u j} (by simp) (fun R _ _ _ => by
    simpa using ⟨(O.valuation_le_one_iff _).1 (by simpa using w453556.W.w389279 d (.X j)), fun l => by rw [f.dual]; split_ifs; exacts [one_mem _, zero_mem _]⟩) _ (by simp))
  have pb : ∀ p : MvPolynomial σ k, MvPolynomial.aeval u p ∈ Algebra.adjoin k B := fun p =>
    Algebra.adjoin_le (range_subset_iff.2 ub) ((Algebra.adjoin_range_eq_range_aeval k u).ge ⟨p, rfl⟩)
  have hF : ∀ x : IntermediateField.adjoin k (range u), (x : K) ∈ O → (x : K) ∈ Algebra.adjoin k B := fun x m => by
    obtain ⟨p, q, e⟩ := (IntermediateField.mem_adjoin_range_iff k u x).1 x.2
    rw [e] at m ⊢
    by_cases z : p = 0 ∨ q = 0
    · rcases z with rfl | rfl <;> simp
    obtain ⟨a, p, e1, v1⟩ := v236714 d (not_or.1 z).1
    obtain ⟨b, q, e2, v2⟩ := v236714 d (not_or.1 z).2
    have p0 := w453556.W.v585129 d
    rw [e1, e2] at m ⊢
    rw [← O.valuation_le_one_iff, map_div₀, map_mul, map_mul, v1, v2, mul_one, mul_one, map_pow, map_pow, div_le_one₀ (pow_pos p0 _), pow_le_pow_iff_right_of_lt_one₀ p0 d.2.1] at m
    rw [mul_div_mul_comm, div_eq_mul_inv, ← pow_sub₀ _ (d.1.1.ne_zero i) m, div_eq_mul_inv]
    exact mul_mem (pow_mem (ub i) _) (mul_mem (pb p) (inv _ (pb q) v2))
  refine fin T fun a m => cl a (v807956 t top (Algebra.adjoin k B).toSubring hF (fun t0 => Algebra.subset_adjoin ?_) inv a (hT a m))
  obtain ⟨-, e, c, v⟩ := t
  rw [← Polynomial.eval_map_algebraMap] at e v
  rw [← Polynomial.derivative_map] at v
  replace c : ∀ n, (χ.map (algebraMap _ K)).coeff n ∈ B := fun n => by rw [Polynomial.coeff_map]; exact cl _ (hF _ (c n))
  generalize χ.map (algebraMap _ K) = g at e c v
  refine add g.coeffs {θ, (g.derivative.eval θ)⁻¹} (fun a y => (Polynomial.mem_coeffs_iff.1 y).elim fun n w => w.2 ▸ c n) (fun R s h _ => ?_) θ (by simp)
  have cf : ∀ n, g.coeff n ∈ R ∧ ∀ j, D j (g.coeff n) ∈ R := fun n => (em (g.coeff n = 0)).elim (fun z => by simp [z]) fun z => h _ (Polynomial.coeff_mem_coeffs z)
  have s1 : θ ∈ R := s (by simp)
  have s2 : (g.derivative.eval θ)⁻¹ ∈ R := s (by simp)
  have dt : ∀ j, D j θ ∈ R := fun j => by
    have := mul_mem s2 (neg_mem (v449007 (D j) s1 g fun n => (cf n).2 j))
    rwa [e, map_zero, zero_sub, neg_neg, inv_mul_cancel_left₀ (O.valuation.ne_zero_iff.1 (v.trans_ne one_ne_zero))] at this
  simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq]
  refine ⟨⟨t0, dt⟩, w554971 _ v, fun j => w845117 R j _ s2 (w376406 (D j) (S := insert θ (range g.coeff)) (insert_subset s1 (range_subset_iff.2 fun n => (cf n).1))
    (forall_mem_insert.2 ⟨dt j, forall_mem_range.2 fun n => (cf n).2 j⟩) _ ?_)⟩
  rw [Polynomial.derivative_eval]
  exact sum_mem fun n _ => mul_mem (mul_mem (Algebra.subset_adjoin (.inr ⟨n, rfl⟩)) (natCast_mem _ n)) (pow_mem (Algebra.subset_adjoin (.inl rfl)) _)
theorem w001209 (fg : v021549 k K) (h : ∀ O, w220459 k O u i → ∃ h, O.valuation h = 1 ∧ ∀ O', w220459 k O' u i → O' = O ∨ O'.valuation h < 1) : {O | w220459 k O u i}.Finite := by
  refine {O | w220459 k O u i}.eq_empty_or_nonempty.elim (fun e => e ▸ finite_empty) fun ⟨O, d⟩ => ?_
  have := d.1.isAlgebraic_field
  have := IntermediateField.fg_top_iff.1 fg
  have := Algebra.EssFiniteType.of_comp k (IntermediateField.adjoin k (range u)) K
  have : Module.Finite (IntermediateField.adjoin k (range u)) K := Algebra.finite_of_essFiniteType_of_isAlgebraic
  exact finite_of_encard_le_coe (w453556.W.w361913 h)
omit [Fintype σ] [DecidableEq σ] in
open IntermediateField in
theorem w416336 (O : ValuationSubring K) {θ : K} (top : adjoin (adjoin k (range u)) {θ} = ⊤) : ∃ η ∈ O, ∀ S : Set K, η ∈ S → (∀ j, u j ∈ S) → adjoin k S = ⊤ := by
  have : ∀ S : Set K, θ ∈ adjoin k S → (∀ j, u j ∈ S) → adjoin k S = ⊤ := fun S a b => eq_top_iff.2 ((congrArg (restrictScalars k) top).ge.trans ((adjoin_adjoin_left k _ _).le.trans
    (adjoin_le_iff.2 (union_subset (range_subset_iff.2 fun j => subset_adjoin k S (b j)) (singleton_subset_iff.2 a)))))
  exact (O.mem_or_inv_mem θ).elim (fun m => ⟨θ, m, fun S a => this S (subset_adjoin k S a)⟩) fun m => ⟨_, m, fun S a => this S (inv_mem_iff.1 (subset_adjoin k S a))⟩
omit [Fintype σ] [Field K] in
theorem w823946 {w : σ → K} (h : ∀ j ≠ i, w j = u j) (a : K) : Function.update u i a = Function.update w i a := funext fun j => by
  by_cases e : j = i <;> simp [e, h]
end w258468.w119371.C
