import Mathlib

set_option autoImplicit false
noncomputable section
namespace w803620.w670903.v593690
open MvPolynomial IntermediateField Set
variable {k R L σ σ' I : Type} [Field k] [Field R] [Field L]

theorem v387518 (V : ValuationSubring L) (f : R →+* L) : (V.comap f).valuation.IsEquiv (V.valuation.comap f) :=
  Valuation.isEquiv_iff_val_le_one.2 fun {a} => (ValuationSubring.valuation_le_one_iff _ a).trans (V.valuation_le_one_iff (f a)).symm
theorem int {A : Type} [CommRing A] {f : A →+* L} {V : ValuationSubring L} (h : ∀ a, f a ∈ V) {z : L} (i : f.IsIntegralElem z) : z ∈ V := by
  obtain ⟨p, m, e⟩ := i
  obtain ⟨y, t⟩ := IsIntegrallyClosed.isIntegral_iff.1 (show IsIntegral V z from ⟨p.map (f.codRestrict V h), m.map _, by rw [Polynomial.eval₂_map]; exact e⟩)
  exact t ▸ y.2
theorem w857491 {F : Type} [Field F] [Algebra F R] {h : R} (a : IsAlgebraic F h) (n : h ≠ 0) : ∃ d, ∀ (V : ValuationSubring R) γ, (∀ c, V.valuation (algebraMap F R c) < 1 → V.valuation (algebraMap F R c) ≤ γ) →
    V.valuation h < 1 → V.valuation h ^ d ≤ γ := by
  obtain ⟨p, p0, e⟩ := a
  refine ⟨p.natDegree, fun V γ c l => by_contra fun t => ?_⟩
  have z : ∀ j ∈ p.support, V.valuation (algebraMap F R (p.coeff j)) ≠ 0 := fun j m => (map_ne_zero _).2 ((map_ne_zero _).2 (Polynomial.mem_support_iff.1 m))
  have h0 := (map_ne_zero V.valuation).2 n
  have ne : ∀ i j, j ∈ p.support → i < j → V.valuation (algebraMap F R (p.coeff i) * h ^ i) ≠ V.valuation (algebraMap F R (p.coeff j) * h ^ j) := fun i j m s q => by
    obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_lt s
    rw [map_mul, map_mul, map_pow, map_pow, add_assoc, pow_add, mul_left_comm, mul_comm, mul_right_inj' (pow_ne_zero _ h0), mul_comm, ← add_assoc, ← div_eq_iff (z _ m), ← map_div₀, ← map_div₀] at q
    exact t ((pow_le_pow_right_of_le_one' l.le (le_trans (by omega) (Polynomial.le_natDegree_of_mem_supp _ m))).trans (q ▸ c _ (q ▸ pow_lt_one₀ zero_le l r.succ_ne_zero)))
  obtain ⟨j, m, s⟩ := p.support.exists_max_image (fun j => V.valuation (algebraMap F R (p.coeff j) * h ^ j)) (Polynomial.support_nonempty.2 p0)
  have := V.valuation.map_sum_eq_of_lt (f := fun j => algebraMap F R (p.coeff j) * h ^ j) m fun i o => by
    obtain ⟨o, q⟩ := Finset.mem_sdiff.1 o
    exact (s i o).lt_of_ne ((lt_or_gt_of_ne (Finset.notMem_singleton.1 q)).elim (ne i j m) fun w => (ne j i o w).symm)
  rw [show ∑ j ∈ p.support, algebraMap F R (p.coeff j) * h ^ j = 0 from Polynomial.eval₂_eq_sum.symm.trans e, map_zero, map_mul, map_pow] at this
  exact mul_ne_zero (z j m) (pow_ne_zero _ h0) this.symm
theorem w225675 {A : Type} [CommRing A] [IsDomain A] [IsIntegrallyClosed A] [Algebra A L] [FaithfulSMul A L] {π : A} (p : Prime π) {r : ℕ} {z : L} (i : IsIntegral A (π ^ r • z))
    (h : ∀ V : ValuationSubring L, (∀ a, ¬ π ∣ a → V.valuation (algebraMap A L a) = 1) → V.valuation (algebraMap A L π) < 1 → z ∈ V) : IsIntegral A z := by
  have j := FaithfulSMul.algebraMap_injective A L
  have := (Ideal.span_singleton_prime p.ne_zero).2 p
  let _ := (IsLocalization.lift (S := Localization.AtPrime (Ideal.span {π})) (M := (Ideal.span {π}).primeCompl) (g := algebraMap A L) fun y =>
    IsUnit.mk0 _ ((map_ne_zero_iff _ j).2 fun t => y.2 (t ▸ zero_mem _))).toAlgebra
  have : IsScalarTower A (Localization.AtPrime (Ideal.span {π})) L := .of_algebraMap_eq fun a => (IsLocalization.lift_eq _ a).symm
  obtain ⟨s, i'⟩ := IsIntegral.exists_multiple_integral_of_isLocalization (Rₘ := Localization.AtPrime (Ideal.span {π})) (Ideal.span {π}).primeCompl z (by_contra fun n => by
    have : IsIntegrallyClosedIn (integralClosure (Localization.AtPrime (Ideal.span {π})) L).toSubring L := inferInstanceAs (IsIntegrallyClosedIn (integralClosure _ L) L)
    obtain ⟨V, a, b⟩ := Subring.exists_le_valuationSubring_of_isIntegrallyClosedIn (R := (integralClosure (Localization.AtPrime (Ideal.span {π})) L).toSubring) n
    have m : ∀ x, algebraMap (Localization.AtPrime (Ideal.span {π})) L x ∈ V := fun x => a isIntegral_algebraMap
    have m' : ∀ x, algebraMap A L x ∈ V := fun x => IsScalarTower.algebraMap_apply A (Localization.AtPrime (Ideal.span {π})) L x ▸ m _
    rcases ((V.valuation_le_one_iff _).2 (m' π)).eq_or_lt with e | e
    · have := (V.valuation_le_one_iff _).2 (int m' i)
      rw [Algebra.smul_def, map_mul, map_pow, map_pow, e, one_pow, one_mul] at this
      exact b ((V.valuation_le_one_iff _).1 this)
    · exact b (h V (fun x t => (congrArg _ (IsScalarTower.algebraMap_apply A (Localization.AtPrime (Ideal.span {π})) L x)).trans ((V.valuation_eq_one_iff ⟨_, m _⟩).1
        ((IsLocalization.map_units (Localization.AtPrime (Ideal.span {π})) (⟨x, mt Ideal.mem_span_singleton.1 t⟩ : (Ideal.span {π}).primeCompl)).map ((algebraMap _ L).codRestrict V m)))) e))
  let _ := FractionRing.liftAlgebra A L
  have f := IsFractionRing.injective A (FractionRing A)
  have w837908 := (map_ne_zero_iff _ f).2 (pow_ne_zero r p.ne_zero)
  have w662402 : IsIntegral (FractionRing A) z := by
    have := (i.tower_top (A := FractionRing A)).smul (algebraMap A (FractionRing A) (π ^ r))⁻¹
    rwa [← algebraMap_smul (FractionRing A) (π ^ r), inv_smul_smul₀ w837908] at this
  have co : ∀ a : A, a ≠ 0 → IsIntegral A (a • z) → ∀ l, ∃ (b : A) (m : ℕ), algebraMap A (FractionRing A) b = (minpoly (FractionRing A) z).coeff l * algebraMap A _ (a ^ m) := fun a n t l => ⟨(minpoly A (a • z)).coeff l, (minpoly (FractionRing A) z).natDegree - l, by
    rw [← Polynomial.coeff_map, ← minpoly.isIntegrallyClosed_eq_field_fractions' (FractionRing A) t, ← algebraMap_smul (FractionRing A) a,
      IsIntegrallyClosed.minpoly_smul ((map_ne_zero_iff _ f).2 n) w662402, Polynomial.coeff_scaleRoots, map_pow]⟩
  obtain ⟨q, e, -, m⟩ := Polynomial.lifts_and_degree_eq_and_monic ((Polynomial.lifts_iff_coeff_lifts (f := algebraMap A (FractionRing A)) _).2 fun l => by
    obtain ⟨b, m, e⟩ := co _ (pow_ne_zero r p.ne_zero) i l
    obtain ⟨b', m', e'⟩ := co s (fun t => s.2 (t ▸ zero_mem _)) i' l
    rw [← pow_mul] at e
    obtain ⟨c, rfl⟩ := p.pow_dvd_of_dvd_mul_right (a := b) (r * m) (fun t => s.2 (Ideal.mem_span_singleton.2 (p.dvd_of_dvd_pow (n := m') t)))
      ⟨b', f (by rw [map_mul, map_mul, e, e']; ring)⟩
    exact ⟨c, mul_left_cancel₀ ((map_ne_zero_iff _ f).2 (pow_ne_zero (r * m) p.ne_zero)) (by rw [← map_mul, e, mul_comm])⟩) (minpoly.monic w662402)
  exact ⟨q, m, by rw [← Polynomial.aeval_def, ← Polynomial.aeval_map_algebraMap (FractionRing A), e, minpoly.aeval]⟩

variable [Algebra k R] [Algebra k L] {V O : ValuationSubring R} {u : σ → R} {o : σ}
variable (k) in
def w950745 (V : ValuationSubring R) (u : σ → R) (o : σ) : Prop := V.valuation (u o) < 1 ∧ ∀ Q : MvPolynomial σ k, ¬ X o ∣ Q → V.valuation (aeval u Q) = 1
theorem v253188 {P : MvPolynomial σ k} (n : P ≠ 0) (h : o ∉ P.vars) : ¬ X o ∣ P := by
  rintro ⟨Q, rfl⟩
  obtain ⟨m, t⟩ := ne_zero_iff.1 (right_ne_zero_of_mul n)
  exact h ((mem_vars_iff_mem_support o).2 ⟨_, mem_support_iff.2 ((coeff_X_mul m o Q).trans_ne t), by simp⟩)
theorem w455305 (l : V.valuation (u o) < 1) (h : ∀ Q : MvPolynomial σ k, Q ≠ 0 → o ∉ Q.vars → V.valuation (aeval u Q) = 1) (P : MvPolynomial σ k) : aeval u P ∈ V :=
  eval₂_mem (fun m t => (V.valuation_le_one_iff _).1 (by simpa using (h (C (P.coeff m)) (C_ne_zero.2 (mem_support_iff.1 t)) (by simp)).le)) fun j => (V.valuation_le_one_iff _).1
    ((eq_or_ne o j).elim (fun t => t ▸ l.le) fun t => by simpa using (h (X j) (X_ne_zero j) (by simpa using t)).le)
theorem v413562 (l : V.valuation (u o) < 1) (h : ∀ Q : MvPolynomial σ k, Q ≠ 0 → o ∉ Q.vars → V.valuation (aeval u Q) = 1) : w950745 k V u o := ⟨l, fun Q d => by
  have e := h _ (mt X_dvd_iff_modMonomial_eq_zero.2 d) fun t => by
    obtain ⟨s, p, q⟩ := (mem_vars_iff_mem_support o).1 t
    exact mem_support_iff.1 p (coeff_modMonomial_of_le _ (Finsupp.single_le_iff.2 (Nat.one_le_iff_ne_zero.2 (Finsupp.mem_support_iff.1 q))))
  rw [← Q.divMonomial_add_modMonomial_single o, map_add, Valuation.map_add_eq_of_lt_right, e]
  rw [e, map_mul, map_mul, aeval_X]
  exact (mul_le_of_le_one_right' ((V.valuation_le_one_iff _).2 (w455305 l h _))).trans_lt l⟩
theorem w950745.v509008 (g : w950745 k V u o) (P : MvPolynomial σ k) : aeval u P ∈ V := w455305 g.1 (fun _ n h => g.2 _ (v253188 n h)) P
theorem w950745.w865992 (g : w950745 k V u o) (n : u o ≠ 0) {a : R} (m : a ∈ adjoin k (range u)) (h : a ∈ V) : ∃ P Q : MvPolynomial σ k, ¬ X o ∣ Q ∧ a * aeval u Q = aeval u P := by
  obtain ⟨A, B, rfl⟩ := (mem_adjoin_range_iff k u a).1 m
  by_cases z : A = 0 ∨ B = 0
  · exact ⟨0, 1, X_prime.not_dvd_one, by rcases z with z | z <;> simp [z]⟩
  obtain ⟨p, A, a, rfl⟩ := WfDvdMonoid.max_power_factor (not_or.1 z).1 (X_prime (i := o)).irreducible
  obtain ⟨q, B, b, rfl⟩ := WfDvdMonoid.max_power_factor (not_or.1 z).2 (X_prime (i := o)).irreducible
  have y := zero_lt_iff.2 ((map_ne_zero V.valuation).2 n)
  rw [← V.valuation_le_one_iff] at h
  simp only [map_div₀, map_mul, map_pow, aeval_X, g.2 A a, g.2 B b, mul_one] at h
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le ((pow_le_pow_iff_right_of_lt_one₀ y g.1).1 ((div_le_one₀ (pow_pos y _)).1 h))
  have : aeval u B ≠ 0 := (map_ne_zero V.valuation).1 ((g.2 B b).trans_ne one_ne_zero)
  refine ⟨X o ^ r * A, B, b, ?_⟩
  simp only [map_mul, map_pow, aeval_X, pow_add]
  field_simp
theorem w950745.val (g : w950745 k V u o) {a : R} {P Q : MvPolynomial σ k} (q : ¬ X o ∣ Q) (e : a * aeval u Q = aeval u P) : V.valuation a = V.valuation (aeval u P) := by
  rw [← e, map_mul, g.2 Q q, mul_one]
theorem w950745.v121055 (g : w950745 k O u o) (g' : w950745 k V u o) (n : u o ≠ 0) {a : R} (m : a ∈ adjoin k (range u)) (h : a ∈ O) : a ∈ V := by
  obtain ⟨P, Q, q, e⟩ := g.w865992 n m h
  exact (V.valuation_le_one_iff _).1 ((g'.val q e).le.trans ((V.valuation_le_one_iff _).2 (g'.v509008 P)))
theorem w950745.w908866 (g : w950745 k V u o) (n : u o ≠ 0) {a : R} (m : a ∈ adjoin k (range u)) (h : V.valuation a < 1) : V.valuation a ≤ V.valuation (u o) := by
  obtain ⟨P, Q, q, e⟩ := g.w865992 n m ((V.valuation_le_one_iff _).1 h.le)
  rw [g.val q e] at h ⊢
  obtain ⟨P, rfl⟩ : X o ∣ P := by_contra fun t => h.ne (g.2 P t)
  rw [map_mul, map_mul, aeval_X]
  exact mul_le_of_le_one_right' ((V.valuation_le_one_iff _).2 (g.v509008 P))
theorem w950745.w107538 (g : w950745 k V u o) (n : u o ≠ 0) (δ : Derivation k R R) (d : ∀ j, δ (u j) ∈ V) {a : R} (m : a ∈ adjoin k (range u)) (h : a ∈ V) : δ a ∈ V := by
  have p : ∀ P : MvPolynomial σ k, δ (aeval u P) ∈ V := fun P => by
    induction P using MvPolynomial.induction_on with
    | C c => simp
    | add _ _ a b => simpa using add_mem a b
    | mul_X P j a => simpa using add_mem (mul_mem (g.v509008 P) (d j)) (mul_mem (g.v509008 (X j)) a)
  obtain ⟨P, Q, q, e⟩ := g.w865992 n m h
  have := (V.valuation_le_one_iff _).2 (sub_mem (p P) (mul_mem h (p Q)))
  rwa [← e, δ.leibniz, smul_eq_mul, smul_eq_mul, add_sub_cancel_left, map_mul, g.2 Q q, one_mul, V.valuation_le_one_iff] at this
theorem w950745.v888293 {W : ValuationSubring L} {U : σ' → L} {e : σ → σ'} (j : Function.Injective e) (f : R →ₐ[k] L) (h : ∀ x, U (e x) = f (u x)) (g : w950745 k W U (e o)) : w950745 k (W.comap (f : R →+* L)) u o := by
  have c := v387518 W (f : R →+* L)
  have l := g.1
  rw [h] at l
  refine v413562 (c.lt_one_iff_lt_one.2 l) fun Q n t => c.eq_one_iff_eq_one.2 ?_
  have v : e o ∉ (rename e Q).vars := fun s => by
    obtain ⟨x, a, b⟩ := mem_vars_rename e Q s
    exact t (j b ▸ a)
  have := g.2 (rename e Q) (v253188 (fun z => n (rename_injective e j (z.trans (map_zero _).symm))) v)
  rw [aeval_rename, show U ∘ e = fun x => f (u x) from funext h, ← comp_aeval_apply] at this
  exact this

theorem v122109 [Fintype I] {A : Type} [CommRing A] {U : σ' → L} {e : I → σ → σ'} {o' : σ'} {ι : I → R →ₐ[k] L} {Φ : A →+* L} {M : A →+* R} {s : I → R → A} {ρ : MvPolynomial σ' k →+* A} {φ : σ' → σ}
    (b : IsTranscendenceBasis k u) (iU : AlgebraicIndependent k U) (g : w950745 k O u o) (w430807 : ∀ i, e i o = o') (w094317 : ∀ i x, U (e i x) = ι i (u x)) (w607904 : ∀ i x, φ (e i x) = x)
    (w230795 : Function.Injective Φ) (s1 : ∀ i a, Φ (s i a) = ι i a) (s2 : ∀ i a, M (s i a) = a) (r1 : ∀ P, Φ (ρ P) = aeval U P) (r2 : ∀ P, M (ρ P) = aeval (u ∘ φ) P)
    {h : R} (h1 : IsIntegral (O.comap (algebraMap (adjoin k (range u)) R)) h) (h2 : O.valuation h = 1) (h3 : ∀ V, w950745 k V u o → V = O ∨ V.valuation h < 1)
    {x : A} (hx : x ∈ Subring.closure (⋃ i, range (s i))) (H : ∀ W, w950745 k W U o' → (∀ i, W.comap (ι i : R →+* L) = O) → Φ x ∈ W) : M x ∈ O := by
  classical
  let _ := (aeval U : MvPolynomial σ' k →ₐ[k] L).toRingHom.toAlgebra
  have : FaithfulSMul (MvPolynomial σ' k) L := (faithfulSMul_iff_algebraMap_injective _ _).2 iU
  have n := b.1.ne_zero o
  have w113447 : ∀ x ∈ Subring.closure (⋃ i, range (s i)), ∃ (D : MvPolynomial σ' k) (r : ℕ), O.valuation (M (ρ D)) = 1 ∧ IsIntegral (MvPolynomial σ' k) ((X o' ^ r * D) • Φ x) := fun x m => by
    induction m using Subring.closure_induction with
    | mem x m =>
      obtain ⟨i, a, rfl⟩ := mem_iUnion.1 m
      let _ := (aeval u : MvPolynomial σ k →ₐ[k] R).toRingHom.toAlgebra
      obtain ⟨Q, q, t⟩ := ((b.isAlgebraic.isAlgebraic a).of_ringHom_of_comp_eq (R := MvPolynomial σ k) b.1.aevalEquiv (RingHom.id R) b.1.aevalEquiv.surjective (fun _ _ t => t)
        (RingHom.ext fun P => b.1.algebraMap_aevalEquiv P)).exists_integral_multiple
      obtain ⟨r, Q, d, rfl⟩ := WfDvdMonoid.max_power_factor q (X_prime (i := o)).irreducible
      have c : ∀ P : MvPolynomial σ k, aeval U (rename (e i) P) = ι i (aeval u P) := fun P => by rw [aeval_rename, comp_aeval_apply]; exact congrArg (aeval · P) (funext (w094317 i))
      refine ⟨rename (e i) Q, r, by rw [r2, aeval_rename, show (u ∘ φ) ∘ e i = u from funext fun x => congrArg u (w607904 i x), g.2 Q d], ?_⟩
      rw [s1, ← w430807 i, ← rename_X, ← map_pow, ← map_mul, Algebra.smul_def, show algebraMap _ L _ = _ from c _, ← map_mul]
      exact t.map_of_comp_eq (rename (e i) : _ →ₐ[k] _).toRingHom (ι i : R →+* L) (RingHom.ext c)
    | zero => exact ⟨1, 0, by simp, by simpa using isIntegral_zero⟩
    | one => exact ⟨1, 0, by simp, by simpa using isIntegral_one⟩
    | add x y _ _ p q =>
      obtain ⟨⟨D, r, a, c⟩, D', r', a', c'⟩ := And.intro p q
      refine ⟨D * D', r + r', by rw [map_mul, map_mul, map_mul, a, a', mul_one], ?_⟩
      rw [pow_add, mul_mul_mul_comm, map_add, smul_add, mul_smul _ _ (Φ y), mul_comm, mul_smul]
      exact (c.smul _).add (c'.smul _)
    | neg x _ p => exact p.imp fun D t => t.imp fun r t => ⟨t.1, by rw [map_neg, smul_neg]; exact t.2.neg⟩
    | mul x y _ _ p q =>
      obtain ⟨⟨D, r, a, c⟩, D', r', a', c'⟩ := And.intro p q
      refine ⟨D * D', r + r', by rw [map_mul, map_mul, map_mul, a, a', mul_one], ?_⟩
      rw [pow_add, mul_mul_mul_comm, map_mul, ← smul_mul_smul_comm]
      exact c.mul c'
  obtain ⟨d, hd⟩ := w857491 (b.isAlgebraic_field.isAlgebraic h) ((map_ne_zero O.valuation).1 (h2.trans_ne one_ne_zero))
  obtain ⟨D, r, a, c⟩ := w113447 x hx
  obtain ⟨D', r', a', c'⟩ := w113447 ((∏ i, s i h) ^ (d * r)) (pow_mem (prod_mem fun i _ => Subring.subset_closure (mem_iUnion_of_mem i (mem_range_self (f := s i) h))) _)
  obtain ⟨q, m, z⟩ := w225675 (X_prime (i := o')) (r := r + r') (z := Φ (ρ D * x * (ρ D' * (∏ i, s i h) ^ (d * r)))) (by
    have := c.mul c'
    rwa [mul_smul, mul_smul, smul_mul_smul_comm, ← pow_add, Algebra.smul_def D, Algebra.smul_def D', show algebraMap _ L D = _ from (r1 D).symm, show algebraMap _ L D' = _ from (r1 D').symm,
      ← map_mul, ← map_mul, ← map_mul] at this) fun W w247127 w187560 => by
    have w : w950745 k W U o' := ⟨(congrArg _ (aeval_X U o')).symm.trans_lt w187560, w247127⟩
    have gi := fun i => w950745.v888293 (Function.LeftInverse.injective (w607904 i)) (ι i) (w094317 i) (w430807 i ▸ w)
    have hi : ∀ i, ι i h ∈ W := fun i => int (V := W.comap (ι i : R →+* L)) (fun a => g.v121055 (gi i) n a.1.2 a.2) h1
    simp only [map_mul, map_pow, map_prod, r1, s1]
    by_cases t : ∀ i, W.comap (ι i : R →+* L) = O
    · exact mul_mem (mul_mem (w.v509008 D) (H W w t)) (mul_mem (w.v509008 D') (pow_mem (prod_mem fun i _ => hi i) _))
    obtain ⟨i, t⟩ := not_forall.1 t
    have l := hd _ _ (fun c => (gi i).w908866 n c.2) ((h3 _ (gi i)).resolve_left t)
    have y : ι i (h ^ d / u o) ∈ W := (ValuationSubring.valuation_le_one_iff (W.comap (ι i : R →+* L)) _).1 (by rw [map_div₀, map_pow]; exact div_le_one_of_le₀ l zero_le)
    have := mul_mem (mul_mem (int w.v509008 c) (pow_mem y r)) (mul_mem (w.v509008 D') (pow_mem (prod_mem (t := Finset.univ.erase i) fun i _ => hi i) (d * r)))
    refine mem_of_eq_of_mem ?_ this
    have := iU.ne_zero o'
    rw [Algebra.smul_def, show algebraMap _ L (X o' ^ r * D) = aeval U (X o' ^ r * D) from rfl, map_mul, map_pow, aeval_X, map_div₀, map_pow, ← w094317, w430807, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i),
      mul_pow, div_pow, pow_mul]
    field_simp
  have := (O.valuation_le_one_iff _).2 (int (f := M.comp ρ) (fun P => by rw [RingHom.comp_apply, r2, ← aeval_rename]; exact g.v509008 _) ⟨q, m, (Polynomial.hom_eval₂ q ρ M _).symm.trans
    ((congrArg M (w230795 ((Polynomial.hom_eval₂ q ρ Φ _).trans ((congrArg (Polynomial.eval₂ · _ q) (RingHom.ext r1)).trans (z.trans (map_zero Φ).symm))))).trans (map_zero M))⟩)
  simpa [map_prod, s2, h2, a, a'] using this

theorem w401430 {Ω : Type} [Field Ω] [Algebra Ω R] [Algebra Ω L] [Fintype I] [DecidableEq I] (ι : I → R →ₐ[Ω] L)
    (h : ∀ (κ : Type) (ψ : κ → R), LinearIndependent Ω ψ → LinearIndependent Ω fun J : I → κ => ∏ i, ι i (ψ (J i))) :
    ∃ (A : Type) (_ : CommRing A) (Φ : A →+* L) (M : A →+* R) (s : I → R →+* A), Function.Injective Φ ∧ (∀ i a, Φ (s i a) = ι i a) ∧ ∀ i a, M (s i a) = a := by
  let Φ := PiTensorProduct.liftAlgHom ((MultilinearMap.mkPiAlgebra Ω I L).compLinearMap fun i => (ι i).toLinearMap) (by simp) fun x y => by simp [Finset.prod_mul_distrib]
  let M := PiTensorProduct.liftAlgHom (MultilinearMap.mkPiAlgebra Ω I R) (by simp) fun x y => by simp [Finset.prod_mul_distrib]
  let b := Basis.piTensorProduct fun _ : I => Module.Free.chooseBasis Ω R
  have e : ∀ f, Φ (PiTensorProduct.tprod Ω f) = ∏ i, ι i (f i) := fun f => PiTensorProduct.lift.tprod f
  have e' : ∀ f, M (PiTensorProduct.tprod Ω f) = ∏ i, f i := fun f => PiTensorProduct.lift.tprod f
  refine ⟨_, inferInstance, Φ.toRingHom, M.toRingHom, fun i => (PiTensorProduct.singleAlgHom (R := Ω) (A := fun _ : I => R) i).toRingHom,
    Φ.toLinearMap.injective_of_linearIndependent b.span_eq ?_, fun i a => (e (Pi.mulSingle i a)).trans ?_, fun i a => (e' (Pi.mulSingle i a)).trans (Fintype.prod_pi_mulSingle' i a)⟩
  · convert h _ _ (Module.Free.chooseBasis Ω R).linearIndependent using 1
    exact funext fun J => (congrArg Φ (Basis.piTensorProduct_apply _ J)).trans (e _)
  · rw [Finset.prod_eq_single i (fun j _ n => by rw [Pi.mulSingle_eq_of_ne n, map_one]) (by simp), Pi.mulSingle_eq_same]

theorem tow [Fintype I] {S : Set L} {θ : I → L} {p : L → Prop} (b : ∀ a ∈ adjoin k S, p a)
    (s : ∀ i (E : IntermediateField k L), adjoin k S ≤ E → (∀ a ∈ E, p a) → ∀ a ∈ adjoin E {θ i}, p a) : ∀ a ∈ adjoin k (S ∪ range θ), p a := by
  classical
  suffices H : ∀ t : Finset I, ∀ a ∈ adjoin k (S ∪ θ '' t), p a by simpa using H Finset.univ
  intro t
  induction t using Finset.induction_on with
  | empty => simpa using b
  | insert i t _ ih =>
    rw [Finset.coe_insert, image_insert_eq, union_insert, ← union_singleton, ← adjoin_adjoin_left]
    exact s i _ (adjoin.mono _ _ _ subset_union_left) ih
theorem all {Ω : Type} [Field Ω] [Algebra Ω R] [Algebra Ω L] [Algebra k Ω] [IsScalarTower k Ω R] [IsScalarTower k Ω L] (i₀ : I) {ι : I → R →ₐ[Ω] L} (h : ⨆ i, (ι i).fieldRange = ⊤)
    {θ : R} (t : adjoin (adjoin k (range u)) {θ} = ⊤) {E : IntermediateField k L} (a : ∀ i x, ι i (u x) ∈ E) (b : ∀ i, ι i θ ∈ E) (z : L) : z ∈ E := by
  have c : ∀ i y, ι i y ∈ E := fun i y => (adjoin_le_iff (T := E.comap ((ι i).restrictScalars k)) |>.2 (union_subset (range_subset_iff.2 (a i)) (singleton_subset_iff.2 (b i))))
    ((adjoin_adjoin_left k (range u) {θ}).le (t.ge (mem_top (x := y))))
  exact (h.ge.trans (iSup_le (a := E.toSubfield.toIntermediateField fun w => (ι i₀).commutes w ▸ c i₀ _) fun i _ m => m.elim fun y w => w ▸ c i y)) (mem_top (x := z))
end w803620.w670903.v593690
