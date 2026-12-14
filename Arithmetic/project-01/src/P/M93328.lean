import P.M93258
set_option autoImplicit false

noncomputable section
namespace w957154.w721713
open MvPolynomial w957154.K
variable {ι : Type} [Fintype ι] {p : Ideal (MvPolynomial ι ℂ)}

theorem w814753 (h : p.IsPrime) {P : MvPolynomial ι ℂ} (n : P ∉ p) : ∃ x : ι → ℂ, (∀ Q ∈ p, eval x Q = 0) ∧ eval x P ≠ 0 := by
  by_contra c
  exact n ((IsPrime.vanishingIdeal_zeroLocus (K := ℂ) p).le fun x m => by_contra fun z => c ⟨x, m, z⟩)

theorem w341332 {R T : Type} [CommRing R] [CommRing T] [IsDomain T] [Algebra ℂ R] [Algebra ℂ T] (g : R →ₐ[ℂ] T) {I : Ideal R}
    (e : RingHom.ker g = I) (h : ∀ t : T, IsAlgebraic g.range t) : Algebra.trdeg ℂ (R ⧸ I) = Algebra.trdeg ℂ T := by
  have : Algebra.IsAlgebraic g.range T := ⟨h⟩
  have := (faithfulSMul_iff_algebraMap_injective ℂ g.range).2 (RingHom.injective _)
  rw [← trdeg_add_eq ℂ g.range (A := T), trdeg_eq_zero (R := g.range), add_zero, ← (Ideal.quotientKerEquivRange g).trdeg_eq,
    (Ideal.quotientEquivAlgOfEq ℂ e).trdeg_eq]

theorem w853816 (h : p.IsPrime) {k : ℕ} (w627172 : Algebra.trdeg ℂ (MvPolynomial ι ℂ ⧸ p) = k) : ∃ y : Fin k → MvPolynomial ι ℂ,
    (∀ P, P ∈ (⊥ : Ideal _) ↔ bind₁ y P ∈ p) ∧ ∀ i, ∃ χ : Polynomial (MvPolynomial (Fin k) ℂ), χ.Monic ∧ χ.eval₂ (bind₁ y).toRingHom (X i) ∈ p := by
  obtain ⟨s, g, inj, int⟩ := exists_integral_inj_algHom_of_fg ℂ (MvPolynomial ι ℂ ⧸ p)
  have := w341332 g ((RingHom.injective_iff_ker_eq_bot g).1 inj) fun t => IsIntegral.isAlgebraic (by
    obtain ⟨χ, m, e⟩ := int t
    exact ⟨χ.map g.rangeRestrict.toRingHom, m.map _, by rw [Polynomial.eval₂_map]; exact e⟩)
  rw [(AlgEquiv.quotientBot ℂ _).trdeg_eq, w627172, MvPolynomial.trdeg_of_isDomain] at this
  obtain rfl : s = k := by simpa using this
  choose y hy using fun j => Ideal.Quotient.mk_surjective (g (X j))
  have e : (Ideal.Quotient.mkₐ ℂ p).comp (bind₁ y) = g := algHom_ext fun j => by simpa using hy j
  refine ⟨y, fun P => ?_, fun i => ?_⟩
  · rw [← Ideal.Quotient.eq_zero_iff_mem (I := p), Ideal.mem_bot, ← map_eq_zero_iff g inj, ← e]
    rfl
  · obtain ⟨χ, m, z⟩ := int (Ideal.Quotient.mk p (X i))
    refine ⟨χ, m, Ideal.Quotient.eq_zero_iff_mem.1 ?_⟩
    rw [Polynomial.hom_eval₂, ← z, ← e]
    rfl

section
variable {T : Type} {u f g : T → ℝ}
def w551701 (u f : T → ℝ) : Prop := ∃ C : ℕ, ∀ t, f t ≤ u t ^ C
theorem w551701.mono (h : w551701 u g) (l : ∀ t, f t ≤ g t) : w551701 u f := h.imp fun _ b t => (l t).trans (b t)
variable (two : ∀ t, 2 ≤ u t)
include two
theorem w551701.const (c : ℝ) : w551701 u fun _ => c := (pow_unbounded_of_one_lt c one_lt_two).imp fun n b t =>
  b.le.trans (pow_le_pow_left₀ zero_le_two (two t) n)
theorem w551701.add (a : w551701 u f) (b : w551701 u g) : w551701 u fun t => f t + g t := by
  obtain ⟨m, a⟩ := a
  obtain ⟨n, b⟩ := b
  refine ⟨m + n + 1, fun t => ?_⟩
  have o := one_le_two.trans (two t)
  have h1 := (a t).trans (pow_le_pow_right₀ o (m.le_add_right n))
  have h2 := (b t).trans (pow_le_pow_right₀ o (n.le_add_left m))
  rw [pow_succ]
  nlinarith [two t, one_le_pow₀ (n := m + n) o]
theorem w551701.mul (a : w551701 u f) (b : w551701 u g) (w586492 : ∀ t, 0 ≤ g t) : w551701 u fun t => f t * g t := by
  obtain ⟨m, a⟩ := a
  obtain ⟨n, b⟩ := b
  exact ⟨m + n, fun t => pow_add (u t) m n ▸ mul_le_mul (a t) (b t) (w586492 t) (pow_nonneg (zero_le_two.trans (two t)) _)⟩
theorem w551701.v078602 {J : Type} (s : Finset J) {F : J → T → ℝ} (h : ∀ j, w551701 u (F j)) : w551701 u fun t => ∑ j ∈ s, F j t := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using w551701.const two 0
  | insert a s n ih => simpa only [Finset.sum_insert n] using (h a).add two ih
theorem w551701.v185148 {μ : Type} {z : T → μ → ℂ} (h : ∀ j t, ‖z t j‖ ≤ u t) (c : MvPolynomial μ ℂ) : w551701 u fun t => ‖eval (z t) c‖ := by
  induction c using MvPolynomial.induction_on with
  | C a => simpa using w551701.const two ‖a‖
  | add a b ha hb => exact (ha.add two hb).mono fun t => by rw [map_add]; exact norm_add_le _ _
  | mul_X a j ha => simpa using ha.mul two ⟨1, fun t => (h j t).trans_eq (pow_one _).symm⟩ fun t => norm_nonneg (z t j)
end

theorem w318352 {χ : Polynomial ℂ} (m : χ.Monic) {a : ℂ} (h : χ.IsRoot a) : ‖a‖ ≤ ∑ j ∈ Finset.range χ.natDegree, ‖χ.coeff j‖ + 1 := by
  have := (h.norm_lt_cauchyBound m.ne_zero).le
  rw [Polynomial.cauchyBound, m.leadingCoeff, nnnorm_one, div_one] at this
  have l := this.trans (add_le_add_left (Finset.sup_le fun j o => Finset.single_le_sum (f := fun j => ‖χ.coeff j‖₊) (fun _ _ => zero_le) o) 1)
  simpa using NNReal.coe_le_coe.2 l

theorem w444372 (z : ι → ℂ) : 0 ≤ K.v728589 z := Finset.sum_nonneg fun _ _ => sq_nonneg _
theorem w127987 {μ : Type} [Fintype μ] {y : μ → MvPolynomial ι ℂ}
    (h : ∀ i, ∃ χ : Polynomial (MvPolynomial μ ℂ), χ.Monic ∧ χ.eval₂ (bind₁ y).toRingHom (X i) ∈ p) :
    ∃ C : ℝ, ∀ x : ι → ℂ, (∀ Q ∈ p, eval x Q = 0) → v208596 x ≤ C * v208596 (fun j => eval x (y j)) + C := by
  let z : {x : ι → ℂ // ∀ Q ∈ p, eval x Q = 0} → μ → ℂ := fun x j => eval x.1 (y j)
  have two : ∀ t, 2 ≤ 2 * (1 + K.v728589 (z t)) := fun t => by linarith [w444372 (z t)]
  have co : ∀ i, w551701 (fun t => 2 * (1 + K.v728589 (z t))) fun t => ‖t.1 i‖ := fun i => by
    obtain ⟨χ, m, e⟩ := h i
    refine ((w551701.v078602 two (Finset.range χ.natDegree) fun j => w551701.v185148 two (z := z) (fun j t => ?_) (χ.coeff j)).add two
      (w551701.const two 1)).mono fun t => ?_
    · have : ‖z t j‖ ^ 2 ≤ K.v728589 (z t) := Finset.single_le_sum (f := fun j => ‖z t j‖ ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ j)
      nlinarith [norm_nonneg (z t j)]
    · have r : (χ.map (eval (z t))).IsRoot (t.1 i) := by
        have := t.2 _ e
        rw [Polynomial.hom_eval₂, eval_X, show (eval t.1).comp (bind₁ y).toRingHom = eval (z t) from
          RingHom.ext fun P => aeval_bind₁ t.1 y P] at this
        rwa [Polynomial.IsRoot, Polynomial.eval_map]
      simpa only [m.natDegree_map, Polynomial.coeff_map] using w318352 (m.map _) r
  obtain ⟨C, hC⟩ := (w551701.const two 1).add two (w551701.v078602 two Finset.univ fun i => (co i).mul two (co i) fun t => norm_nonneg _)
  refine ⟨C, fun x m => ?_⟩
  have b := hC ⟨x, m⟩
  simp only [← pow_two] at b
  have p1 := w444372 (z ⟨x, m⟩)
  have l := Real.log_le_log (by linarith [w444372 x] : 0 < 1 + K.v728589 x) b
  rw [Real.log_pow, Real.log_mul two_ne_zero (by linarith)] at l
  have := Real.log_two_lt_d9
  show Real.log _ / 2 ≤ C * (Real.log (1 + K.v728589 (z ⟨x, m⟩)) / 2) + C
  nlinarith [Nat.cast_nonneg (α := ℝ) C]

omit [Fintype ι] in
theorem hom {A : Type} [CommRing A] [Algebra ℂ A] {P : MvPolynomial ι ℂ} {e : ℕ} (h : P.IsHomogeneous e) (c : A) (w : ι → A) :
    aeval (fun i => w i * c) P = aeval w P * c ^ e := by
  rw [aeval_def, aeval_def, eval₂_eq, eval₂_eq, Finset.sum_mul]
  refine Finset.sum_congr rfl fun d m => ?_
  simp only [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
  rw [← h (mem_support_iff.1 m), mul_assoc]
  simp [Finsupp.weight_apply, Finsupp.sum]
omit [Fintype ι] in
theorem w475112 (o : ι) (P : MvPolynomial ι ℂ) : ∃ (D : ℕ) (H : MvPolynomial ι ℂ), H.IsHomogeneous D ∧
    ∀ (A : Type) [CommRing A] (f : MvPolynomial ι ℂ →+* A), f (X o) = 1 → f H = f P := by
  refine ⟨P.totalDegree, ∑ m ∈ Finset.range (P.totalDegree + 1), X o ^ (P.totalDegree - m) * homogeneousComponent m P,
    IsHomogeneous.sum _ _ _ fun m h => ?_, fun A _ f e => ?_⟩
  · have := (isHomogeneous_X_pow (R := ℂ) o (P.totalDegree - m)).mul (homogeneousComponent_isHomogeneous m P)
    rwa [Nat.sub_add_cancel (Nat.lt_succ_iff.1 (Finset.mem_range.1 h))] at this
  · conv_rhs => rw [← sum_homogeneousComponent P]
    simp only [map_sum, map_mul, map_pow, e, one_pow, one_mul]

omit [Fintype ι] in
theorem slice (h : p.IsPrime) (hm : ∀ P ∈ p, ∀ m, homogeneousComponent m P ∈ p) {o : ι} (n : X o ∉ p) {r : ℕ}
    (w627172 : Algebra.trdeg ℂ (MvPolynomial ι ℂ ⧸ p) = (r + 1 : ℕ)) : ∃ q : Ideal (MvPolynomial ι ℂ), q.IsPrime ∧
      Algebra.trdeg ℂ (MvPolynomial ι ℂ ⧸ q) = r ∧ (∀ x : ι → ℂ, (∀ Q ∈ q, eval x Q = 0) ↔ (∀ Q ∈ p, eval x Q = 0) ∧ x o = 1) ∧
        ∀ m P, P.IsHomogeneous m → (P ∈ q ↔ P ∈ p) := by
  let j := (IsScalarTower.toAlgHom ℂ _ (FractionRing (MvPolynomial ι ℂ ⧸ p))).comp (Ideal.Quotient.mkₐ ℂ p)
  have w766485 : ∀ P, j P = 0 ↔ P ∈ p := fun P =>
    (map_eq_zero_iff _ (IsFractionRing.injective (MvPolynomial ι ℂ ⧸ p) _)).trans Ideal.Quotient.eq_zero_iff_mem
  have w271445 : j (X o) ≠ 0 := fun z => n ((w766485 _).1 z)
  obtain ⟨q, pr, one, hq⟩ : ∃ q : Ideal (MvPolynomial ι ℂ), q.IsPrime ∧ Ideal.Quotient.mk q (X o) = 1 ∧
      ∀ m P, P.IsHomogeneous m → (P ∈ q ↔ P ∈ p) := by
    refine ⟨RingHom.ker (aeval fun i => j (X i) * (j (X o))⁻¹), RingHom.ker_isPrime _, Ideal.Quotient.eq.2 ?_, fun m P hP => ?_⟩
    · rw [RingHom.mem_ker, map_sub, aeval_X, map_one, mul_inv_cancel₀ w271445, sub_self]
    · rw [RingHom.mem_ker, hom hP, mul_eq_zero_iff_right (pow_ne_zero _ (inv_ne_zero w271445)), ← w766485,
        show aeval (fun i => j (X i)) = j from algHom_ext fun i => aeval_X _ i]
  have cp : ∀ P, P ∈ p ↔ ∀ m, homogeneousComponent m P ∈ q := fun P =>
    ⟨fun a m => (hq m _ (homogeneousComponent_isHomogeneous m P)).2 (hm P a m), fun a => sum_homogeneousComponent P ▸
      sum_mem fun m _ => (hq m _ (homogeneousComponent_isHomogeneous m P)).1 (a m)⟩
  refine ⟨q, pr, ?_, fun x => ⟨fun a => ⟨fun Q m => a Q (sum_homogeneousComponent Q ▸ sum_mem fun i _ => (cp Q).1 m i), ?_⟩,
    fun a Q m => ?_⟩, hq⟩
  · let c := (Polynomial.CAlgHom (R := ℂ)).comp (Ideal.Quotient.mkₐ ℂ q)
    let φ : MvPolynomial ι ℂ →ₐ[ℂ] Polynomial (MvPolynomial ι ℂ ⧸ q) := aeval fun i => c (X i) * Polynomial.X
    have hφ : ∀ m P, P.IsHomogeneous m → φ P = Polynomial.C (Ideal.Quotient.mk q P) * Polynomial.X ^ m := fun m P hP => by
      rw [hom hP, show aeval (fun i => c (X i)) = c from algHom_ext fun i => aeval_X _ i]
      rfl
    have co : ∀ P m, (φ P).coeff m = Ideal.Quotient.mk q (homogeneousComponent m P) := fun P m => by
      conv_lhs => rw [← sum_homogeneousComponent P, map_sum, Polynomial.finsetSum_coeff]
      rw [Finset.sum_eq_single m (fun i _ e => by rw [hφ i _ (homogeneousComponent_isHomogeneous i P), Polynomial.coeff_C_mul_X_pow,
        ite_eq_right e.symm]) fun e => by rw [homogeneousComponent_eq_zero _ _ (by simpa using e), map_zero, Polynomial.coeff_zero],
        hφ m _ (homogeneousComponent_isHomogeneous m P), Polynomial.coeff_C_mul_X_pow, ite_eq_left rfl]
    have al : ∀ P, IsAlgebraic φ.range (φ P) := fun P => isAlgebraic_algebraMap (⟨φ P, P, rfl⟩ : φ.range)
    have w273546 : ∀ m : ℕ, IsAlgebraic φ.range (Polynomial.X ^ m : Polynomial (MvPolynomial ι ℂ ⧸ q)) := fun m => by
      simpa only [hφ m _ (isHomogeneous_X_pow o m), map_pow, one, one_pow, map_one, one_mul] using al (X o ^ m)
    have := w341332 φ (I := p) (Ideal.ext fun P => by
      simp only [RingHom.mem_ker, Polynomial.ext_iff, co, cp, Polynomial.coeff_zero, Ideal.Quotient.eq_zero_iff_mem]) fun t => by
        induction t using Polynomial.induction_on' with
        | add a b ha hb => exact ha.add hb
        | monomial m a =>
          obtain ⟨P, rfl⟩ := Ideal.Quotient.mk_surjective a
          obtain ⟨D, H, hH, e⟩ := w475112 o P
          rw [← Polynomial.C_mul_X_pow_eq_monomial]
          refine (IsAlgebraic.of_mul (mem_nonZeroDivisors_of_ne_zero (pow_ne_zero D Polynomial.X_ne_zero)) (w273546 D) ?_).mul (w273546 m)
          rw [mul_comm, ← e _ _ one, ← hφ D H hH]
          exact al H
    have _ := (faithfulSMul_iff_algebraMap_injective ℂ (MvPolynomial ι ℂ ⧸ q)).2 (RingHom.injective _)
    have _ := (faithfulSMul_iff_algebraMap_injective (MvPolynomial ι ℂ ⧸ q) (Polynomial (MvPolynomial ι ℂ ⧸ q))).2 Polynomial.C_injective
    rw [w627172, ← trdeg_add_eq ℂ (MvPolynomial ι ℂ ⧸ q), Polynomial.trdeg_of_isDomain, Nat.cast_add_one] at this
    exact (Cardinal.add_one_inj.1 this).symm
  · simpa [sub_eq_zero] using a (X o - 1) (Ideal.Quotient.eq.1 one)
  · obtain ⟨D, H, hH, e⟩ := w475112 o Q
    rw [← e ℂ (eval x) ((eval_X o).trans a.2)]
    exact a.1 H ((hq D H hH).1 (Ideal.Quotient.eq_zero_iff_mem.1 ((e _ _ one).trans (Ideal.Quotient.eq_zero_iff_mem.2 m))))

end w957154.w721713
