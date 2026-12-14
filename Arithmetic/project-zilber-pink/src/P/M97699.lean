import P.M75453

set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace w399838.K.w415322
open MvPolynomial Matrix Set Function UniqueFactorizationMonoid
variable {k σ τ ι : Type} [Field k] {r e e' d h R : ℕ} {P Q : Ideal (MvPolynomial σ k)} {f : MvPolynomial σ k}

def w856118 (P : Ideal (MvPolynomial σ k)) (e : ℕ) : Ideal (MvPolynomial σ k) := .span {f ∈ P | f.totalDegree ≤ e}
theorem v164742 : w856118 P e ≤ P := Ideal.span_le.2 fun _ a => a.1
theorem w620866 (a : P ≤ Q) (b : e ≤ e') : w856118 P e ≤ w856118 Q e' := Ideal.span_mono fun _ c => ⟨a c.1, c.2.trans b⟩
def w328453 (P : Ideal (MvPolynomial σ k)) (r e : ℕ) : Prop := P.IsPrime ∧ ∃ (y : Fin r → MvPolynomial σ k) (ι : Type) (_ : Fintype ι)
  (b : ι → MvPolynomial σ k), Fintype.card ι ≤ e ∧ (∀ i, (y i).totalDegree ≤ 1) ∧ (∀ i, (b i).totalDegree ≤ e) ∧
    (∀ c : MvPolynomial (Fin r) k, aeval y c ∈ P → c = 0) ∧ ∀ g : MvPolynomial σ k, ∃ c : ι → MvPolynomial (Fin r) k,
      (∀ i, (c i).totalDegree ≤ g.totalDegree) ∧ g - ∑ i, aeval y (c i) * b i ∈ w856118 P e
theorem w328453.mono (a : w328453 P r e) (l : e ≤ e') : w328453 P r e' := let ⟨p, y, ι, i, b, h1, h2, h3, h4, h5⟩ := a
  ⟨p, y, ι, i, b, h1.trans l, h2, fun i => (h3 i).trans l, h4, fun g => (h5 g).imp fun _ => .imp_right (w620866 le_rfl l ·)⟩
theorem w543149 [Fintype σ] : w328453 (⊥ : Ideal (MvPolynomial σ k)) (Fintype.card σ) 1 :=
  ⟨Ideal.isPrime_bot, X ∘ (Fintype.equivFin σ).symm, Unit, inferInstance, 1, le_rfl, fun _ => (totalDegree_X _).le, fun _ => by simp,
    fun c z => rename_injective _ (Fintype.equivFin σ).symm.injective ((AlgHom.congr_fun (algHom_ext fun i => by simp) c).trans
      (z.trans (map_zero _).symm)), fun g => ⟨fun _ => rename (Fintype.equivFin σ) g, fun _ => totalDegree_rename_le _ _, by
        simp [bind₁_rename, comp_assoc]⟩⟩
theorem w246688 {ν : MvPolynomial τ k} (n : ν ≠ 0) : (factors ν).card ≤ ν.totalDegree := by
  refine le_trans ?_ (totalDegree_le_of_dvd_of_isDomain (factors_prod n).dvd n)
  have := prime_of_factor (a := ν)
  generalize factors ν = s at this
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    have p := this a (Multiset.mem_cons_self a s)
    replace this := fun x m => this x (Multiset.mem_cons_of_mem m)
    rw [Multiset.prod_cons, totalDegree_mul_of_isDomain p.ne_zero (Multiset.prod_ne_zero_of_prime s this), Multiset.card_cons, add_comm]
    refine add_le_add (Nat.pos_of_ne_zero fun z => ?_) (ih this)
    rw [totalDegree_eq_zero_iff_eq_C.1 z] at p
    exact p.not_unit ((C_ne_zero.1 p.ne_zero).isUnit.map C)
theorem w313671 (A B : Type) [CommRing A] [CommRing B] [IsDomain A] [IsDomain B] [CharZero A] [IsIntegrallyClosed A] [Algebra A B]
    [FaithfulSMul A B] [Module.Finite A B] : ∃ T : B →ₗ[A] FractionRing A, (∀ x, (∀ y, T (x * y) = 0) → x = 0) ∧
      ∀ g, ∃ n : ℕ, T g = algebraMap A _ (n * -(minpoly A g).nextCoeff) := by
  let := FractionRing.liftAlgebra A (FractionRing B)
  have := FractionRing.isScalarTower_liftAlgebra A (FractionRing B)
  have : Module.Finite (FractionRing A) (FractionRing B) := inferInstance
  refine ⟨(Algebra.trace (FractionRing A) (FractionRing B)).restrictScalars A ∘ₗ (IsScalarTower.toAlgHom A B _).toLinearMap,
    fun x z => by_contra fun n => ?_, fun g => ⟨_, (trace_eq_finrank_mul_minpoly_nextCoeff _ (algebraMap B _ g)).trans (by
      rw [minpoly.isIntegrallyClosed_eq_field_fractions _ _ (Algebra.IsIntegral.isIntegral (R := A) g),
        Polynomial.nextCoeff_map (IsFractionRing.injective A _), map_mul, map_natCast, map_neg])⟩⟩
  obtain ⟨a, a0, y, e⟩ := (Algebra.IsAlgebraic.isAlgebraic (R := A) x).exists_nonzero_dvd (mem_nonZeroDivisors_of_ne_zero n)
  have : Algebra.trace (FractionRing A) (FractionRing B) (algebraMap B _ (x * y)) = 0 := z y
  rw [← e, ← IsScalarTower.algebraMap_apply, IsScalarTower.algebraMap_apply A (FractionRing A), Algebra.trace_algebraMap] at this
  exact smul_ne_zero Module.finrank_pos.ne' ((map_ne_zero_iff _ (IsFractionRing.injective A _)).2 a0) this
variable [CharZero k]
theorem v233583 (p : P.IsPrime) [Fintype ι] {y : τ → MvPolynomial σ k} {b : ι → MvPolynomial σ k} (h3 : ∀ i, (b i).totalDegree ≤ e)
    (h4 : ∀ c : MvPolynomial τ k, aeval y c ∈ P → c = 0) (h5 : ∀ g : MvPolynomial σ k, ∃ c : ι → MvPolynomial τ k,
      (∀ i, (c i).totalDegree ≤ g.totalDegree) ∧ g - ∑ i, aeval y (c i) * b i ∈ w856118 P e) : ∃ (B : Type) (_ : CommRing B) (_ : IsDomain B)
    (_ : Algebra (MvPolynomial τ k) B) (φ : MvPolynomial σ k →+* B), Surjective φ ∧ RingHom.ker φ = P ∧
      (∀ c : MvPolynomial τ k, algebraMap _ _ c = φ (aeval y c)) ∧ FaithfulSMul (MvPolynomial τ k) B ∧ Module.Finite (MvPolynomial τ k) B ∧
      (∀ x, ∃ c : ι → MvPolynomial τ k, x = ∑ j, c j • φ (b j)) ∧ ∀ g l,
        ((minpoly (MvPolynomial τ k) (φ g)).coeff l).totalDegree ≤ Fintype.card ι * (g.totalDegree + e) := by
  obtain ⟨B, _, _, φ, f1, rfl⟩ : ∃ (B : Type) (_ : CommRing B) (_ : IsDomain B) (φ : MvPolynomial σ k →+* B), Surjective φ ∧
    RingHom.ker φ = P := ⟨_, _, inferInstance, Ideal.Quotient.mk P, Ideal.Quotient.mk_surjective, Ideal.mk_ker⟩
  let := (φ.comp (aeval (R := k) y).toRingHom).toAlgebra
  have := (faithfulSMul_iff_algebraMap_injective (MvPolynomial τ k) B).2 ((injective_iff_map_eq_zero _).2 h4)
  choose c c1 c2 using h5
  replace c2 : ∀ g, φ g = ∑ j, c g j • φ (b j) := fun g => ((RingHom.sub_mem_ker_iff φ).1 (v164742 (c2 g))).trans (by
    simp only [map_sum, map_mul]; rfl)
  have s : ∀ x, ∃ c : ι → MvPolynomial τ k, x = ∑ j, c j • φ (b j) := f1.forall.2 fun g => ⟨_, c2 g⟩
  exact ⟨B, _, inferInstance, _, φ, f1, rfl, fun _ => rfl, this, .of_surjective (Fintype.linearCombination _ fun j => φ (b j)) fun x =>
    (s x).imp fun _ => Eq.symm, s, fun g => v182749 (M := of fun i => c (g * b i)) (b := fun j => φ (b j)) (fun z => (s 1).elim fun a q =>
      one_ne_zero (q.trans (Finset.sum_eq_zero fun j _ => smul_eq_zero_of_right _ (congrFun z j))))
        (fun i => (map_mul φ _ _).symm.trans (c2 (g * b i))) fun i j => (c1 _ j).trans (w224598 le_rfl (h3 i))⟩
variable [Finite σ]
theorem v791119 (a : w328453 P r e) (n : f ∉ P) (t : f.totalDegree ≤ e) (w694113 : 3 ≤ e) : (Ideal.span {f} ⊔ P).minimalPrimes.ncard ≤ e ^ 4 ∧
    ∀ Q ∈ (Ideal.span {f} ⊔ P).minimalPrimes, ∃ r', r = r' + 1 ∧ w328453 Q r' (e ^ 4) := by
  classical
  obtain ⟨p, y, ι, _, b, h1, h2, h3, h4, h5⟩ := a
  obtain ⟨B, _, _, _, φ, f1, rfl, ha, _, _, s, m⟩ := v233583 p h3 h4 h5
  have := isNoetherianRing_of_surjective _ _ φ f1
  obtain ⟨n0, q⟩ := w487219 (A := MvPolynomial (Fin r) k) (f := φ f) n
  replace m := (m f 0).trans (Nat.mul_le_mul h1 (add_le_add t le_rfl))
  have l : e * (e * (e + e)) + e ≤ e ^ 4 := by nlinarith [Nat.mul_le_mul w694113 (le_refl (e * e * e)), Nat.mul_le_mul w694113 w694113]
  rw [← Ideal.comap_map_of_surjective' φ f1, Ideal.map_span, image_singleton, Ideal.comap_minimalPrimes_eq_of_surjective f1]
  have w379032 := Ideal.finite_minimalPrimes_of_isNoetherianRing _ (.span {φ f})
  refine ⟨(ncard_image_le w379032).trans ((ncard_eq_toFinset_card _ w379032).trans_le ((Finset.card_le_mul_card_image_of_maps_to
    (f := Ideal.comap (algebraMap (MvPolynomial (Fin r) k) _)) (t := (factors _).toFinset.image fun π => .span {π}) (fun Q u =>
      let ⟨π, a, e⟩ := q Q (w379032.mem_toFinset.1 u); Finset.mem_image.2 ⟨π, Multiset.mem_toFinset.2 a, e.symm⟩) e fun I _ =>
        (w700363 s I _ fun Q u => ⟨(w379032.mem_toFinset.1 (Finset.mem_filter.1 u).1).1.1, (Finset.mem_filter.1 u).2⟩).trans h1).trans
          ((Nat.mul_le_mul_left e (Finset.card_image_le.trans ((Multiset.toFinset_card_le _).trans ((w246688 n0).trans m)))).trans
            (le_of_add_le_left l)))), ?_⟩
  rintro _ ⟨Q, u, rfl⟩
  obtain ⟨π, a, w⟩ := q Q u
  replace w : ∀ c, aeval y c ∈ Q.comap φ ↔ π ∣ c := fun c => (congrArg (· ∈ Q) (ha c)).to_iff.symm.trans
    ((SetLike.ext_iff.1 w c).trans Ideal.mem_span_singleton)
  replace m := (totalDegree_le_of_dvd_of_isDomain (dvd_of_mem_factors a) n0).trans m
  replace a := prime_of_factor π a
  obtain _ | r := r
  · rw [eq_C_of_isEmpty π] at a
    exact (a.not_unit ((C_ne_zero.1 a.ne_zero).isUnit.map C)).elim
  obtain ⟨z, w617143, w020316, w209388⟩ := w381272 a.ne_zero a.not_unit
  have := u.1.1
  have l' := (add_le_add (m.trans (Nat.le_mul_of_pos_left _ (by omega))) le_rfl).trans l
  refine ⟨r, rfl, inferInstance, fun i => aeval y (z i), ι × Fin π.totalDegree, inferInstance, fun i => y 0 ^ (i.2 : ℕ) * b i.1, by
    rw [Fintype.card_prod, Fintype.card_fin]; exact (Nat.mul_le_mul h1 m).trans (le_of_add_le_left l), fun i => (w250676 h2 _).trans (w617143 i),
      fun i => (w224598 ((totalDegree_pow _ _).trans ((Nat.mul_le_mul i.2.2.le (h2 0)).trans_eq (mul_one _))) (h3 _)).trans l',
        fun c v => w020316 c ((w _).1 (by rwa [comp_aeval_apply])), fun g => ?_⟩
  obtain ⟨c, c1, c2⟩ := h5 g
  choose c' w915672 x w905775 using fun i => w209388 (c i)
  refine ⟨fun i => c' i.1 i.2, fun i => (w915672 _ _).trans (c1 _), ?_⟩
  convert add_mem (w620866 (Ideal.ker_le_comap φ (K := Q)) (le_of_add_le_right l) c2)
    (Ideal.mul_mem_right (∑ i, aeval y (x i) * b i) _ (Ideal.subset_span ⟨(w π).2 dvd_rfl, (w250676 h2 π).trans (le_of_add_le_left l')⟩)) using 1
  simp only [Finset.mul_sum, ← mul_assoc, ← map_mul, ← w905775]
  simp only [map_sub, map_sum, map_mul, map_pow, aeval_X, comp_aeval_apply z, sub_mul, Finset.sum_sub_distrib, Finset.sum_mul,
    Fintype.sum_prod_type, sub_add_sub_cancel]
theorem v113546 {T : Set (MvPolynomial σ k)} (a : w328453 P r e) (t : ∀ f ∈ T, f.totalDegree ≤ e) (w694113 : 3 ≤ e) :
    (Ideal.span T ⊔ P).minimalPrimes.ncard ≤ e ^ 8 ^ r ∧ ∀ Q ∈ (Ideal.span T ⊔ P).minimalPrimes, ∃ r' ≤ r, w328453 Q r' (e ^ 8 ^ r) := by
  classical
  induction r using Nat.strong_induction_on generalizing e P with | _ r ih
  by_cases z : Ideal.span T ≤ P
  · have := a.1
    rw [sup_eq_right.2 z, Ideal.minimalPrimes_eq_subsingleton_self, ncard_singleton]
    exact ⟨Nat.one_le_pow _ _ (by omega), fun Q u => ⟨r, le_rfl, u ▸ a.mono (Nat.le_self_pow (by positivity) e)⟩⟩
  obtain ⟨f, m, n⟩ := not_subset.1 (Ideal.span_le.not.1 z)
  obtain ⟨s1, s2⟩ := v791119 a n (t f m) w694113
  have w379032 := Ideal.finite_minimalPrimes_of_isNoetherianRing (MvPolynomial σ k)
  have c : ∀ q ∈ (Ideal.span T ⊔ P).minimalPrimes, ∃ Q ∈ (Ideal.span {f} ⊔ P).minimalPrimes, q ∈ (Ideal.span T ⊔ Q).minimalPrimes :=
    fun q u => have := u.1.1
      (Ideal.exists_minimalPrimes_le ((sup_le_sup_right (Ideal.span_mono (singleton_subset_iff.2 m)) P).trans u.1.2)).imp fun Q v =>
        ⟨v.1, ⟨this, sup_le (le_sup_left.trans u.1.2) v.2⟩, fun _ w => u.2 ⟨w.1, (sup_le_sup_left (le_sup_right.trans v.1.1.2) _).trans w.2⟩⟩
  obtain _ | r := r
  · rw [eq_empty_of_forall_notMem fun q u => (c q u).elim fun Q v => (s2 Q v.1).elim fun _ w => by omega]
    simp
  have l := Nat.le_self_pow four_ne_zero e
  replace ih := fun Q u => ih r r.lt_succ_self (P := Q) ((s2 Q u).elim fun _ w => Nat.succ.inj w.1 ▸ w.2) (fun f m => (t f m).trans l) (w694113.trans l)
  have b : e ^ 4 * (e ^ 4) ^ 8 ^ r ≤ e ^ 8 ^ (r + 1) := by
    rw [← pow_mul, ← pow_add]
    exact Nat.pow_le_pow_right (by omega) (by have := Nat.one_le_pow r 8 (by omega); omega)
  refine ⟨le_trans ?_ b, fun q u => (c q u).elim fun Q v => ((ih Q v.1).2 q v.2).imp fun _ w => ⟨w.1.trans r.le_succ, w.2.mono
    ((Nat.le_mul_of_pos_left _ (by omega)).trans b)⟩⟩
  rw [ncard_eq_toFinset_card _ (w379032 _)] at s1 ⊢
  exact (Finset.card_le_card fun q u => Finset.mem_biUnion.2 ((c q ((w379032 _).mem_toFinset.1 u)).imp fun Q v => ⟨(w379032 _).mem_toFinset.2 v.1,
    (w379032 _).mem_toFinset.2 v.2⟩)).trans ((Finset.card_biUnion_le_card_mul _ _ _ fun Q u => (ncard_eq_toFinset_card _ (w379032 _)).symm.trans_le
      (ih Q ((w379032 _).mem_toFinset.1 u)).1).trans (Nat.mul_le_mul_right _ s1))
variable (k) in
def v268372 (R h : ℕ) : Prop := ∀ (σ μ ν : Type) [Fintype σ] [Fintype ν] (M : Matrix μ ν (MvPolynomial σ k)), Fintype.card σ ≤ R →
  Fintype.card ν ≤ R → (∀ i j, (M i j).totalDegree ≤ R) → ∀ x, M *ᵥ x = 0 →
    x ∈ Submodule.span (MvPolynomial σ k) {y | M *ᵥ y = 0 ∧ ∀ j, (y j).totalDegree ≤ h}
omit [Finite σ] in
theorem w744033 (K : v268372 k R h) (a : w328453 P r e) (r1 : r ≤ R) (r2 : e * (e + e + e) ≤ R) : P = w856118 P (h + e) := le_antisymm (fun g u => by
  obtain ⟨p, y, ι, _, b, h1, h2, h3, h4, h5⟩ := a
  obtain ⟨B, _, _, _, φ, f1, rfl, ha, _, _, s, m⟩ := v233583 p h3 h4 h5
  obtain ⟨T, t1, t2⟩ := w313671 (MvPolynomial (Fin r) k) B
  choose n hn using t2
  obtain ⟨M, m1, w066881⟩ : ∃ M : Matrix ι ι (MvPolynomial (Fin r) k), (∀ j i, (M j i).totalDegree ≤ R) ∧
      ∀ j i, T (φ (b i) * φ (b j)) = algebraMap _ _ (M j i) := ⟨of fun j i => _, fun j i =>
    (w224598 ((congrArg totalDegree (map_natCast (C : k →+* _) _).symm).trans (totalDegree_C _)).le (totalDegree_neg _).le).trans (by
      rw [zero_add, Polynomial.nextCoeff]
      split_ifs
      exacts [by simp, (map_mul φ _ _ ▸ m (b i * b j) _ :).trans ((Nat.mul_le_mul h1 (add_le_add (w224598 (h3 i) (h3 j)) le_rfl)).trans r2)]), fun j i => hn _⟩
  have q : ∀ c, M *ᵥ c = 0 ↔ φ (∑ i, aeval y (c i) * b i) = 0 := fun c => by
    have : ∀ j, T (φ (∑ i, aeval y (c i) * b i) * φ (b j)) = algebraMap _ _ ((M *ᵥ c) j) := fun j => by
      simp only [mulVec, dotProduct, map_sum, map_mul, Finset.sum_mul, ← w066881, ← ha, mul_comm (T _), ← Algebra.smul_def, smul_mul_assoc, map_smul]
    refine ⟨fun z => t1 _ fun x => ?_, fun z => funext fun j => IsFractionRing.injective _ (FractionRing _) (by
      rw [← this, z, zero_mul, map_zero, Pi.zero_apply, map_zero])⟩
    obtain ⟨a, rfl⟩ := s x
    simp only [Finset.mul_sum, mul_smul_comm, map_sum T, map_smul, this, z, Pi.zero_apply, map_zero, smul_zero, Finset.sum_const_zero]
  obtain ⟨c, -, w⟩ := h5 g
  have v := K _ _ _ M ((Fintype.card_fin r).trans_le r1) (h1.trans (((Nat.le_mul_self e).trans (Nat.mul_le_mul_left e le_add_self)).trans r2)) m1 c
    ((q c).2 (((RingHom.ker φ).sub_mem_iff_right u).1 (v164742 w)))
  refine (Submodule.sub_mem_iff_left _ ?_).1 (w620866 le_rfl le_add_self w)
  clear w
  induction v using Submodule.span_induction with
  | mem x v => exact Ideal.subset_span ⟨(q x).1 v.1, totalDegree_finsetSum_le fun i _ => w224598 ((w250676 h2 _).trans (v.2 i)) (h3 i)⟩
  | zero => simp
  | add _ _ _ _ p q => simpa only [Pi.add_apply, map_add, add_mul, Finset.sum_add_distrib] using add_mem p q
  | smul a _ _ p => simpa only [Pi.smul_apply, smul_eq_mul, map_mul, mul_assoc, Finset.mul_sum] using Ideal.mul_mem_left _ (aeval y a) p) v164742

end w399838.K.w415322
