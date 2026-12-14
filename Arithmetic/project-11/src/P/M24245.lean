module
public import P.M71027

@[expose] public section

open Module IntermediateField
open scoped WithZero NNReal
noncomputable section
namespace w563048.V

variable {k F k' E k'' G : Type} [Field k] [IsAlgClosed k] [Field F] [Algebra k F] [w523590 k F] [Field k']
  [IsAlgClosed k'] [Field E] [Algebra k' E] [w523590 k' E] [Field k''] [IsAlgClosed k''] [Field G]
  [Algebra k'' G] [w523590 k'' G]
open Polynomial

omit [w523590 k F] in
theorem w760400 (P : v921748 k F) (p : F[X]) (y : F) {γ : ℤᵐ⁰}
    (h : ∀ c : k, P.1 (p.eval (algebraMap k F c * y)) ≤ γ) (j : ℕ) : P.1 (p.coeff j * y ^ j) ≤ γ := by
  let W : Submodule k F :=
    { carrier := {z | P.1 z ≤ γ}
      add_mem' a b := P.1.map_add_le a b
      zero_mem' := by simp
      smul_mem' c z hz := by
        rcases eq_or_ne c 0 with rfl | hc
        · simp
        · simpa [Algebra.smul_def, P.2.2 c hc] using hz }
  refine (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff W _).1 fun l hl => ?_
  have : ∑ i ∈ Finset.range (p.natDegree + 1), monomial i (l (p.coeff i * y ^ i)) = 0 :=
    Polynomial.funext fun c => by
      rw [eval_zero, ← (Submodule.mem_dualAnnihilator l).1 hl _ (h c), eval_eq_sum_range (p := p),
        map_sum, eval_finsetSum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [eval_monomial, mul_comm, ← smul_eq_mul, ← map_smul, Algebra.smul_def, mul_pow, map_pow,
        mul_left_comm]
  have := congrArg (coeff · j) this
  simp only [finsetSum_coeff, coeff_monomial, Finset.sum_ite_eq', Finset.mem_range, coeff_zero] at this
  split_ifs at this with c
  · exact this
  · rw [coeff_eq_zero_of_natDegree_lt (by omega), zero_mul, map_zero]

variable (m : v838904 k F k' E) {P : v921748 k F}

omit [IsAlgClosed k] [w523590 k F] [IsAlgClosed k'] [w523590 k' E] in
theorem w516317 : letI := m.φ.toAlgebra; finrank F E = m.v957260 := by
  let _ := m.φ.toAlgebra
  exact Algebra.finrank_eq_of_equiv_equiv m.φ.rangeRestrictFieldEquiv (RingEquiv.refl E) rfl

theorem w481568 : letI := m.φ.toAlgebra; FiniteDimensional F E := by
  let _ := m.φ.toAlgebra
  exact finite_of_finrank_pos (w516317 m ▸ m.v625252)

omit [IsAlgClosed k] [w523590 k F] [IsAlgClosed k'] [w523590 k' E] in
theorem w115749 (f g : E) : m.v558972 (f * g) = m.v558972 f * m.v558972 g := map_mul _ f g

theorem w320395 {f : E} (h : f ≠ 0) : m.v558972 f ≠ 0 := by
  let _ := m.φ.toAlgebra
  have := w481568 m
  exact Algebra.norm_ne_zero_iff.2 h

theorem w882155 {Q : v921748 k' E} {a : F} (h : Q.1 (m.φ a) < 1) : (m.v163401 Q).1 a < 1 := by
  rcases eq_or_ne a 0 with rfl | a0
  · simp
  rw [← v921748.v456744 _ ((_root_.map_ne_zero _).2 a0), m.w732177] at h
  exact (v921748.v456744 _ a0).1 ((mul_pos_iff_of_pos_left (m.w126749 Q)).1 h)

theorem w545563 {f : E} (hf : ∀ Q, m.v163401 Q = P → Q.1 f ≤ 1) :
    P.1 (m.v558972 f) ≤ 1 ∧ ∀ Q, m.v163401 Q = P → Q.1 f < 1 → P.1 (m.v558972 f) < 1 := by
  let _ := m.φ.toAlgebra
  have := w481568 m
  let O := P.1.valuationSubring
  let _ := (m.φ.comp O.subtype).toAlgebra
  have : IsScalarTower O F E := .of_algebraMap_eq fun _ => rfl
  let A : Subalgebra k' E := { (m.φ.comp O.subtype).range.toSubsemiring with
    algebraMap_mem' a := ⟨⟨algebraMap k F (m.σ.symm a), (P.w866371 _).1 (P.w621130 _).ge⟩,
      (m.comm _).trans (by simp)⟩ }
  let _ : Algebra O A := (m.φ.comp O.subtype).rangeRestrict.toAlgebra
  have : IsScalarTower O A E := .of_algebraMap_eq fun _ => rfl
  have : Algebra.IsIntegral O A :=
    Algebra.isIntegral_of_surjective (m.φ.comp O.subtype).rangeRestrict_surjective
  have hi : IsIntegral O f := isIntegral_trans f (w842835 A
    (fun Q h => hf Q (m.w007417 fun a ha => h _ ⟨⟨a, ha⟩, rfl⟩))
    ⟨m.φ P.u, ⟨⟨_, (P.w866371 _).1 (zero_le_one.trans P.w622521.2.1.ge)⟩, rfl⟩, w148549.2 fun ⟨a, ha⟩ => by
      obtain ⟨Q, rfl⟩ := m.w195690 P
      exact (m.w126749 Q).ne ((Q.w621130 a).symm.trans (congrArg _ ha))⟩)
  have e : P.1 (m.v558972 f) = P.1 ((minpoly O f).coeff 0 : F) ^ finrank F⟮f⟯ E := by
    have hi' := Algebra.IsIntegral.isIntegral (R := F) f
    rw [v838904.v558972, Algebra.norm_eq_norm_adjoin, ← adjoin.powerBasis_gen hi',
      Algebra.PowerBasis.norm_gen_eq_coeff_zero_minpoly, adjoin.powerBasis_gen, minpoly_gen,
      minpoly.isIntegrallyClosed_eq_field_fractions' F hi]
    simp
  refine ⟨e ▸ pow_le_one' ((minpoly O f).coeff 0).2 _, fun Q hQ h => ?_⟩
  rw [e]
  refine pow_lt_one' (hQ ▸ w882155 m ?_) finrank_pos.ne'
  have := congrArg (aeval f) (minpoly O f).X_mul_divX_add
  rw [minpoly.aeval, map_add, map_mul, aeval_X, aeval_C, add_eq_zero_iff_neg_eq] at this
  change Q.1 (algebraMap O E _) < 1
  rw [← this, Valuation.map_neg, map_mul]
  refine mul_lt_one_of_lt_of_le h ?_
  rw [aeval_eq_sum_range]
  refine Valuation.map_sum_le _ fun i _ => ?_
  rw [Algebra.smul_def, map_mul, map_pow]
  exact mul_le_one' (((m.v109832 Q P).2 hQ _).2 ((minpoly O f).divX.coeff i).2)
    (pow_le_one' (hf Q hQ) _)

theorem w195194 {f : E} (hf : ∀ Q, m.v163401 Q = P → Q.1 f = 1) : P.1 (m.v558972 f) = 1 := by
  obtain ⟨Q, hQ⟩ := m.w195690 P
  have w085608 : f ≠ 0 := fun e => by simpa [e] using hf Q hQ
  have : P.1 (m.v558972 f) * P.1 (m.v558972 f⁻¹) = 1 := by
    rw [← map_mul, ← w115749, mul_inv_cancel₀ w085608, v838904.v558972, map_one, map_one]
  exact (w545563 m fun Q h => (hf Q h).le).1.antisymm (this.ge.trans
    (mul_le_of_le_one_right' (w545563 m fun Q h => by simp [hf Q h]).1))

theorem w679043 (P : v921748 k F) : ∑ Q ∈ (m.w467770 P).toFinset, m.e Q = m.v957260 :=
  (finsum_mem_eq_finite_toFinset_sum _ (m.w467770 P)).symm.trans (m.w239548 P)

theorem w164565 (P : v921748 k F) (f : E) :
    P.v121985 (m.v558972 f) = ∑ Q ∈ (m.w467770 P).toFinset, Q.v121985 f := by
  classical
  let _ := m.φ.toAlgebra
  have := w481568 m
  rcases eq_or_ne f 0 with rfl | w085608
  · simp [v838904.v558972, v921748.v121985]
  set S := (m.w467770 P).toFinset
  have hS : ∀ {Q}, Q ∈ S ↔ m.v163401 Q = P := (m.w467770 P).mem_toFinset
  choose t ht using fun Q => approx S 0 fun Q' => if Q = Q' then -1 else 0
  simp only [Pi.zero_apply, sub_zero] at ht
  have t0 : ∀ Q ∈ S, t Q ≠ 0 := fun Q h e =>
    WithZero.exp_ne_zero ((ht Q Q h).symm.trans (by rw [e, map_zero]))
  have pr : ∀ (a : v921748 k' E → ℤ), ∀ T ⊆ S, ∏ Q ∈ T, t Q ^ a Q ≠ 0 ∧
      P.v121985 (m.v558972 (∏ Q ∈ T, t Q ^ a Q)) = ∑ Q ∈ T, a Q * P.v121985 (m.v558972 (t Q)) ∧
      ∀ Q' ∈ S, Q'.v121985 (∏ Q ∈ T, t Q ^ a Q) = ∑ Q ∈ T, if Q = Q' then a Q else 0 := fun a T hT => by
    induction T using Finset.induction_on with
    | empty => simp [v838904.v558972, v921748.v121985]
    | insert Q T h ih =>
      obtain ⟨i0, w674330, w399631⟩ := ih ((Finset.subset_insert _ _).trans hT)
      have n := zpow_ne_zero (a Q) (t0 Q (hT (Finset.mem_insert_self _ _)))
      simp only [Finset.prod_insert h, Finset.sum_insert h]
      refine ⟨mul_ne_zero n i0, ?_, fun Q' h' => ?_⟩
      · rw [w115749, P.v232594 (w320395 m n) (w320395 m i0), w674330, ← P.w674486]
        exact congrArg (P.v121985 · + _) (map_zpow' (Algebra.norm F) Algebra.norm_inv _ _)
      · rw [Q'.v232594 n i0, w399631 Q' h', Q'.w674486, v921748.v121985, ht Q Q' h']
        split_ifs <;> simp
  have key : ∀ f ≠ 0, P.v121985 (m.v558972 f) = ∑ Q ∈ S, Q.v121985 f * P.v121985 (m.v558972 (t Q)) := fun f w085608 => by
    obtain ⟨i0, w674330, w399631⟩ := pr (·.v121985 f) S subset_rfl
    have := w195194 m (P := P) (f := f / ∏ Q ∈ S, t Q ^ Q.v121985 f) fun Q h => by
      rw [map_div₀, Q.w719894 w085608, Q.w719894 i0, w399631 Q (hS.2 h), Finset.sum_ite_eq', if_pos (hS.2 h),
        div_self WithZero.exp_ne_zero]
    rw [← div_mul_cancel₀ f i0, w115749, P.v232594 (w320395 m (div_ne_zero w085608 i0)) (w320395 m i0), w674330,
      v921748.v121985, this, div_mul_cancel₀ f i0]
    simp
  have k := key _ ((_root_.map_ne_zero m.φ).2 P.w622521.2.2)
  rw [show m.v558972 (m.φ P.u) = _ from Algebra.norm_algebraMap P.u, w516317, ← zpow_natCast, P.w674486,
    P.w622521.2.1, mul_one, ← w679043 m P, Finset.sum_congr rfl fun Q h =>
      show Q.v121985 (m.φ P.u) * _ = m.e Q * P.v121985 (m.v558972 (t Q)) by
        rw [v838904.e, hS.1 h]] at k
  have one : ∀ Q ∈ S, 1 ≤ P.v121985 (m.v558972 (t Q)) := fun Q h =>
    (P.v456744 (w320395 m (t0 Q h))).2 ((w545563 m fun Q' h' => by
      rw [ht Q Q' (hS.2 h'), ← WithZero.exp_zero, WithZero.exp_le_exp]
      split_ifs <;> simp).2 Q (hS.1 h) (by
      rw [ht Q Q h, if_pos rfl, ← WithZero.exp_zero, WithZero.exp_lt_exp]; simp))
  have := (Finset.sum_eq_sum_iff_of_le fun Q h =>
    le_mul_of_one_le_right (m.w126749 Q).le (one Q h)).1 k
  rw [key f w085608]
  exact Finset.sum_congr rfl fun Q h => by
    rw [mul_left_cancel₀ (m.w126749 Q).ne' ((this Q h).symm.trans (mul_one _).symm), mul_one]

theorem w344048 {f : E} (hf : ∀ Q, m.v163401 Q = P → Q.1 f ≤ 1) : ∃ χ : k[X], χ.Monic ∧
    χ.natDegree = m.v957260 ∧ (∀ c, χ.eval c = P.ev (m.v558972 (m.φ (algebraMap k F c) - f))) ∧
    ∀ c (n : ℕ), (∀ c', P.1 (m.v558972 (m.φ (algebraMap k F c' * P.u + algebraMap k F c) - f)) ≤
      WithZero.exp (-n : ℤ)) → (X - C c) ^ n ∣ χ := by
  let _ := m.φ.toAlgebra
  have := w481568 m
  let p := (Algebra.lmul F E f).charpoly
  have ev : ∀ x, p.eval x = m.v558972 (m.φ x - f) := fun x => by
    rw [LinearMap.eval_charpoly, ← (Algebra.lmul F E).commutes, ← map_sub]
    rfl
  have w220534 : ∀ c, P.1 (algebraMap k F c) ≤ 1 := fun c => (P.w866371 _).1 (P.w621130 _).ge
  obtain ⟨q, w087246, w105579, w358612⟩ := lifts_and_natDegree_eq_and_monic
    (f := P.1.valuationSubring.subtype) ((lifts_iff_coeff_lifts p).2 fun j => ⟨⟨_, show P.1 (p.coeff j) ≤ 1 by
      simpa only [one_pow, mul_one] using w760400 P p 1 (fun c => by
        rw [ev, mul_one, m.comm]
        exact (w545563 m fun Q h => Q.1.map_sub_le ((Q.w866371 _).1 (Q.w621130 _).ge)
          (hf Q h)).1) j⟩, rfl⟩) (LinearMap.charpoly_monic _)
  obtain ⟨ρ, hρ⟩ := P.w465004
  have r : ∀ c, ρ ⟨_, w220534 c⟩ = c := fun c => (hρ _).trans (P.w362701 (by simp))
  refine ⟨q.map ρ, w358612.map ρ, by rw [w358612.natDegree_map, w105579, LinearMap.charpoly_natDegree, w516317],
    fun c => ?_, fun c n h => X_sub_C_pow_dvd_iff.2 (X_pow_dvd_iff.2 fun j hj => ?_)⟩
  · rw [← ev, ← w087246]
    conv_lhs => rw [← r c, eval_map_apply, hρ]
    exact congrArg _ (eval_map_apply P.1.valuationSubring.subtype ⟨_, w220534 c⟩).symm
  · have := w760400 P (p.comp (X + C (algebraMap k F c))) P.u (fun c' => by simpa [ev] using h c') j
    have e : p.comp (X + C (algebraMap k F c)) =
        (q.comp (X + C ⟨_, w220534 c⟩)).map P.1.valuationSubring.subtype := by simp [map_comp, w087246]
    have e' : (q.map ρ).comp (X + C c) = (q.comp (X + C ⟨_, w220534 c⟩)).map ρ := by simp [map_comp, r]
    rw [e, coeff_map, map_mul, map_pow, P.w622521.1, ← WithZero.exp_nsmul,
      ← le_div_iff₀ WithZero.exp_pos, ← WithZero.exp_sub] at this
    rw [e', coeff_map, hρ]
    refine P.w362701 (((congrArg P.1 (by rw [map_zero, sub_zero]; rfl)).trans_le this).trans_lt ?_)
    rw [← WithZero.exp_zero, WithZero.exp_lt_exp]
    simp
    omega

theorem w011644 {f : E} (hf : ∀ Q, m.v163401 Q = P → Q.1 f ≤ 1)
    (h : ∀ Q, m.v163401 Q = P → Q.1 (f - algebraMap k' E (Q.ev f)) ≤ WithZero.exp (-m.e Q)) :
    m.σ (P.ev (m.v558972 f)) = ∏ Q ∈ (m.w467770 P).toFinset, Q.ev f ^ m.e Q := by
  classical
  obtain ⟨χ, c1, c2, w915672, w905775⟩ := w344048 m (P := P) (f := -f) (by simpa using hf)
  set S := (m.w467770 P).toFinset
  have hS : ∀ {Q}, Q ∈ S ↔ m.v163401 Q = P := (m.w467770 P).mem_toFinset
  have w221971 : ∀ Q, ((m.e Q).toNat : ℤ) = m.e Q := fun Q => Int.toNat_of_nonneg (m.w126749 Q).le
  let c := fun Q : v921748 k' E => -m.σ.symm (Q.ev f)
  have d : ∏ Q ∈ S, (X - C (c Q)) ^ (m.e Q).toNat ∣ χ := by
    rw [← Finset.prod_fiberwise_of_maps_to fun Q h => Finset.mem_image_of_mem c h,
      Finset.prod_congr rfl fun a _ => (Finset.prod_congr rfl fun Q h => by
        rw [(Finset.mem_filter.1 h).2]).trans (Finset.prod_pow_eq_pow_sum ..)]
    refine Finset.prod_dvd_of_coprime (fun a _ b _ n => (pairwise_coprime_X_sub_C
      Function.injective_id n).pow) fun a _ => w905775 a _ fun c' => ?_
    set g := m.φ (algebraMap k F c' * P.u + algebraMap k F a) - -f with hg
    rcases eq_or_ne g 0 with z | w586492
    · let _ := m.φ.toAlgebra
      have := w481568 m
      simp [z, v838904.v558972]
    have w220534 : ∀ (Q : v921748 k' E) a, Q.1 (algebraMap k' E a) ≤ 1 := fun Q a =>
      (Q.w866371 _).1 (Q.w621130 _).ge
    have u : ∀ Q ∈ S, Q.1 (m.φ (algebraMap k F c' * P.u)) ≤ WithZero.exp (-m.e Q) := fun Q k => by
      rw [map_mul, map_mul, m.comm, Q.w719894 ((_root_.map_ne_zero m.φ).2 P.w622521.2.2), ← hS.1 k]
      exact mul_le_of_le_one_left' (w220534 Q _)
    rw [P.w719894 (w320395 m w586492), WithZero.exp_le_exp, neg_le_neg_iff, w164565, Nat.cast_sum,
      Finset.sum_filter]
    refine Finset.sum_le_sum fun Q k => ?_
    split_ifs with e
    · rw [w221971, ← neg_le_neg_iff (α := ℤ), ← WithZero.exp_le_exp, ← Q.w719894 w586492, hg, map_add, ← e, m.comm (c Q),
        map_neg, RingEquiv.apply_symm_apply, map_neg, sub_neg_eq_add, add_assoc, neg_add_eq_sub]
      exact Q.1.map_add_le (u Q k) (h Q (hS.1 k))
    · rw [Q.w866371, hg, map_add, m.comm a]
      refine Q.1.map_sub_le (Q.1.map_add_le ((u Q k).trans ?_) (w220534 Q _)) (by simpa using hf Q (hS.1 k))
      rw [← WithZero.exp_zero, WithZero.exp_le_exp, neg_nonpos]
      exact (m.w126749 Q).le
  have := congrArg (eval 0) (eq_of_monic_of_dvd_of_natDegree_le
    (monic_prod_of_monic _ _ fun Q _ => (monic_X_sub_C _).pow _) c1 d (by
      rw [c2, natDegree_prod_of_monic _ _ fun Q _ => (monic_X_sub_C _).pow _]
      simp only [natDegree_pow, natDegree_X_sub_C, mul_one]
      exact_mod_cast ((w679043 m P).symm.trans (Finset.sum_congr rfl fun Q _ => (w221971 Q).symm)).le))
  rw [w915672, map_zero, map_zero, zero_sub, neg_neg] at this
  rw [this, eval_prod, map_prod]
  exact Finset.prod_congr rfl fun Q _ => by simp [c, ← zpow_natCast, w221971]

theorem w012024 {f : E} (hf : ∀ Q, m.v163401 Q = P → Q.1 (f - 1) < 1) : P.ev (m.v558972 f) = 1 := by
  obtain ⟨χ, c1, -, w915672, -⟩ := w344048 m (P := P) (f := 1 - f) fun Q h =>
    (Q.1.map_sub_swap _ _).trans_le (hf Q h).le
  have := w915672 1
  rw [map_one, map_one, sub_sub_cancel, (IsAlgClosed.splits χ).eval_eq_prod_roots_of_monic c1] at this
  refine this.symm.trans (Multiset.prod_eq_one fun x hx => ?_)
  obtain ⟨a, ha, rfl⟩ := Multiset.mem_map.1 hx
  refine sub_eq_self.2 (by_contra fun a0 => ?_)
  have u := w195194 m (P := P) (f := m.φ (algebraMap k F a) - (1 - f)) fun Q h => by
    have := Q.2.2 _ ((_root_.map_ne_zero m.σ).2 a0)
    rw [m.comm, Q.1.map_sub_eq_of_lt_left (by rw [this, Q.1.map_sub_swap]; exact hf Q h), this]
  exact ((P.w406644 u.le).1 ((w915672 a).symm.trans (isRoot_of_mem_roots ha))).ne u

theorem v838904.w801661 (m : v838904 k F k' E) (f : E) : m.push (w269440 k' f) = w269440 k (m.v558972 f) := by
  classical
  ext P
  rw [w042603, w164565, v838904.push, Finsupp.lmapDomain_apply, Finsupp.mapDomain, Finsupp.sum_apply,
    Finsupp.sum]
  simp only [Finsupp.single_apply, ← Finset.sum_filter, ← w042603]
  exact Finset.sum_subset (fun Q h => by simpa using (Finset.mem_filter.1 h).2) fun Q h h' =>
    by_contra fun c => h' (Finset.mem_filter.2 ⟨Finsupp.mem_support_iff.2 c, by simpa using h⟩)

theorem v838904.w147368 (m : v838904 k F k' E) (P : v921748 k F) {f : E} (hf : ∀ Q, m.v163401 Q = P → Q.1 f ≤ 1) :
    P.1 (m.v558972 f) ≤ 1 ∧ m.σ (P.ev (m.v558972 f)) = ∏ᶠ (Q) (_ : m.v163401 Q = P), Q.ev f ^ m.e Q := by
  refine ⟨(w545563 m hf).1, Eq.trans ?_ (finprod_mem_eq_finite_toFinset_prod _ (m.w467770 P)).symm⟩
  have hS : ∀ {Q}, Q ∈ (m.w467770 P).toFinset ↔ m.v163401 Q = P := (m.w467770 P).mem_toFinset
  by_cases z : ∃ Q, m.v163401 Q = P ∧ Q.ev f = 0
  · obtain ⟨Q, a, b⟩ := z
    rw [(P.w406644 (w545563 m hf).1).2 ((w545563 m hf).2 Q a ((Q.w406644 (hf Q a)).1 b)),
      map_zero, Finset.prod_eq_zero (hS.2 a) (by rw [b, zero_zpow _ (m.w126749 Q).ne'])]
  push Not at z
  obtain ⟨g, hg⟩ := approx (m.w467770 P).toFinset (fun Q => algebraMap k' E (Q.ev f))
    fun Q => -m.e Q
  have g1 : ∀ Q, m.v163401 Q = P → Q.1 (g - algebraMap k' E (Q.ev f)) < 1 := fun Q h => by
    rw [hg Q (hS.2 h), ← WithZero.exp_zero, WithZero.exp_lt_exp, neg_lt_zero]
    exact m.w126749 Q
  have g2 : ∀ Q, m.v163401 Q = P → Q.1 g = 1 := fun Q h => by
    have := Q.2.2 _ (z Q h)
    rw [← sub_add_cancel g, Q.1.map_add_eq_of_lt_right ((g1 Q h).trans_eq this.symm), this]
  obtain ⟨Q, hQ⟩ := m.w195690 P
  have w586492 : g ≠ 0 := fun e => by simpa [e] using g2 Q hQ
  have w731638 : ∀ Q, m.v163401 Q = P → Q.1 (f / g - 1) < 1 := fun Q h => by
    rw [div_sub_one w586492, map_div₀, g2 Q h, div_one, ← sub_sub_sub_cancel_right]
    exact Q.1.map_sub_lt (Q.w350113 (hf Q h)) (g1 Q h)
  rw [← div_mul_cancel₀ f w586492, w115749, P.w254328 (w545563 m fun Q h => by
      simpa [g2 Q h] using hf Q h).1 (w195194 m g2).le, w012024 m w731638, one_mul,
    w011644 m (fun Q h => (g2 Q h).le) fun Q h => by rw [Q.w362701 (g1 Q h), hg Q (hS.2 h)],
    div_mul_cancel₀ f w586492]
  exact Finset.prod_congr rfl fun Q h => by rw [Q.w362701 (g1 Q (hS.1 h))]

end w563048.V

end
