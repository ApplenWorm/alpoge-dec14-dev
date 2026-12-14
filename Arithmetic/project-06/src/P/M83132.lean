module
public import P.M24245

@[expose] public section

open Module IntermediateField Polynomial
open scoped WithZero NNReal
noncomputable section
namespace w563048.V

variable {k F k' E : Type} [Field k] [IsAlgClosed k] [Field F] [Algebra k F] [w523590 k F] [Field k']
  [IsAlgClosed k'] [Field E] [Algebra k' E] [w523590 k' E]

theorem w082043 {K A V : Type} [Field K] [AddCommGroup A] [Module K A] [AddCommGroup V]
    [Module K V] (g : A →ₗ[K] V) (l : A →ₗ[K] K) (S : Submodule K V)
    (h : ∀ a, g a ∈ S → l a = 0) : ∃ ω : V →ₗ[K] K, (∀ a, ω (g a) = l a) ∧ ∀ s ∈ S, ω s = 0 := by
  obtain ⟨φ, hφ⟩ := (LinearMap.range_dualMap_eq_dualAnnihilator_ker (S.mkQ ∘ₗ g)).ge
    ((Submodule.mem_dualAnnihilator l).2 fun a ha => h a ((Submodule.Quotient.mk_eq_zero S).1 ha))
  exact ⟨φ ∘ₗ S.mkQ, fun a => LinearMap.congr_fun hφ a, fun s hs => by
    simp [(Submodule.Quotient.mk_eq_zero S).2 hs]⟩

theorem w576877 {A B : Type} [CommRing A] [CommRing B] [Nontrivial B] (f : A →+* B) {q : A[X]}
    (h : q.Monic) : (q.map f).nextCoeff = f q.nextCoeff := by
  rw [nextCoeff, nextCoeff, h.natDegree_map]
  split_ifs <;> simp

theorem w761124 (m : v838904 k F k' E) : ∃ T : E →+ F, (∀ a x, T (m.φ a * x) = a * T x) ∧
    ∀ (p : v921748 k F) (y : E), (∀ Q, m.v163401 Q = p → Q.1 y ≤ 1) → p.1 (T y) ≤ 1 ∧ m.σ (p.ev (T y)) =
      ∑ Q ∈ (m.w467770 p).toFinset, (m.e Q : k') * Q.ev y := by
  classical
  let _ := m.φ.toAlgebra
  have := m.v327114
  have : Module.Finite F E := Module.Finite.of_equiv_equiv (A₁ := m.φ.fieldRange) (B₁ := E)
    m.φ.rangeRestrictFieldEquiv.symm (RingEquiv.refl E) (RingHom.ext fun x =>
      congrArg Subtype.val (m.φ.rangeRestrictFieldEquiv.apply_symm_apply x))
  refine ⟨(Algebra.trace F E).toAddMonoidHom, fun a x => (Algebra.trace F E).map_smul a x,
    fun p y hy => ?_⟩
  let χ := LinearMap.charpoly (Algebra.lmul F E y)
  have ev : ∀ c : k, p.1 (χ.eval (algebraMap k F c)) ≤ 1 ∧ m.σ (p.ev (χ.eval (algebraMap k F c))) =
      ∏ Q ∈ (m.w467770 p).toFinset, (m.σ c - Q.ev y) ^ (m.e Q).toNat := fun c => by
    have e : χ.eval (algebraMap k F c) = m.v558972 (algebraMap k' E (m.σ c) - y) := by
      rw [LinearMap.eval_charpoly, ← m.comm, v838904.v558972, Algebra.norm_apply,
        map_sub (Algebra.lmul F E)]
      exact congrArg (fun f => LinearMap.det (f - Algebra.lmul F E y))
        ((Algebra.lmul F E).commutes _).symm
    have c1 : ∀ (Q : v921748 k' E) a, Q.1 (algebraMap k' E a) ≤ 1 := fun Q a =>
      (Q.w866371 _).1 (Q.w621130 a).ge
    obtain ⟨h₁, h₂⟩ := m.w147368 p (f := algebraMap k' E (m.σ c) - y) fun Q hQ =>
      Q.1.map_sub_le (c1 Q _) (hy Q hQ)
    rw [e, h₂]
    erw [finprod_mem_eq_finite_toFinset_prod _ (m.w467770 p)]
    refine ⟨h₁, Finset.prod_congr rfl fun Q hQ => ?_⟩
    rw [← zpow_natCast, Int.toNat_of_nonneg (m.w126749 Q).le, Q.w362701 (a := m.σ c - Q.ev y) (by
      rw [map_sub (algebraMap k' E), sub_sub_sub_cancel_left, Q.1.map_sub_swap]
      exact Q.w350113 (hy Q ((m.w467770 p).mem_toFinset.1 hQ)))]
  have cs : ∀ c : k, C (algebraMap k F c) ∈ lifts p.1.valuationSubring.subtype := fun c =>
    C_mem_lifts p.1.valuationSubring.subtype ⟨_, (p.w866371 _).1 (p.w621130 c).ge⟩
  obtain ⟨s, hs⟩ := Infinite.exists_subset_card_eq k (χ.natDegree + 1)
  have li : χ ∈ lifts p.1.valuationSubring.subtype := by
    rw [Lagrange.eq_interpolate (s := s) (v := algebraMap k F) (f := χ)
      (algebraMap k F).injective.injOn (degree_le_natDegree.trans_lt (by
        rw [hs]; exact_mod_cast Nat.lt_succ_self _)), Lagrange.interpolate_apply]
    refine sum_mem fun i _ => mul_mem (C_mem_lifts p.1.valuationSubring.subtype ⟨_, (ev i).1⟩)
      (prod_mem fun j _ => ?_)
    rw [Lagrange.basisDivisor, ← map_sub, ← map_inv₀, sub_eq_add_neg X, ← map_neg, ← map_neg]
    exact mul_mem (cs _) (add_mem (X_mem_lifts _) (cs _))
  obtain ⟨q, q₁, -, q₂⟩ := lifts_and_natDegree_eq_and_monic li (LinearMap.charpoly_monic _)
  obtain ⟨φ, hφ⟩ := p.w465004
  have e₁ : Algebra.trace F E y = -(q.nextCoeff : F) := by
    rw [Algebra.trace_apply, LinearMap.trace_eq_matrix_trace F (Module.Free.chooseBasis F E),
      Matrix.trace_eq_neg_charpoly_nextCoeff, ← LinearMap.charpoly_def]
    exact congrArg _ ((congrArg _ q₁.symm).trans (w576877 _ q₂))
  have e₂ : q.map ((m.σ : k →+* k').comp φ) =
      ∏ Q ∈ (m.w467770 p).toFinset, (X - C (Q.ev y)) ^ (m.e Q).toNat :=
    Polynomial.funext fun c => by
      obtain ⟨c, rfl⟩ := m.σ.surjective c
      let c' : p.1.valuationSubring := ⟨algebraMap k F c, (p.w866371 _).1 (p.w621130 c).ge⟩
      have z : ((m.σ : k →+* k').comp φ) c' = m.σ c := congrArg m.σ ((hφ _).trans (p.w362701 (by
        simp [c'])))
      have z' : ((q.eval c' : p.1.valuationSubring) : F) = χ.eval (algebraMap k F c) := by
        rw [← q₁]
        exact (eval_map_apply p.1.valuationSubring.subtype c').symm
      rw [← z, eval_map_apply, z, RingHom.comp_apply, hφ, z', RingHom.coe_coe, (ev c).2]
      simp [eval_prod]
  have e₃ := congrArg nextCoeff e₂
  rw [w576877 _ q₂, Monic.nextCoeff_prod _ _ fun Q _ => (monic_X_sub_C _).pow _] at e₃
  change p.1 (Algebra.trace F E y) ≤ 1 ∧ m.σ (p.ev (Algebra.trace F E y)) = _
  refine ⟨by rw [e₁, Valuation.map_neg]; exact q.nextCoeff.2, ?_⟩
  rw [e₁, ← NegMemClass.coe_neg, ← hφ, map_neg, map_neg]
  refine (congrArg _ e₃).trans ?_
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun Q _ => ?_
  rw [(monic_X_sub_C _).nextCoeff_pow, nextCoeff_X_sub_C, smul_neg, neg_neg, nsmul_eq_mul,
    ← Int.cast_natCast, Int.toNat_of_nonneg (m.w126749 Q).le]

theorem w694836 [CharZero k'] (m : v838904 k F k' E) {w644953 : (v921748 k F → F) →ₗ[k] k} {W₀ : w385141 k F}
    (h : w028951 w644953 W₀) {W : w385141 k' E} (hW : ∀ Q, W Q = m.e Q * W₀ (m.v163401 Q) + (m.e Q - 1)) :
    ∃ ω, w028951 ω W := by
  classical
  obtain ⟨T, T₁, T₂⟩ := w761124 m
  have v₁ : ∀ (Q : v921748 k' E) (x : E), Q.1 (m.φ ((m.v163401 Q).u ^ (W₀ (m.v163401 Q) + 1)) * x) =
      WithZero.exp (-(W Q + 1)) * Q.1 x := fun Q x => by
    rw [map_mul, Q.w719894 ((_root_.map_ne_zero _).2 (zpow_ne_zero _ (m.v163401 Q).w622521.2.2)), m.w732177,
      v921748.w674486, (m.v163401 Q).w622521.2.1, hW]
    congr 3
    ring
  have v₂ : ∀ (p : v921748 k F) (x : E), p.1 (T (m.φ (p.u ^ (W₀ p + 1)) * x)) =
      WithZero.exp (-(W₀ p + 1)) * p.1 (T x) := fun p x => by
    rw [T₁, map_mul, p.w719894 (zpow_ne_zero _ p.w622521.2.2), v921748.w674486, p.w622521.2.1, mul_one]
  have lt : ∀ (a : ℤ) (x : ℤᵐ⁰), WithZero.exp (-(a + 1)) * x < 1 ↔ x ≤ WithZero.exp a := fun a x => by
    rw [WithZero.exp_neg, inv_mul_lt_iff₀ WithZero.exp_pos, mul_one, WithZero.exp_add,
      WithZero.lt_mul_exp_iff_le WithZero.exp_ne_zero]
  let g : (v921748 k F → E) →ₗ[k'] (v921748 k' E → E) := LinearMap.funLeft k' E m.v163401
  let l : (v921748 k F → E) →ₗ[k'] k' :=
    { toFun := fun β => m.σ (w644953 fun p => T (β p))
      map_add' := fun a b => by
        rw [← map_add, ← map_add]
        exact congrArg _ (congrArg _ (_root_.funext fun p => T.map_add _ _))
      map_smul' := fun c a => by
        obtain ⟨c, rfl⟩ := m.σ.surjective c
        rw [RingHom.id_apply, smul_eq_mul, ← map_mul, ← smul_eq_mul, ← map_smul]
        refine congrArg _ (congrArg _ (_root_.funext fun p => ?_))
        rw [Pi.smul_apply, Pi.smul_apply, Algebra.smul_def, Algebra.smul_def, ← m.comm, T₁] }
  obtain ⟨ω, ω₁, ω₂⟩ := w082043 g l (w691908 W) fun β hβ => by
    refine (_root_.map_eq_zero m.σ).2 ((h.kill W₀).2 le_rfl _ fun p => ?_)
    have s : ∀ Q, m.v163401 Q = p → Q.1 (m.φ (p.u ^ (W₀ p + 1)) * β p) < 1 := by
      rintro Q rfl
      rw [v₁, lt]
      exact hβ Q
    obtain ⟨a, b⟩ := T₂ p _ fun Q hQ => (s Q hQ).le
    rw [Finset.sum_eq_zero fun Q hQ => by
      have := s Q ((m.w467770 p).mem_toFinset.1 hQ)
      rw [(Q.w406644 this.le).2 this, mul_zero], _root_.map_eq_zero, p.w406644 a, v₂, lt] at b
    exact b
  refine ⟨ω, fun f => (ω₁ fun _ => f).trans ((congrArg m.σ (h.const (T f))).trans (map_zero _)),
    fun D => ⟨fun hD => ?_, fun hD α hα => ω₂ α fun Q =>
      (hα Q).trans (WithZero.exp_le_exp.2 (hD Q))⟩⟩
  intro P
  by_contra! c
  obtain ⟨x, hx⟩ := approx (m.w467770 (m.v163401 P)).toFinset 0
    fun Q => if Q = P then W P + 1 else W Q
  simp only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, Pi.zero_apply, sub_zero] at hx
  have x₁ : P.1 x = WithZero.exp (W P + 1) := (hx P rfl).trans (by rw [if_pos rfl])
  have x₂ : ∀ Q ≠ P, m.v163401 Q = m.v163401 P → Q.1 x = WithZero.exp (W Q) := fun Q a b =>
    (hx Q b).trans (by rw [if_neg a])
  have s₁ : P.1 (m.φ ((m.v163401 P).u ^ (W₀ (m.v163401 P) + 1)) * x) = 1 := by
    rw [v₁, x₁, ← WithZero.exp_add, neg_add_cancel, WithZero.exp_zero]
  have s₂ : ∀ Q ≠ P, m.v163401 Q = m.v163401 P → Q.1 (m.φ ((m.v163401 P).u ^ (W₀ (m.v163401 P) + 1)) * x) < 1 :=
    fun Q a b => by rw [← b, v₁, lt, x₂ Q a b]
  obtain ⟨a, b⟩ := T₂ (m.v163401 P) (m.φ ((m.v163401 P).u ^ (W₀ (m.v163401 P) + 1)) * x) fun Q hQ => by
    by_cases e : Q = P
    · rw [e]
      exact s₁.le
    · exact (s₂ Q e hQ).le
  rw [Finset.sum_eq_single P (fun Q hQ e => by
    have := s₂ Q e ((m.w467770 _).mem_toFinset.1 hQ)
    rw [(Q.w406644 this.le).2 this, mul_zero]) (by simp)] at b
  have t₁ : WithZero.exp (W₀ (m.v163401 P)) < (m.v163401 P).1 (T x) := by
    rw [← not_le, ← lt, ← v₂, ← v921748.w406644 _ a]
    intro z
    rw [z, map_zero] at b
    exact mul_ne_zero (Int.cast_ne_zero.2 (m.w126749 P).ne')
      (mt (P.w406644 s₁.le).1 s₁.not_lt) b.symm
  have t₀ : T x ≠ 0 := fun z => by simp [z] at t₁
  have := (h.kill (W₀ + v749107 (m.v163401 P))).1 (fun α hα => ?_) (m.v163401 P)
  · simp at this
  have c₁ : (m.v163401 P).1 (α (m.v163401 P) / T x) ≤ 1 := by
    rw [map_div₀, div_le_one₀ (zero_le.trans_lt t₁)]
    refine (hα _).trans ?_
    rw [(m.v163401 P).w719894 t₀, WithZero.exp_lt_exp] at t₁
    rw [(m.v163401 P).w719894 t₀, WithZero.exp_le_exp]
    simpa using t₁
  have c₂ : ∀ Q, m.v163401 Q = m.v163401 P → Q.1 (m.φ (α (m.v163401 P) / T x) * x) ≤ Q.1 x := fun Q hQ => by
    rw [map_mul]
    exact mul_le_of_le_one_left' (((m.v109832 Q _).2 hQ _).2 c₁)
  generalize hz : m.φ (α (m.v163401 P) / T x) * x = z at c₂
  have e₁ : ω (g (Pi.single (m.v163401 P) z)) = 0 := by
    rw [← sub_add_cancel (g _) (Pi.single P z), map_add, ω₂, hD, zero_add]
    · intro Q
      by_cases e : Q = P
      · subst e
        rw [Pi.single_eq_same]
        exact (c₂ Q rfl).trans (x₁.trans_le (WithZero.exp_le_exp.2 c))
      · simp [e]
    · intro Q
      change Q.1 ((Pi.single (m.v163401 P) z : v921748 k F → E) (m.v163401 Q) - (Pi.single P z : v921748 k' E → E) Q) ≤ _
      by_cases e : Q = P
      · simp [e]
      by_cases e' : m.v163401 Q = m.v163401 P
      · rw [e', Pi.single_eq_same, Pi.single_eq_of_ne e, sub_zero]
        exact (c₂ Q e').trans (x₂ Q e e').le
      · simp [e, e']
  rw [ω₁] at e₁
  have e₂ : (fun p => T ((Pi.single (m.v163401 P) z : v921748 k F → E) p)) =
      Pi.single (m.v163401 P) (α (m.v163401 P)) := _root_.funext fun p => by
    by_cases e : p = m.v163401 P
    · rw [e, Pi.single_eq_same, Pi.single_eq_same, ← hz, T₁, div_mul_cancel₀ _ t₀]
    · simp [e]
  rw [← sub_add_cancel α (Pi.single (m.v163401 P) (α (m.v163401 P))), map_add, ← e₂,
    (_root_.map_eq_zero m.σ).1 e₁, add_zero, e₂]
  refine (h.kill W₀).2 le_rfl _ fun p => ?_
  by_cases e : p = m.v163401 P
  · simp [e]
  · simpa [e, Ne.symm e] using hα p

end w563048.V

end
