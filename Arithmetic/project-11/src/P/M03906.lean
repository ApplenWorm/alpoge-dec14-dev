module
public import P.M01156

@[expose] public section

open Module IntermediateField
open scoped WithZero NNReal
noncomputable section
namespace w563048.V

variable {k F : Type} [Field k] [IsAlgClosed k] [Field F] [Algebra k F] [w523590 k F]

omit [IsAlgClosed k] [w523590 k F] in
theorem w459524 {D : w385141 k F} {f : F} : f ∈ w169090 D ↔ ∀ P, P.1 f ≤ WithZero.exp (D P) := Iff.rfl

omit [IsAlgClosed k] [w523590 k F] in
theorem w904456 {D : w385141 k F} {f : F} (hf : f ≠ 0) : f ∈ w169090 D ↔ ∀ P, -D P ≤ P.v121985 f := forall_congr' fun P => by
  change P.1 f ≤ _ ↔ _
  rw [v921748.v121985, neg_le_neg_iff, WithZero.log_le_iff_le_exp ((map_ne_zero _).2 hf)]

omit [IsAlgClosed k] [w523590 k F] in
theorem w916034 {D E : w385141 k F} (h : D ≤ E) : w169090 D ≤ w169090 E := fun _ hf P => (hf P).trans (WithZero.exp_le_exp.2 (h P))

omit [IsAlgClosed k] [w523590 k F] in
theorem w491780 {D E : w385141 k F} {f g : F} (hf : f ∈ w169090 D) (hg : g ∈ w169090 E) :
    f * g ∈ w169090 (D + E) := fun v => by
  change v.1 (f * g) ≤ _
  rw [map_mul, Finsupp.add_apply, WithZero.exp_add]
  exact mul_le_mul' (hf v) (hg v)

omit [IsAlgClosed k] [w523590 k F] in
theorem v921748.w719894 (P : v921748 k F) {f : F} (hf : f ≠ 0) : P.1 f = WithZero.exp (-P.v121985 f) := by
  rw [v921748.v121985, neg_neg, WithZero.exp_log ((map_ne_zero _).2 hf)]

omit [IsAlgClosed k] [w523590 k F] in
theorem v921748.v232594 (P : v921748 k F) {f g : F} (hf : f ≠ 0) (hg : g ≠ 0) :
    P.v121985 (f * g) = P.v121985 f + P.v121985 g := by
  rw [v921748.v121985, map_mul, WithZero.log_mul ((map_ne_zero _).2 hf) ((map_ne_zero _).2 hg), neg_add]
  rfl

omit [IsAlgClosed k] [w523590 k F] in
theorem v921748.w674486 (P : v921748 k F) (f : F) (n : ℤ) : P.v121985 (f ^ n) = n * P.v121985 f := by
  rw [v921748.v121985, map_zpow₀, WithZero.log_zpow, v921748.v121985, smul_eq_mul, mul_neg]

omit [IsAlgClosed k] [w523590 k F] in
theorem v921748.w621130 (P : v921748 k F) (a : k) : P.v121985 (algebraMap k F a) = 0 := by
  rcases eq_or_ne a 0 with rfl | h
  · simp [v921748.v121985]
  · simp [v921748.v121985, P.2.2 a h]

omit [IsAlgClosed k] [w523590 k F] in
theorem v921748.w866371 (P : v921748 k F) (f : F) : 0 ≤ P.v121985 f ↔ P.1 f ≤ 1 := by
  rcases eq_or_ne f 0 with rfl | h
  · simp [v921748.v121985]
  · rw [P.w719894 h, ← WithZero.exp_zero, WithZero.exp_le_exp, neg_nonpos]

omit [IsAlgClosed k] [w523590 k F] in
theorem v921748.v456744 (P : v921748 k F) {f : F} (hf : f ≠ 0) : 0 < P.v121985 f ↔ P.1 f < 1 := by
  rw [P.w719894 hf, ← WithZero.exp_zero, WithZero.exp_lt_exp, neg_lt_zero]

omit [IsAlgClosed k] [w523590 k F] in
theorem v921748.w622521 (P : v921748 k F) : P.1 P.u = WithZero.exp (-1) ∧ P.v121985 P.u = 1 ∧ P.u ≠ 0 := ⟨w579374 P, by rw [v921748.v121985, w579374, WithZero.log_exp, neg_neg], w499653 P⟩

omit [IsAlgClosed k] [w523590 k F] in
theorem v921748.w817781 {P Q : v921748 k F} (h : ∀ f, P.1 f ≤ 1 → Q.1 f ≤ 1) : P = Q := w570216 h

omit [w523590 k F] in
theorem w148549 {f : F} : Transcendental k f ↔ f ∉ Set.range (algebraMap k F) := ⟨fun h ⟨a, e⟩ => h (e ▸ isAlgebraic_algebraMap a), fun h => w044177 fun a e => h ⟨a, e⟩⟩

omit [IsAlgClosed k] in
theorem w275895 {t : F} (ht : Transcendental k t) : FiniteDimensional k⟮t⟯ F := w501350 ht

theorem w034299 : ∃ t : F, Transcendental k t ∧ Algebra.IsSeparable k⟮t⟯ F := w054238

theorem w811652 (P : v921748 k F) {t : F} (ht : P.v121985 t = 1) : Algebra.IsSeparable k⟮t⟯ F := by
  have t0 : t ≠ 0 := fun e => by simp [e, v921748.v121985] at ht
  refine w937289 (w380809 P t0 ((P.v456744 t0).1 (by omega)).ne) fun p hp x e => hp ?_
  rw [← e, ← zpow_natCast, v921748.w674486] at ht
  exact_mod_cast Int.eq_one_of_mul_eq_one_right (Int.natCast_nonneg p) ht

theorem v921748.w350113 (P : v921748 k F) {f : F} (hf : P.1 f ≤ 1) :
    P.1 (f - algebraMap k F (P.ev f)) < 1 := by
  rw [v921748.ev, dif_pos (w143300 P hf)]
  exact (w143300 P hf).choose_spec

omit [IsAlgClosed k] [w523590 k F] in
theorem v921748.w362701 (P : v921748 k F) {f : F} {a : k} (ha : P.1 (f - algebraMap k F a) < 1) :
    P.ev f = a := by
  rw [v921748.ev, dif_pos ⟨a, ha⟩]
  exact w820652 P (Exists.choose_spec (p := fun a : k => P.1 (f - algebraMap k F a) < 1) ⟨a, ha⟩) ha

omit [IsAlgClosed k] [w523590 k F] in
theorem v921748.w694623 (P : v921748 k F) {f : F} (hf : 1 < P.1 f) : P.ev f = 0 := dif_neg fun ⟨_, h⟩ => hf.not_ge (w308372 P h)

theorem v921748.w406644 (P : v921748 k F) {f : F} (hf : P.1 f ≤ 1) : P.ev f = 0 ↔ P.1 f < 1 :=
  ⟨fun e => by simpa [e] using P.w350113 hf, fun e => P.w362701 (by simpa using e)⟩

theorem v921748.w265443 (P : v921748 k F) {f g : F} (hf : P.1 f ≤ 1) (hg : P.1 g ≤ 1) :
    P.ev (f + g) = P.ev f + P.ev g := P.w362701 (by
  rw [map_add, add_sub_add_comm]
  exact P.1.map_add_lt (v921748.w350113 P hf) (v921748.w350113 P hg))

theorem v921748.w254328 (P : v921748 k F) {f g : F} (hf : P.1 f ≤ 1) (hg : P.1 g ≤ 1) :
    P.ev (f * g) = P.ev f * P.ev g := P.w362701 (by
  rw [map_mul, show f * g - _ = (f - algebraMap k F (P.ev f)) * g +
    algebraMap k F (P.ev f) * (g - algebraMap k F (P.ev g)) by ring]
  refine P.1.map_add_lt ?_ ?_ <;> rw [map_mul]
  · exact (mul_le_of_le_one_right' hg).trans_lt (v921748.w350113 P hf)
  · exact (mul_le_of_le_one_left' (w425345 P _)).trans_lt (v921748.w350113 P hg))

theorem v921748.w465004 (P : v921748 k F) : ∃ φ : P.1.valuationSubring →+* k, ∀ f, φ f = P.ev f :=
  ⟨{ toFun f := P.ev f
     map_one' := P.w362701 (by simp)
     map_zero' := P.w362701 (by simp)
     map_mul' f g := P.w254328 f.2 g.2
     map_add' f g := P.w265443 f.2 g.2 }, fun _ => rfl⟩

theorem v921748.w601054 (P : v921748 k F) {σ : Type} (f : σ → F) (hf : ∀ i, P.1 (f i) ≤ 1)
    (G : MvPolynomial σ k) : P.1 (MvPolynomial.aeval f G) ≤ 1 ∧
      P.ev (MvPolynomial.aeval f G) = MvPolynomial.eval (fun i => P.ev (f i)) G := by
  induction G using MvPolynomial.induction_on with
  | C a =>
    rw [MvPolynomial.aeval_C, MvPolynomial.eval_C]
    exact ⟨w425345 P a, P.w362701 (by simp)⟩
  | add p q hp hq =>
    rw [map_add (MvPolynomial.aeval f), map_add (MvPolynomial.eval _)]
    exact ⟨P.1.map_add_le hp.1 hq.1, by rw [v921748.w265443 P hp.1 hq.1, hp.2, hq.2]⟩
  | mul_X p i hp =>
    rw [map_mul, map_mul (MvPolynomial.eval _), MvPolynomial.aeval_X, MvPolynomial.eval_X]
    exact ⟨(map_mul P.1 _ _).trans_le (mul_le_one' hp.1 (hf i)), by
      rw [v921748.w254328 P hp.1 (hf i), hp.2]⟩

theorem w336342 (O : ValuationSubring F) (hO : O ≠ ⊤) (hk : ∀ a : k, algebraMap k F a ∈ O) :
    ∃ P : v921748 k F, ∀ f, f ∈ O ↔ P.1 f ≤ 1 := by
  obtain ⟨t, ht, _⟩ := w034299 (k := k) (F := F)
  have := w501350 ht
  suffices ∃ P : v921748 k F, P.1.valuationSubring = O from this.imp fun P e f => by rw [← e]; rfl
  rcases O.mem_or_inv_mem t with h | h
  · exact w068196 ht O hO hk h
  · have e : k⟮t⁻¹⟯ = k⟮t⟯ := le_antisymm
      (adjoin_simple_le_iff.2 (inv_mem (mem_adjoin_simple_self k t)))
      (adjoin_simple_le_iff.2 (inv_mem_iff.1 (mem_adjoin_simple_self k t⁻¹)))
    have ht' : Transcendental k t⁻¹ := fun c => ht (IsAlgebraic.inv_iff.1 c)
    have := w501350 ht'
    have : Algebra.IsSeparable k⟮t⁻¹⟯ F := by rwa [e]
    exact w068196 ht' O hO hk h

theorem w990304 (A : Subalgebra k F) (I : Ideal A) (h0 : I ≠ ⊥) (h1 : I ≠ ⊤) :
    ∃ P : v921748 k F, (∀ f ∈ A, P.1 f ≤ 1) ∧ ∀ f ∈ I, P.1 (f : F) < 1 := by
  obtain ⟨O, h2, h3⟩ := Ideal.image_subset_nonunits_valuationSubring (A := A.toSubring) I h1
  have h4 : ∀ f ∈ I, (f : F) ≠ 0 → (f : F)⁻¹ ∉ O := fun f hf h =>
    (O.mem_nonunits_iff_or.1 (h3 ⟨f, hf, rfl⟩)).resolve_left h
  obtain ⟨x, hx, x0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h0
  obtain ⟨P, hP⟩ := w336342 (k := k) O (fun e => h4 x hx (fun c => x0 (Subtype.ext c))
    (e ▸ trivial)) fun a => h2 (A.algebraMap_mem a)
  refine ⟨P, fun f hf => (hP f).1 (h2 hf), fun f hf => ?_⟩
  rcases eq_or_ne (f : F) 0 with e | e
  · simp [e]
  · have := h4 f hf e
    rwa [hP, not_le, map_inv₀, one_lt_inv₀ (zero_lt_iff.2 ((map_ne_zero _).2 e))] at this

theorem w141057 {t : F} (ht : Transcendental k t) (a : k) :
    ∃ P : v921748 k F, P.1 (t - algebraMap k F a) < 1 := by
  have h0 : t - algebraMap k F a ≠ 0 := fun e => ht (sub_eq_zero.1 e ▸ isAlgebraic_algebraMap a)
  let x : Algebra.adjoin k {t} := ⟨t - algebraMap k F a,
    sub_mem (Algebra.self_mem_adjoin_singleton k t) (Subalgebra.algebraMap_mem _ a)⟩
  obtain ⟨P, -, h⟩ := w990304 (Algebra.adjoin k {t}) (Ideal.span {x})
    (fun e => h0 (congrArg Subtype.val (Ideal.span_singleton_eq_bot.1 e))) fun e => by
      obtain ⟨⟨y, hy⟩, e⟩ := (Ideal.span_singleton_eq_top.1 e).exists_right_inv
      rw [Algebra.adjoin_singleton_eq_range_aeval] at hy
      obtain ⟨q, rfl⟩ := hy
      have : (Polynomial.X - Polynomial.C a) * q = 1 := transcendental_iff_injective.1 ht (by
        simpa using congrArg Subtype.val e)
      simpa using congrArg (Polynomial.eval a) this
  exact ⟨P, h x (Ideal.mem_span_singleton_self x)⟩

instance w495316 : Infinite (v921748 k F) := by
  obtain ⟨t, ht, -⟩ := w523590.ex (k := k) (F := F)
  choose P hP using w141057 ht
  exact Infinite.of_injective P fun a b e => w820652 (P b) (e ▸ hP a) (hP b)

theorem lead (D : w385141 k F) (P : v921748 k F) : ∃ l : w169090 D →ₗ[k] k,
    (∀ f : w169090 D, l f = P.ev (f * P.u ^ (D P))) ∧
      ∀ f : w169090 D, l f = 0 ↔ (f : F) ∈ w169090 (D - v749107 P) := by
  classical
  have e : ∀ f, P.1 (f * P.u ^ D P) = P.1 f / WithZero.exp (D P) := fun f => by
    rw [map_mul, map_zpow₀, w579374 P, ← WithZero.exp_zsmul, smul_eq_mul, mul_neg_one,
      WithZero.exp_neg, div_eq_mul_inv]
  have w219224 : ∀ f : w169090 D, P.1 (f * P.u ^ D P) ≤ 1 := fun f => by
    rw [e, div_le_one₀ WithZero.exp_pos]
    exact w459524.1 f.2 P
  refine ⟨⟨⟨fun f => P.ev (f * P.u ^ D P), fun f g => by
    rw [Submodule.coe_add, add_mul, v921748.w265443 P (w219224 f) (w219224 g)]⟩, fun a f => by
      dsimp only
      rw [Submodule.coe_smul, Algebra.smul_def, mul_assoc, v921748.w254328 P (w425345 P a) (w219224 f),
        P.w362701 (a := a) (by simp)]
      rfl⟩, fun _ => rfl, fun f => ?_⟩
  refine (v921748.w406644 P (w219224 f)).trans ?_
  rw [e, div_lt_one₀ WithZero.exp_pos, w459524]
  refine ⟨fun c v => ?_, fun c => (c P).trans_lt (WithZero.exp_lt_exp.2 (by simp))⟩
  rcases eq_or_ne v P with rfl | w573381
  · rw [← WithZero.lt_mul_exp_iff_le WithZero.exp_ne_zero, ← WithZero.exp_add]
    simpa using c
  · simpa [Finsupp.single_eq_of_ne w573381] using w459524.1 f.2 v

omit [IsAlgClosed k] [w523590 k F] in
theorem approx (S : Finset (v921748 k F)) (a : v921748 k F → F) (n : v921748 k F → ℤ) :
    ∃ f : F, ∀ P ∈ S, P.1 (f - a P) = WithZero.exp (n P) := w356062 S a n

theorem w842835 (A : Subalgebra k F) {f : F}
    (h : ∀ P : v921748 k F, (∀ a ∈ A, P.1 a ≤ 1) → P.1 f ≤ 1) (hA : ∃ t ∈ A, Transcendental k t) :
    IsIntegral A f := by
  have h1 : f ∈ (integralClosure (Subring.closure (A : Set F)) F).toSubring := by
    rw [← iInf_valuationSubring_superset, Subring.mem_iInf]
    rintro ⟨O, hO⟩
    rcases eq_or_ne O ⊤ with rfl | c
    · trivial
    obtain ⟨P, hP⟩ := w336342 (k := k) O c fun a => hO (A.algebraMap_mem a)
    exact (hP f).2 (h P fun a ha => (hP a).1 (hO ha))
  rw [show Subring.closure (A : Set F) = A.toSubring from Subring.closure_eq A.toSubring] at h1
  exact h1

end w563048.V

end
