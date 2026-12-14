import P.M82018
import P.M75217
import P.M90400
set_option autoImplicit false
noncomputable section
namespace w258468.w402967.V
open IntermediateField Set Module w258468.w935823.W
open w803620 (ht w862183 w017923 w647261 w161048)
open w955610 (Over)
open Fintype (card)
variable {k K ι : Type} [Field k] [Field K] [Algebra k K] [Fintype ι] {z u : ι → K} {a b φ : K} {c c' s : ℕ}

variable (k) in
def w624951 (z : ι → K) (c : ℕ) : Submodule k K where
  carrier := {a | H k z c a}
  add_mem' p q O o := O.valuation.map_add_le (p O o) (q O o)
  zero_mem' O _ := by simp
  smul_mem' r x p O o := by
    rw [Algebra.smul_def, map_mul]; exact (mul_le_of_le_one_left' ((O.valuation_le_one_iff _).2 (o r))).trans (p O o)
theorem w922698 (i : ι) : H k z 1 (z i) := fun O _ => (w647261 z O i).trans (pow_one _).ge
theorem w462571 (h : H k z c a) (n : ℕ) : H k z (c * n) (a ^ n) := fun O o => by rw [map_pow, pow_mul]; exact pow_le_pow_left' (h O o) n
theorem w728137 {α : Type} (S : Finset α) {f : α → K} {d : α → ℕ} (h : ∀ i ∈ S, H k z (d i) (f i)) : H k z (∑ i ∈ S, d i) (∏ i ∈ S, f i) := fun O o => by
  rw [map_prod, ← Finset.prod_pow_eq_pow_sum]; exact Finset.prod_le_prod fun i m => h i m O o
theorem w000881 {p : MvPolynomial ι k} (h : p.totalDegree ≤ c) : H k z c (MvPolynomial.aeval z p) := by
  rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq]
  refine (w624951 k z c).sum_mem fun α m => ?_
  rw [← Algebra.smul_def]
  exact (w624951 k z c).smul_mem _ ((w728137 _ fun i _ => w462571 (w922698 i) (α i)).mono (le_trans (by simp [Finsupp.sum]) ((MvPolynomial.le_totalDegree m).trans h)))
theorem w204939 {κ : Type} [Fintype κ] {x : κ → K} : (∀ O, Over k O → O.valuation φ * ht x O ≤ ht z O ^ c) ↔ H k z c φ ∧ ∀ i, H k z c (φ * x i) :=
  ⟨fun h => ⟨fun O o => (le_mul_of_one_le_right' (w017923 x O)).trans (h O o), fun i O o =>
    (map_mul _ _ _).trans_le ((mul_le_mul_right (w647261 x O i) _).trans (h O o))⟩, fun h O o => by
    have m : ∀ a, O.valuation φ * a ≤ ht z O ^ c → ∀ b, O.valuation φ * b ≤ ht z O ^ c → O.valuation φ * (a ⊔ b) ≤ ht z O ^ c := fun a p b q => by
      rcases max_choice a b with e | e <;> rwa [e]
    exact m _ ((mul_one _).trans_le (h.1 O o)) _ (Finset.sup_induction (p := fun g => O.valuation φ * g ≤ ht z O ^ c) ((mul_zero _).trans_le zero_le) m
      fun i _ => (map_mul _ _ _).ge.trans (h.2 i O o))⟩
theorem w670583 (F : IntermediateField k K) [Algebra.IsAlgebraic F K] {T : Set K} (f : T.Finite) (top : adjoin k T = ⊤) : adjoin F T = ⊤ ∧ FiniteDimensional F K := by
  have e : adjoin F T = ⊤ := top_unique fun x _ => (adjoin_le_iff (T := (adjoin F T).restrictScalars k)).2 (subset_adjoin F T) (top.ge trivial)
  have := f.to_subtype
  have : FiniteDimensional F (adjoin F T) := finiteDimensional_adjoin fun x _ => (Algebra.IsAlgebraic.isAlgebraic x).isIntegral
  rw [e] at this
  exact ⟨e, topEquiv.toLinearEquiv.finiteDimensional⟩
theorem w844389 [CharZero k] (F : IntermediateField k K) [FiniteDimensional F K] {T : Set K} (top : adjoin F T = ⊤) : ∃ θ ∈ Submodule.span k T, adjoin F {θ} = ⊤ := by
  have := w803620.w684624 k F
  let i₀ := IsScalarTower.toAlgHom F K (AlgebraicClosure K)
  obtain ⟨θ, n⟩ := Submodule.exists_forall_notMem_of_forall_ne_top (fun σ : {σ // σ ≠ i₀} =>
    (LinearMap.eqLocus (i₀.restrictScalars k).toLinearMap (σ.1.restrictScalars k).toLinearMap).comap (Submodule.span k T).subtype) fun σ e => σ.2 (AlgHom.ext fun x => by
      have : x ∈ adjoin F T := top.ge trivial
      induction this using adjoin_induction with
      | mem x m => exact Eq.symm (e.ge (Submodule.mem_top (x := ⟨x, Submodule.subset_span m⟩)))
      | algebraMap r => rw [AlgHom.commutes, AlgHom.commutes]
      | add x y _ _ p q => rw [map_add, map_add, p, q]
      | inv x _ p => rw [map_inv₀, map_inv₀, p]
      | mul x y _ _ p q => rw [map_mul, map_mul, p, q])
  exact ⟨θ, θ.2, (Field.primitive_element_iff_algHom_eq_of_eval F _ (fun _ => IsAlgClosed.splits _) θ.1 i₀).2 fun σ q => by_contra fun e => n ⟨σ, Ne.symm e⟩ q⟩
theorem gen {F : Type} [Field F] [Algebra F K] {r : F} (w575353 : r ≠ 0) (top : adjoin F {a} = ⊤) : adjoin F {algebraMap F K r * a} = ⊤ := by
  refine top_unique (top.ge.trans (adjoin_simple_le_iff.2 ?_))
  have := smul_mem _ (x := r⁻¹) (mem_adjoin_simple_self F (algebraMap F K r * a))
  rwa [show r⁻¹ • (algebraMap F K r * a) = a by rw [← Algebra.smul_def, inv_smul_smul₀ w575353]] at this
open Polynomial in
theorem lead (hu : AlgebraicIndependent k u) {P : MvPolynomial (Option ι) k} (P0 : P ≠ 0) (d : P.totalDegree ≤ c) (e : MvPolynomial.aeval (·.elim a u) P = 0) :
    ∃ r : adjoin k (range u), r ≠ 0 ∧ H k u c r ∧ H k u c (r * a) ∧ (minpoly (adjoin k (range u)) a).natDegree ≤ c := by
  let ρ : MvPolynomial ι k →ₐ[k] adjoin k (range u) := MvPolynomial.aeval fun i => ⟨u i, subset_adjoin _ _ ⟨i, rfl⟩⟩
  have r : ∀ p, (ρ p : K) = MvPolynomial.aeval u p := fun p => MvPolynomial.comp_aeval_apply _ (adjoin k (range u)).val p
  have w221971 : ∀ P, aeval a ((MvPolynomial.optionEquivLeft k ι P).map ρ.toRingHom) = MvPolynomial.aeval (·.elim a u) P := fun P => by
    induction P using MvPolynomial.induction_on with
    | C x => simp [MvPolynomial.optionEquivLeft_C]
    | add p q hp hq => rw [map_add, Polynomial.map_add, map_add, hp, hq, map_add]
    | mul_X p n hp =>
      rw [map_mul, Polynomial.map_mul, map_mul, hp, map_mul]
      cases n <;> simp [MvPolynomial.optionEquivLeft_X_none, MvPolynomial.optionEquivLeft_X_some, r]
  rw [← w221971] at e
  have q0 : (MvPolynomial.optionEquivLeft k ι P).map ρ.toRingHom ≠ 0 := (Polynomial.map_ne_zero_iff fun p q h => hu (by rw [← r, ← r]; exact congrArg _ h)).2
    ((EmbeddingLike.map_ne_zero_iff).2 P0)
  have hc : ∀ i, H k u c (((MvPolynomial.optionEquivLeft k ι P).map ρ.toRingHom).coeff i) := fun i => by
    rw [coeff_map]; exact (r _).symm ▸ w000881 ((MvPolynomial.totalDegree_coeff_optionEquivLeft_le _ _ P i).trans d)
  have dg := natDegree_map_le (f := ρ.toRingHom).trans ((MvPolynomial.natDegree_optionEquivLeft k P).trans_le ((MvPolynomial.degreeOf_le_totalDegree P none).trans d))
  generalize (MvPolynomial.optionEquivLeft k ι P).map ρ.toRingHom = q at e q0 hc dg
  refine ⟨q.coeff q.natDegree, leadingCoeff_ne_zero.2 q0, hc _, fun O o => ?_, (natDegree_le_natDegree (minpoly.degree_le_of_ne_zero _ a q0 e)).trans dg⟩
  rcases le_total (O.valuation a) 1 with h | h
  · rw [map_mul]; exact (mul_le_of_le_one_right' h).trans (hc _ O o)
  · refine le_of_mul_le_mul_right ?_ (pow_pos (one_pos.trans_le h) q.natDegree)
    rw [aeval_eq_sum_range, Finset.sum_range_succ, add_eq_zero_iff_neg_eq, Algebra.smul_def] at e
    rw [← map_pow, ← map_mul, mul_right_comm]
    refine (congrArg (fun x => O.valuation (x * a)) e).ge.trans ?_
    rw [neg_mul, Valuation.map_neg, Finset.sum_mul]
    refine O.valuation.map_sum_le fun i m => ?_
    rw [Algebra.smul_def, mul_assoc, ← pow_succ, map_mul, map_pow, map_pow]
    exact mul_le_mul' (hc i O o) (pow_le_pow_right₀ h (Finset.mem_range.1 m))

variable [CharZero k] (w589699 : w258468.w736967) (hz : AlgebraicIndependent k z)
include w589699 hz
theorem w455305 (m : a ∈ adjoin k (range z)) (h : H k z c a) : ∃ p : MvPolynomial ι k, a = MvPolynomial.aeval z p ∧ p.totalDegree ≤ c := by
  rcases isEmpty_or_nonempty ι with _ | _
  · rw [range_eq_empty, adjoin_empty] at m
    obtain ⟨r, rfl⟩ := mem_bot.1 m
    exact ⟨.C r, by simp, by simp⟩
  by_cases a0 : a = 0
  · exact ⟨0, by simp [a0], by simp⟩
  exact w589699 k K ι z hz a m a0 c 0 fun O w280421 => by rw [pow_zero, mul_one]; exact h O w280421.1
variable [FiniteDimensional (adjoin k (range z)) K] (hs : finrank (adjoin k (range z)) K ≤ s) (top : adjoin (adjoin k (range z)) {b} = ⊤) (hb : H k z c' b)
include hs top hb
omit top in
open Polynomial in
theorem w895915 : ∃ p ≠ (0 : MvPolynomial ι k), p.totalDegree ≤ c' * s * s ∧ ∀ O, Over k O → (∀ i, z i ∈ O) → O.valuation (MvPolynomial.aeval z p) = 1 →
    w862183 O b (minpoly (adjoin k (range z)) b) := by
  have := w803620.w684624 k (adjoin k (range z))
  have i := IsIntegral.of_finite (adjoin k (range z)) b
  have h := ev hb (derivative (minpoly _ b)) fun i => ⟨i + 1, by rw [coeff_derivative, Nat.cast_succ]⟩
  obtain ⟨r, ψ, w575353, e, h1, h2⟩ := v111333 h ((minpoly.irreducible i).separable.aeval_derivative_ne_zero (minpoly.aeval _ b))
  obtain ⟨p, e', d⟩ := w455305 w589699 hz r.2 h2
  refine ⟨p, fun q => w575353 (Subtype.ext (by rw [e', q, map_zero]; rfl)), d.trans (Nat.mul_le_mul (Nat.mul_le_mul_left _ hs) hs), fun O o m q =>
    ⟨minpoly.monic i, minpoly.aeval _ b, fun n => (O.valuation_le_one_iff _).1 ((v010477 hb O o n).trans_eq (by rw [w038255 m, one_pow, one_pow])), ?_⟩⟩
  exact v122109 ((congrArg _ (e.symm.trans e')).trans q) ((h1 O o).trans_eq (by rw [w038255 m, one_pow])) ((h O o).trans_eq (by rw [w038255 m, one_pow]))
theorem v800205 {α : Type} [Fintype α] {f : α → K} (li : LinearIndependent k f) (h : ∀ x, H k z c (f x)) : card α ≤ s * (c + c' * s + 1) ^ card ι := by
  classical
  have := w803620.w684624 k (adjoin k (range z))
  let pb := (adjoin.powerBasis (IsIntegral.of_finite (adjoin k (range z)) b)).map ((equivOfEq top).trans topEquiv)
  let T : K →ₗ[k] Fin pb.dim → K := LinearMap.pi fun i =>
    (((Algebra.linearMap _ K).comp (Algebra.trace (adjoin k (range z)) K)).restrictScalars k).comp (LinearMap.mulRight k (pb.basis i))
  have inj : LinearMap.ker T = ⊥ := LinearMap.ker_eq_bot'.2 fun x e => (traceForm_nondegenerate (adjoin k (range z)) K).1 x fun y =>
    LinearMap.congr_fun (pb.basis.ext (f₂ := 0) fun i => Subtype.ext (congrFun e i)) y
  let g := fun β : ι → Fin (c + c' * s + 1) => ∏ i, z i ^ (β i : ℕ)
  have mem : ∀ x i, T (f x) i ∈ Submodule.span k (range g) := fun x i => by
    have hh : H k z (c + c' * s) (f x * pb.basis i) := (h x).mul (by
      rw [pb.basis_eq_pow]; exact (w462571 hb i).mono (Nat.mul_le_mul_left _ (i.2.le.trans (pb.finrank.ge.trans hs))))
    have p0 := minpoly.natDegree_pos (IsIntegral.of_finite (adjoin k (range z)) (f x * pb.basis i))
    obtain ⟨p, e, d⟩ := w455305 w589699 hz (Algebra.trace (adjoin k (range z)) K (f x * pb.basis i)).2 (c := c + c' * s) fun O o => by
      have := v010477 hh O o ((minpoly (adjoin k (range z)) (f x * pb.basis i)).natDegree - 1)
      rw [Nat.sub_sub_self p0, pow_one] at this
      change O.valuation (algebraMap (adjoin k (range z)) K _) ≤ _
      rw [trace_eq_finrank_mul_minpoly_nextCoeff, Polynomial.nextCoeff_of_natDegree_pos p0, map_mul, map_mul, map_neg, Valuation.map_neg, map_natCast]
      exact (mul_le_of_le_one_left' ((O.valuation_le_one_iff _).2 (natCast_mem O _))).trans this
    rw [show T (f x) i = _ from e, MvPolynomial.aeval_def, MvPolynomial.eval₂_eq']
    refine sum_mem fun β m => ?_
    rw [← Algebra.smul_def]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨fun i => ⟨β i, Nat.lt_succ_of_le
      ((MvPolynomial.monomial_le_degreeOf i m).trans ((MvPolynomial.degreeOf_le_totalDegree p i).trans d))⟩, rfl⟩)
  have := FiniteDimensional.span_of_finite k (finite_range g)
  have w079641 : LinearIndependent k fun x i => (⟨_, mem x i⟩ : Submodule.span k (range g)) :=
    LinearIndependent.of_comp ((Submodule.span k (range g)).subtype.compLeft _) (li.map' T inj)
  refine w079641.fintype_card_le_finrank.trans ?_
  rw [Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  exact Nat.mul_le_mul (pb.finrank.ge.trans hs) ((finrank_range_le_card g).trans (by simp))
theorem rel (n : card ι ≤ s) (w : Option ι → K) (w425015 : φ ≠ 0) (h : H k z c φ) (hw : ∀ o, H k z c (φ * w o)) :
    ∃ P ≠ (0 : MvPolynomial (Option ι) k), P.totalDegree ≤ (s + 1) * (s * ((s + 1) * c + c' * s + 1) ^ s) ∧ MvPolynomial.aeval w P = 0 := by
  classical
  by_contra! q
  obtain ⟨B, hB⟩ : ∃ B, B = (s + 1) * c + c' * s + 1 := ⟨_, rfl⟩
  obtain ⟨e, he⟩ : ∃ e, e = s * B ^ s := ⟨_, rfl⟩
  rw [← hB, ← he] at q
  have li := (w949994.W.box w e fun A d v => by_contra fun w160042 => q A w160042 (d.trans (Nat.mul_le_mul_right e (by simpa using n))) v).map'
    (LinearMap.mulLeft k (∏ _o : Option ι, φ ^ e)) (LinearMap.ker_eq_bot.2 (mul_right_injective₀ (Finset.prod_ne_zero_iff.2 fun _ _ => pow_ne_zero _ w425015)))
  have := v800205 w589699 hz hs top hb li (c := (s + 1) * c * e) fun x => by
    change H k z _ (_ * _)
    rw [← Finset.prod_mul_distrib]
    refine (w728137 _ (d := fun _ => c * e) fun o _ => ?_).mono (by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_option, smul_eq_mul, mul_assoc]; exact Nat.mul_le_mul_right _ (Nat.succ_le_succ n))
    have := (w462571 h (e - x o)).mul (w462571 (hw o) (x o))
    rwa [← mul_add, mul_pow, ← mul_assoc, ← pow_add, Nat.sub_add_cancel (Nat.lt_succ_iff.1 (x o).2)] at this
  rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_option, pow_succ'] at this
  have w747348 : 1 ≤ B := by omega
  have := this.trans (Nat.mul_le_mul_left s (Nat.pow_le_pow_left (show _ ≤ B * (e + 1) by
    rw [hB]; generalize (s + 1) * c = x; generalize c' * s = y; nlinarith [Nat.zero_le (y * e), Nat.zero_le x]) _))
  rw [mul_pow, ← mul_assoc] at this
  have := (Nat.le_of_mul_le_mul_right this (pow_pos e.succ_pos _)).trans (Nat.mul_le_mul_left s (Nat.pow_le_pow_right w747348 n))
  omega
end w258468.w402967.V

namespace w258468.w402967.V
open IntermediateField Set Module w258468.w935823.W
open w803620 (ht w862183)
open w955610 (Over)
open Fintype (card)
theorem w236842 {s M : ℕ} (hM : M = (s + 1) * (s * ((s + 1) * (s + 1 + s) + (s * s + s) * s + 1) ^ s)) : M * M * M + s * M ≤ W.w199358 6 (100 ^ 1) s := by
  have h : W.w488775 6 8 s M := hM ▸ .mul (.v639272 .v570375) (.mul .v570375 (.pow (.v639272 (.add (.mul (.v639272 .v570375) (.add (.v639272 .v570375) .v570375)) (.mul (.add (.mul .v570375 .v570375) .v570375) .v570375))) .v570375))
  exact W.w488775.mono (j := 11) (.add (.mul (.mul h h) h.mono) (.mul .v570375 h.mono))
theorem w706956 {k K ι : Type} [Field k] [Field K] [Algebra k K] [Fintype ι] [CharZero k] (w589699 : w258468.w736967) {z u : ι → K} {θ φ ψ : K} {s M : ℕ} (n : card ι ≤ s)
    (hz : IsTranscendenceBasis k z) (hs : finrank (adjoin k (range z)) K ≤ s) (top : adjoin k (insert θ (range z)) = ⊤) (w425015 : φ ≠ 0) (h1 : H k z s φ) (h2 : H k z s (φ * θ))
    (hu : IsTranscendenceBasis k u) (w155750 : ψ ≠ 0) (h3 : H k z s ψ) (h4 : ∀ i, H k z s (ψ * u i)) (hM : M = (s + 1) * (s * ((s + 1) * (s + 1 + s) + (s * s + s) * s + 1) ^ s)) :
    ∃ (p : MvPolynomial ι k) (θ : K) (χ : Polynomial (adjoin k (range u))), p ≠ 0 ∧ p.totalDegree ≤ M * M * M ∧ adjoin (adjoin k (range u)) {θ} = ⊤ ∧
      (∃ φ ≠ (0 : K), H k u (s * M) φ ∧ ∀ i, H k u (s * M) (φ * z i)) ∧
        ∀ O : ValuationSubring K, Over k O → (∀ i, u i ∈ O) → O.valuation (MvPolynomial.aeval u p) = 1 → w862183 O θ χ := by
  classical
  have := hz.isAlgebraic_field
  have := hu.isAlgebraic_field
  have := (w670583 (adjoin k (range z)) ((finite_range z).insert θ) top).2
  obtain ⟨t1, _⟩ := w670583 (adjoin k (range u)) ((finite_range z).insert θ) top
  have t0 : adjoin (adjoin k (range z)) {θ} = ⊤ := restrictScalars_injective k (by rw [adjoin_adjoin_left, union_singleton, top, restrictScalars_top])
  obtain ⟨r, χ, w575353, e, h5, -⟩ := v111333 h1 w425015
  have hb : H k z (s * s + s) (algebraMap _ K r * θ) := by rw [e, mul_assoc]; exact (h5.mono (Nat.mul_le_mul_left s hs)).mul h2
  have key : ∀ a ∈ Submodule.span k (insert θ (range z)), ∃ r : adjoin k (range u), r ≠ 0 ∧ H k u M r ∧ H k u M (r * a) ∧
      (minpoly (adjoin k (range u)) a).natDegree ≤ M := fun a m => by
    have ha : H k z (s + 1) (φ * a) := (Submodule.span_le (p := (w624951 k z (s + 1)).comap (LinearMap.mulLeft k φ))).2 (by
      rintro _ (rfl | ⟨i, rfl⟩)
      exacts [h2.mono s.le_succ, h1.mul (w922698 i)]) m
    obtain ⟨P, P0, d, e⟩ := rel w589699 hz.1 hs (gen w575353 t0) hb n (·.elim a u) (mul_ne_zero w425015 w155750) ((h1.mono s.le_succ).mul h3) fun o => by
      cases o with
      | none => exact mul_right_comm φ a ψ ▸ ha.mul h3
      | some i => exact mul_assoc φ ψ (u i) ▸ (h1.mono s.le_succ).mul (h4 i)
    exact lead hu.1 P0 (d.trans hM.ge) e
  obtain ⟨t, m, t2⟩ := w844389 _ t1
  obtain ⟨l, w702372, -, hl, d⟩ := key t m
  rw [← adjoin.finrank (.of_finite _ t), t2, finrank_top'] at d
  obtain ⟨p, p0, dp, hp⟩ := w895915 w589699 hu.1 d hl
  choose g w586492 g1 g2 _ using fun i => key (z i) (Submodule.subset_span (.inr ⟨i, rfl⟩))
  have w942729 : ∑ _i : ι, M ≤ s * M := by rw [Finset.sum_const, smul_eq_mul]; exact Nat.mul_le_mul_right M n
  refine ⟨p, _, _, p0, dp, gen w702372 t2, ⟨∏ i, g i, Finset.prod_ne_zero_iff.2 fun i _ e => w586492 i (Subtype.ext e), (w728137 _ fun i _ => g1 i).mono w942729, fun i => ?_⟩, hp⟩
  rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ i), mul_assoc]
  exact ((w728137 _ fun i _ => g1 i).mul (g2 i)).mono ((Finset.sum_erase_add _ (fun _ => M) (Finset.mem_univ i)).trans_le w942729)
end w258468.w402967.V
