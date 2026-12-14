import P.M57778
import P.M86264
import P.M13486
import P.M90400

set_option autoImplicit false
noncomputable section
namespace w258468.w496427.V
open IntermediateField GT w955610 Set w803620 w803620.w852492 Module
open MvPolynomial (aeval totalDegree optionEquivLeft)
open Fintype (card)
theorem v952775 {s S C : ℕ} (e : S = (s + 1) ^ (s + 1)) (h : C ≤ W.w199358 6 (100 ^ 3 * (S + 1)) S) : C ≤ ack 8 (s + 1) := by
  obtain ⟨a1, a2⟩ := W.w641148 (k := 6) (x := s) le_rfl
  have a3 := (W.w641148 (k := 6) (x := ack 6 s) le_rfl).1
  have w560602 : ack 6 (ack 6 s) ≤ ack 8 s := ((ack_mono_right 6 (ack_mono_left s (by omega))).trans_eq (ack_succ_succ 6 s).symm).trans (ack_succ_right_le_ack_succ_left 7 s)
  refine (h.trans W.w895310).trans ((ack_mono_right 7 (le_trans ?_ (a3.trans w560602))).trans_eq (ack_succ_succ 7 s).symm)
  have w531508 : S ≤ ack 6 s := e.trans_le (((Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right (by omega) (by omega))).trans a1)
  generalize ack 6 s = A at a2 w531508 ⊢
  refine le_trans ?_ (Nat.pow_le_pow_right (by omega) (show 3 + 1 ≤ A + 2 by omega))
  have := Nat.mul_le_mul_right (A + 2) (Nat.pow_le_pow_left (show 250 ≤ A + 2 by omega) 3)
  rw [pow_succ (A + 2)]
  omega
variable {q k F K Ω R Ω' R' σ τ κ : Type} [Field q] [Field k] [Field F] [Field K] [Field Ω] [Field R] [Field Ω'] [Field R'] {s : ℕ}
theorem ev [Algebra k R] [Algebra F R'] (j : R →+* R') (f : k →+* F) (hc : ∀ c, j (algebraMap k R c) = algebraMap F R' (f c)) (x : σ → R) (P : MvPolynomial σ k) :
    aeval (j ∘ x) (MvPolynomial.map f P) = j (aeval x P) := by
  rw [MvPolynomial.map_aeval, MvPolynomial.aeval_def, MvPolynomial.eval₂_map, show (algebraMap F R').comp f = j.comp (algebraMap k R) from RingHom.ext fun c => (hc c).symm]
  rfl
theorem v201174 (f : k →+* F) (P : MvPolynomial σ k) : (MvPolynomial.map f P).totalDegree = P.totalDegree := by
  rw [totalDegree, totalDegree, MvPolynomial.support_map_of_injective P f.injective]
variable [Fintype σ] [Fintype τ] [Fintype κ]
theorem v325187 [Algebra q k] (P : MvPolynomial σ k) (l : P.totalDegree ≤ s) : ∃ (k₀ : IntermediateField q k) (P₀ : MvPolynomial σ k₀), v021549 q k₀ ∧
    Algebra.trdeg q k₀ ≤ ((s + 1) ^ card σ : ℕ) ∧ MvPolynomial.map (algebraMap k₀ k) P₀ = P := by
  classical
  let E := adjoin q (range fun α : P.support => P.coeff α)
  let c : P.support → E := fun α => ⟨P.coeff α, subset_adjoin _ _ ⟨α, rfl⟩⟩
  have top : adjoin q (range c) = ⊤ := w887455 E _ (adjoin.mono _ _ _ (range_subset_iff.2 fun α => ⟨c α, ⟨α, rfl⟩, rfl⟩))
  obtain ⟨P₀, e⟩ := (MvPolynomial.mem_range_map_iff_coeffs_subset (f := algebraMap E k) (x := P)).2 fun a m => by
    obtain ⟨α, u, rfl⟩ := MvPolynomial.mem_coeffs_iff.1 m
    exact ⟨c ⟨α, u⟩, rfl⟩
  have := w897264.w084031 (Algebra.adjoin q (range c)) top fun x m => isAlgebraic_algebraMap (⟨x, Algebra.subset_adjoin m⟩ : Algebra.adjoin q (range c))
  refine ⟨E, P₀, show (⊤ : IntermediateField q E).FG from top ▸ fg_adjoin_of_finite (finite_range c),
    (Algebra.IsAlgebraic.trdeg_le_cardinalMk q (range c)).trans (Cardinal.mk_range_le.trans ?_), e⟩
  rw [Cardinal.mk_coe_finset, Nat.cast_le]
  refine (Finset.card_le_card_of_injOn (t := Fintype.piFinset fun _ => Finset.range (s + 1)) (fun α : σ →₀ ℕ => (α : σ → ℕ)) (fun α m => Finset.mem_coe.2 (Fintype.mem_piFinset.2 fun i =>
    Finset.mem_range.2 (Nat.lt_succ_of_le (((MvPolynomial.monomial_le_degreeOf i m).trans (MvPolynomial.degreeOf_le_totalDegree P i)).trans l)))) DFunLike.coe_injective.injOn).trans_eq ?_
  simp
section
variable [Algebra k K] {z : σ → K}
theorem v176317 {O : ValuationSubring K} (o : Over k O) {p : MvPolynomial σ k} (l : p.totalDegree ≤ s) : O.valuation (aeval z p) ≤ ht z O ^ s := by
  rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq']
  refine O.valuation.map_sum_le fun α m => ?_
  rw [map_mul, map_prod]
  refine (mul_le_of_le_one_left' ((O.valuation_le_one_iff _).2 (o _))).trans ((Finset.prod_le_prod fun i _ => (map_pow _ _ _).trans_le (pow_le_pow_left' (w647261 z O i) _)).trans ?_)
  rw [Finset.prod_pow_eq_pow_sum]
  exact pow_le_pow_right₀ (w017923 z O) (((Finsupp.sum_fintype α (fun _ e => e) fun _ => rfl).ge.trans (MvPolynomial.le_totalDegree m)).trans l)
theorem w410564 {θ : K} {P : MvPolynomial (Option σ) k} (w465623 : AlgebraicIndependent k z) (top : adjoin k (range fun o : Option σ => o.elim θ z) = ⊤) (p0 : P ≠ 0)
    (e : aeval (fun o : Option σ => o.elim θ z) P = 0) (l : P.totalDegree ≤ s) : IsTranscendenceBasis k z ∧ finrank (adjoin k (range z)) K ≤ s ∧ adjoin k (insert θ (range z)) = ⊤ ∧
      ∃ φ ≠ (0 : K), ∀ O, Over k O → O.valuation φ * ht ![θ] O ≤ ht z O ^ s := by
  rw [w186993.S.opt] at e
  have q0 : optionEquivLeft k σ P ≠ 0 := (EmbeddingLike.map_ne_zero_iff).2 p0
  have w087246 : (optionEquivLeft k σ P).natDegree ≤ s := (MvPolynomial.natDegree_optionEquivLeft _ P).trans_le ((MvPolynomial.degreeOf_le_totalDegree P _).trans l)
  have w105579 := fun i => (MvPolynomial.totalDegree_coeff_optionEquivLeft_le _ _ P i).trans l
  generalize optionEquivLeft k σ P = Q at e q0 w087246 w105579
  let ψ : MvPolynomial σ k →+* adjoin k (range z) := (aeval z).toRingHom.codRestrict _ fun p => algebra_adjoin_le_adjoin _ _ ((Algebra.adjoin_range_eq_range_aeval k z).ge ⟨p, rfl⟩)
  have c0 : Q.map ψ ≠ 0 := (Polynomial.map_ne_zero_iff fun a b h => w465623 (congrArg Subtype.val h)).2 q0
  have c1 : Polynomial.aeval θ (Q.map ψ) = 0 := (Polynomial.eval₂_map _ _ _).trans e
  have al : IsAlgebraic (adjoin k (range z)) θ := ⟨_, c0, c1⟩
  have t1 : adjoin (adjoin k (range z)) {θ} = ⊤ := top_unique ((adjoin_eq_top_of_adjoin_eq_top k top).ge.trans (adjoin_le_iff.2 (range_subset_iff.2 (Option.forall.2
    ⟨subset_adjoin _ _ rfl, fun i => IntermediateField.algebraMap_mem _ (⟨z i, subset_adjoin _ _ ⟨i, rfl⟩⟩ : adjoin k (range z))⟩))))
  refine ⟨w465623.isTranscendenceBasis_iff_isAlgebraic.2 (w897264.w084031 _ top (forall_mem_range.2 (Option.forall.2 ⟨isAlgebraic_adjoin_iff.1 al, fun i =>
    isAlgebraic_adjoin_iff.1 (w885977 (subset_adjoin _ _ ⟨i, rfl⟩))⟩))), ?_, top_unique (top.ge.trans (adjoin.mono _ _ _ (range_subset_iff.2 (Option.forall.2
      ⟨.inl rfl, fun i => .inr ⟨i, rfl⟩⟩)))), aeval z Q.leadingCoeff, fun h => Polynomial.leadingCoeff_ne_zero.2 q0 (w465623 (h.trans (map_zero _).symm)), fun O o => ?_⟩
  · rw [← finrank_top', ← t1, adjoin.finrank al.isIntegral]
    exact ((Polynomial.natDegree_le_natDegree (minpoly.degree_le_of_ne_zero _ θ c0 c1)).trans Polynomial.natDegree_map_le).trans w087246
  obtain ⟨β, m, w564077, h⟩ := w549013 ![θ] O
  have h1 := (w017923 ![θ] O).trans_eq h.symm
  rw [← h]
  rcases m with rfl | ⟨i, rfl⟩
  · rw [map_one, mul_one]
    exact v176317 o (w105579 _)
  rw [Matrix.cons_val_fin_one] at h1 ⊢
  rw [Polynomial.eval₂_eq_sum_range, Finset.sum_range_succ, add_eq_zero_iff_neg_eq] at e
  refine le_of_mul_le_mul_right (a := O.valuation θ ^ Q.natDegree) ?_ (pow_pos (zero_lt_one.trans_le h1) _)
  rw [mul_right_comm, ← map_pow, ← map_mul, ← map_mul]
  refine (congrArg (fun a => O.valuation (a * θ)) e).ge.trans ?_
  rw [neg_mul, Valuation.map_neg, Finset.sum_mul]
  refine O.valuation.map_sum_le fun i m => ?_
  rw [mul_assoc, ← pow_succ, map_mul, map_pow, map_pow]
  exact mul_le_mul' (v176317 o (w105579 i)) (pow_le_pow_right₀ h1 (Finset.mem_range.1 m))
end
variable [Algebra Ω R]
abbrev w351761 (t : τ → Ω) (y : κ → R) (θ : R) : Option (τ ⊕ κ) → R := (·.elim θ (Sum.elim (algebraMap Ω R ∘ t) y))
structure w063846 [Algebra k Ω] [Algebra k R] (t : τ → Ω) (y : κ → R) (θ : R) (P : MvPolynomial (Option (τ ⊕ κ)) k) : Prop where
  w109547 : AlgebraicIndependent k t
  yi : AlgebraicIndependent Ω y
  top : adjoin k (range (w351761 t y θ)) = ⊤
  ne : P ≠ 0
  ev : aeval (w351761 t y θ) P = 0
variable [Algebra k Ω] [Algebra k R] [IsScalarTower k Ω R] {t : τ → Ω} {y : κ → R} {θ : R} {P : MvPolynomial (Option (τ ⊕ κ)) k}
omit [Fintype τ] [Fintype κ] in
theorem w063846.w465623 (h : w063846 t y θ P) : AlgebraicIndependent k (Sum.elim (algebraMap Ω R ∘ t) y) := by
  have := (h.w109547.sumElim_comp h.yi).comp Sum.swap Sum.swap_leftInverse.injective
  rwa [Sum.elim_swap] at this
theorem w063846.v042171 (h : w063846 t y θ P) : IsTranscendenceBasis k t ∧ IsTranscendenceBasis Ω y ∧ v021549 k Ω ∧ v021549 Ω R := by
  have e := (trdeg_add_eq k Ω (A := R)).trans (w410564 h.w465623 h.top h.ne h.ev le_rfl).1.cardinalMk_eq_trdeg.symm
  have a := h.w109547.cardinalMk_le_trdeg
  have b := h.yi.cardinalMk_le_trdeg
  have f : v021549 k R := show (⊤ : IntermediateField k R).FG from h.top ▸ fg_adjoin_of_finite (finite_range _)
  rw [Cardinal.mk_sum, Cardinal.lift_id, Cardinal.lift_id] at e
  refine ⟨h.w109547.isTranscendenceBasis_of_trdeg_le_of_finite ((Cardinal.add_le_add_iff_of_lt_aleph0 (Cardinal.lt_aleph0_of_finite κ)).1 ((add_le_add le_rfl b).trans_eq e)),
    h.yi.isTranscendenceBasis_of_trdeg_le_of_finite ((Cardinal.add_le_add_iff_of_lt_aleph0 (Cardinal.lt_aleph0_of_finite τ)).1
      ((add_le_add le_rfl a).trans_eq ((add_comm _ _).trans (e.trans (add_comm _ _))))), ?_, f.top Ω⟩
  have := essFiniteType_iff.2 (GT.w283778.w642101 (le_top (a := (⊤ : IntermediateField k Ω).map (IsScalarTower.toAlgHom k Ω R))) f)
  exact essFiniteType_iff.1 (Algebra.EssFiniteType.of_surjective ((⊤ : IntermediateField k Ω).equivMap (IsScalarTower.toAlgHom k Ω R)).symm.toAlgHom (AlgEquiv.surjective _))
theorem w063846.up [Algebra k F] [Algebra F Ω'] [Algebra Ω' R'] [Algebra F R'] [IsScalarTower F Ω' R'] [Algebra k Ω'] [IsScalarTower k F Ω'] [Algebra Ω Ω'] [Algebra Ω R'] [IsScalarTower Ω Ω' R']
    {j₀ : Ω →ₐ[k] Ω'} {j : R →ₐ[Ω] R'} (e : ∀ a, algebraMap Ω Ω' a = j₀ a) (f₀ : v810589 F j₀) (f₁ : v810589 Ω' j) (h : w063846 t y θ P) :
    w063846 (j₀ ∘ t) (j ∘ y) (j θ) (MvPolynomial.map (algebraMap k F) P) := by
  have e1 : ∀ a, j (algebraMap Ω R a) = algebraMap Ω' R' (j₀ a) := fun a => by rw [j.commutes, ← e, ← IsScalarTower.algebraMap_apply]
  have e2 : ∀ c, j (algebraMap k R c) = algebraMap F R' (algebraMap k F c) := fun c => by
    rw [IsScalarTower.algebraMap_apply k Ω R, e1, j₀.commutes, IsScalarTower.algebraMap_apply k F Ω', ← IsScalarTower.algebraMap_apply]
  have ex : w351761 (j₀ ∘ t) (j ∘ y) (j θ) = (j : R →+* R') ∘ w351761 t y θ := funext fun o => by
    rcases o with _ | i | i
    exacts [rfl, (e1 _).symm, rfl]
  refine ⟨(w562357 f₀ h.v042171.1).1, (w562357 f₁ h.v042171.2.1).1, ?_, fun z => h.ne (MvPolynomial.map_injective _ (algebraMap k F).injective (z.trans (map_zero _).symm)), ?_⟩
  all_goals rw [ex]
  · obtain ⟨E, hE⟩ : ∃ E, E = adjoin F (range ((j : R →+* R') ∘ w351761 t y θ)) := ⟨_, rfl⟩
    have m1 : ∀ r, j r ∈ E := fun r => w471619 (j : R →+* R') E.toSubfield (fun c => (e2 c).symm ▸ E.algebraMap_mem _)
      (forall_mem_range.2 fun o => hE.ge (subset_adjoin _ _ ⟨o, rfl⟩)) (h.top.ge mem_top)
    have w066881 : ∀ w, algebraMap Ω' R' w ∈ E := fun w => w471619 (algebraMap Ω' R') E.toSubfield (fun c => IsScalarTower.algebraMap_apply F Ω' R' c ▸ E.algebraMap_mem c)
      (forall_mem_range.2 fun a => e1 a ▸ m1 _) (f₀.1.ge mem_top)
    exact hE ▸ top_unique fun a _ => w471619 (RingHom.id _) E.toSubfield w066881 (forall_mem_range.2 m1) (f₁.1.ge mem_top)
  · rw [V.ev (j : R →+* R') _ e2, h.ev, map_zero]
theorem w063846.w807418 [Algebra q k] [Algebra q Ω] [Algebra q R] [IsScalarTower q k Ω] [IsScalarTower q Ω R] {P₀ : MvPolynomial (Option (τ ⊕ κ)) q} (h : w063846 t y θ (MvPolynomial.map (algebraMap q k) P₀))
    (w281695 : v775441 Ω R) : ∃ (Ω₀ : IntermediateField q Ω) (R₀ : IntermediateField Ω₀ R) (t₀ : τ → Ω₀) (y₀ : κ → R₀) (w930615 : R₀), w063846 t₀ y₀ w930615 P₀ ∧ v810589 Ω R₀.val ∧ v775441 Ω₀ R₀ := by
  obtain ⟨Ω₀, h₀⟩ : ∃ Ω₀ : IntermediateField q Ω, ∀ x, x ∈ Ω₀ ↔ algebraMap Ω R x ∈ adjoin q (range (w351761 t y θ)) :=
    ⟨(adjoin q (range (w351761 t y θ))).comap (IsScalarTower.toAlgHom q Ω R), fun _ => Iff.rfl⟩
  obtain ⟨R₀, h₁⟩ : ∃ R₀ : IntermediateField Ω₀ R, ∀ a, a ∈ R₀ ↔ a ∈ adjoin q (range (w351761 t y θ)) :=
    ⟨(adjoin q (range (w351761 t y θ))).toSubfield.toIntermediateField fun c => (h₀ c.1).1 c.2, fun _ => Iff.rfl⟩
  have m := fun o => subset_adjoin q _ (mem_range_self (f := w351761 t y θ) o)
  let t₀ : τ → Ω₀ := fun i => ⟨t i, (h₀ _).2 (m (some (.inl i)))⟩
  let y₀ : κ → R₀ := fun i => ⟨y i, (h₁ _).2 (m (some (.inr i)))⟩
  let w930615 : R₀ := ⟨θ, (h₁ _).2 (m none)⟩
  have ex : (R₀.val : R₀ →+* R) ∘ w351761 t₀ y₀ w930615 = w351761 t y θ := funext fun o => by
    rcases o with _ | i | i <;> rfl
  have d : w063846 t₀ y₀ w930615 P₀ := ⟨.of_comp Ω₀.val (h.w109547.restrictScalars (algebraMap q k).injective), .of_comp R₀.val (h.yi.restrictScalars (algebraMap Ω₀ Ω).injective),
    top_unique fun a _ => by
      obtain ⟨b, u, v⟩ := (adjoin_map q (range (w351761 t₀ y₀ w930615)) (R₀.val.restrictScalars q)).ge (show a.1 ∈ _ by
        rw [← range_comp]
        exact (congrArg (fun f => a.1 ∈ adjoin q (range f)) ex).mpr ((h₁ _).1 a.2))
      exact (Subtype.ext v : b = a) ▸ u,
    fun z => h.ne (by rw [z, map_zero]), (R₀.val : R₀ →+* R).injective (by
      rw [← V.ev (R₀.val : R₀ →+* R) (algebraMap q k) fun c => (IsScalarTower.algebraMap_apply q Ω R c).trans (by
        rw [IsScalarTower.algebraMap_apply q k Ω, ← IsScalarTower.algebraMap_apply]), ex, h.ev, map_zero])⟩
  refine ⟨Ω₀, R₀, t₀, y₀, w930615, d, ⟨top_unique ((adjoin_eq_top_of_adjoin_eq_top k h.top).ge.trans (adjoin.mono _ _ _ (range_subset_iff.2 fun o => ⟨⟨_, (h₁ _).2 (m o)⟩, rfl⟩))),
    h.v042171.2.1.cardinalMk_eq_trdeg.symm.trans d.v042171.2.1.cardinalMk_eq_trdeg⟩, fun a al => ?_⟩
  obtain ⟨x, hx⟩ := mem_bot.1 (w281695 a ((al.algebraMap (A := R)).tower_top Ω))
  exact mem_bot.2 ⟨⟨x, (h₀ x).2 (hx.symm ▸ (h₁ _).1 a.2)⟩, Subtype.ext hx⟩
variable (k Ω R) in
abbrev v568754 (n : ℕ) : Prop := w225957 k Ω R (Fin n) fun L _ _ _ _ _ => ∃ W : IntermediateField k L, w909576 k W ∧ Algebra.IsAlgebraic (adjoin Ω (W : Set L)) L
variable (k Ω R) in
def w153377 (n : ℕ) : Prop := ∃ (L : Type) (_ : Field L) (_ : Algebra Ω L) (ι : Fin n → R →ₐ[Ω] L), v499093 ι ∧ ∃ (C : Type) (_ : Field C) (_ : Algebra k C) (c : C →+* L),
  (∀ x, c (algebraMap k C x) = algebraMap Ω L (algebraMap k Ω x)) ∧ w909576 k C ∧ ∀ a : L, IsAlgebraic (adjoin Ω (range c)) a
variable (sub : w456900) (down : w825979) (w401430 : w357598) (pow : w896348) (cmp : w803620.w720146) (w670872 : w994896) {n : ℕ}
section
omit [Algebra k R] [IsScalarTower k Ω R]
include pow
theorem w729349 [CharZero Ω] (f : v021549 Ω R) (h : v568754 k Ω R n) : w153377 k Ω R n := by
  obtain ⟨L, _, _, ι, p⟩ := pow.1 Ω R f (Fin n)
  let _ : Algebra k L := ((algebraMap Ω L).comp (algebraMap k Ω)).toAlgebra
  have : IsScalarTower k Ω L := .of_algebraMap_eq fun _ => rfl
  obtain ⟨W, g, a⟩ := h L ι p
  refine ⟨L, _, _, ι, p, W, _, _, algebraMap W L, fun _ => rfl, g, ?_⟩
  rw [show range (algebraMap W L) = W from Subtype.range_coe]
  exact a.isAlgebraic
include sub cmp
theorem all {Ω₀ R₀ : Type} [Field Ω₀] [Field R₀] [CharZero q] [Algebra q k] [Algebra q Ω₀] [Algebra Ω₀ Ω] [Algebra Ω₀ R] [IsScalarTower Ω₀ Ω R] [Algebra Ω₀ R₀]
    (hq : ∀ x : q, algebraMap Ω₀ Ω (algebraMap q Ω₀ x) = algebraMap k Ω (algebraMap q k x)) (j : R₀ →ₐ[Ω₀] R) (fr : w803620.v810589 Ω j) (f₀ : v021549 Ω₀ R₀) (w725080 : v775441 Ω₀ R₀)
    (f : v021549 Ω R) (w281695 : v775441 Ω R) (n0 : 0 < n) (h : w153377 q Ω₀ R₀ n) {n' : ℕ} (le : n ≤ n') : v568754 k Ω R n' := by
  have := w684624 q k
  have := w684624 q Ω₀
  have := w684624 k Ω
  obtain ⟨L₀, _, _, ι₀, p₀, C, _, _, c, hc, w153652, al⟩ := h
  intro L _ _ _ _ ι p
  let _ : Algebra Ω₀ L := ((algebraMap Ω L).comp (algebraMap Ω₀ Ω)).toAlgebra
  have : IsScalarTower Ω₀ Ω L := .of_algebraMap_eq fun _ => rfl
  let _ : Algebra q L := ((algebraMap k L).comp (algebraMap q k)).toAlgebra
  have : IsScalarTower q k L := .of_algebraMap_eq fun _ => rfl
  obtain ⟨κ, _, y, hy⟩ := w897264.w163539 f₀
  obtain ⟨E, _, _, v, ι₁, p₁, e₁⟩ := v324096 (fun i => ((ι i).restrictScalars Ω₀).comp j) hy
    (((pow.2 Ω R f w281695 L _ ι p).2.2.2.1 κ _ (w562357 fr hy)).1.restrictScalars (algebraMap Ω₀ Ω).injective)
  choose α hα using fun e : Fin n ↪ Fin n' => (pow.2 Ω₀ R₀ f₀ w725080 L₀ _ ι₀ p₀).2.2.2.2.2.2 E _ ι₁ e p₁
  let β : (Fin n ↪ Fin n') → C →ₐ[q] L := fun e => ⟨((v.comp (α e) : L₀ →ₐ[Ω₀] L) : L₀ →+* L).comp c, fun x => ((congrArg (v.comp (α e)) (hc x)).trans ((v.comp (α e)).commutes _)).trans
    ((congrArg (algebraMap Ω L) (hq x)).trans (IsScalarTower.algebraMap_apply k Ω L _).symm)⟩
  have h1 (x : Ω) : IsAlgebraic (adjoin Ω ((⨆ e, adjoin k (range (β e)) :) : Set L)) (algebraMap Ω L x) := w885977 (IntermediateField.algebraMap_mem _ x)
  refine ⟨⨆ e, adjoin k (range (β e)), cmp k L _ _ fun e => w451419 sub (β e) w153652, ⟨fun a => w509251 (RingHom.id L) h1 (fun b m => ?_) ((w652567 p).ge mem_top)⟩⟩
  obtain ⟨i, r, rfl⟩ := mem_iUnion.1 m
  refine w509251 (ι i : R →+* L) (fun x => ((ι i).commutes x).symm ▸ h1 x) (forall_mem_range.2 fun r => ?_) (fr.1.ge mem_top)
  obtain ⟨e, rfl⟩ : ∃ e : Fin n ↪ Fin n', e ⟨0, n0⟩ = i := ⟨(Fin.castLEEmb le).trans (Equiv.swap (Fin.castLE le ⟨0, n0⟩) i).toEmbedding, Equiv.swap_apply_left (Fin.castLE le ⟨0, n0⟩) i⟩
  have h2 : IsAlgebraic (adjoin Ω ((⨆ e, adjoin k (range (β e)) :) : Set L)) (v (α e (ι₀ ⟨0, n0⟩ r))) :=
    w250809 ((v.comp (α e) : L₀ →ₐ[Ω₀] L) : L₀ →+* L) (fun d => w509251 (S := range c) ((v.comp (α e) : L₀ →ₐ[Ω₀] L) : L₀ →+* L) (fun x => ((v.comp (α e)).commutes x).symm ▸ h1 (algebraMap Ω₀ Ω x))
      (forall_mem_range.2 fun b => w885977 (subset_adjoin Ω _ (le_iSup (fun e => adjoin k (range (β e))) e (subset_adjoin k (range (β e)) ⟨b, rfl⟩)))) d.2) (al _)
  rw [hα, e₁] at h2
  exact h2
end
def w662836 (P : MvPolynomial (Option (τ ⊕ κ)) k) (Q : ∀ (Ω R : Type) [Field Ω] [Field R] [Algebra Ω R] [Algebra k Ω], Prop) : Prop :=
  ∀ (Ω R : Type) [Field Ω] [Field R] [Algebra Ω R] [Algebra k Ω] [Algebra k R] [IsScalarTower k Ω R] (t : τ → Ω) (y : κ → R) θ, w063846 t y θ P → v775441 Ω R → w909576 Ω R → Q Ω R
include sub down w401430 pow w670872 in
theorem w746355 [CharZero k] [Algebra k F] [IsAlgClosed F] [Algebra.IsAlgebraic k F] (hn : w662836 (MvPolynomial.map (algebraMap k F) P) fun Ω R _ _ _ _ => v568754 F Ω R n) :
    w662836 P fun Ω R _ _ _ _ => w153377 k Ω R n := by
  intro Ω R _ _ _ _ _ _ t y θ d w281695 g
  have := w684624 k Ω
  obtain ⟨-, hy, f, -⟩ := d.v042171
  obtain ⟨Ω', _, _, _, _, j₀, f₀⟩ := w401430.2 k Ω f F
  let _ : Algebra Ω Ω' := j₀.toRingHom.toAlgebra
  have := w684624 k Ω'
  obtain ⟨R', _, _, _, _, j₁, f₁⟩ := w401430.2 Ω R g.1 Ω'
  let _ : Algebra F R' := ((algebraMap Ω' R').comp (algebraMap F Ω')).toAlgebra
  have : IsScalarTower F Ω' R' := .of_algebraMap_eq fun _ => rfl
  have w971688 : v021549 Ω' R' := w839828 j₁ g.1 f₁.1
  have w574477 := (w401430.1 Ω Ω' R' R j₁ g.1 w281695 f₁).1
  obtain ⟨L', _, _, ι', p'⟩ := pow.1 Ω' R' w971688 (Fin n)
  let _ : Algebra F L' := ((algebraMap Ω' L').comp (algebraMap F Ω')).toAlgebra
  have : IsScalarTower F Ω' L' := .of_algebraMap_eq fun _ => rfl
  let _ : Algebra Ω L' := ((algebraMap Ω' L').comp (algebraMap Ω Ω')).toAlgebra
  have : IsScalarTower Ω Ω' L' := .of_algebraMap_eq fun _ => rfl
  let _ : Algebra k L' := ((algebraMap Ω' L').comp (algebraMap k Ω')).toAlgebra
  have : IsScalarTower k F L' := .of_algebraMap_eq fun c => congrArg (algebraMap Ω' L') (IsScalarTower.algebraMap_apply k F Ω' c)
  have : IsScalarTower k Ω L' := .of_algebraMap_eq fun c => congrArg (algebraMap Ω' L') (j₀.commutes c).symm
  obtain ⟨W, w327204, w841399⟩ := hn Ω' R' _ _ _ (d.up (fun _ => rfl) f₀ f₁) w574477 (w635750 sub j₁ g f₁.1) L' ι' p'
  obtain ⟨L, _, _, v, ι, p, e⟩ := v324096 (fun i => ((ι' i).restrictScalars Ω).comp j₁) hy
    (((pow.2 Ω' R' w971688 w574477 L' _ ι' p').2.2.2.1 κ _ (w562357 f₁ hy)).1.restrictScalars (algebraMap Ω Ω').injective)
  let _ : Algebra k L := ((algebraMap Ω L).comp (algebraMap k Ω)).toAlgebra
  have : IsScalarTower k Ω L := .of_algebraMap_eq fun _ => rfl
  have top : adjoin F (range (v.restrictScalars k)) = ⊤ := by
    have m1 (x : Ω') : algebraMap Ω' L' x ∈ adjoin F (range (v.restrictScalars k)) := w471619 (algebraMap Ω' L') (adjoin F (range (v.restrictScalars k))).toSubfield
      (fun c => IntermediateField.algebraMap_mem _ c) (forall_mem_range.2 fun x => subset_adjoin _ _ ⟨algebraMap Ω L x, v.commutes x⟩) (f₀.1.ge mem_top)
    refine top_unique fun a _ => w471619 (RingHom.id _) (adjoin F (range (v.restrictScalars k))).toSubfield m1 (fun b m => ?_) ((w652567 p').ge mem_top)
    obtain ⟨i, r, rfl⟩ := mem_iUnion.1 m
    exact w471619 (ι' i : R' →+* L') (adjoin F (range (v.restrictScalars k))).toSubfield (fun x => ((ι' i).commutes x).symm ▸ m1 x)
      (forall_mem_range.2 fun r => subset_adjoin F (range (v.restrictScalars k)) ⟨ι i r, e i r⟩) (f₁.1.ge mem_top)
  obtain ⟨C, _, _, c, w153652, le⟩ := w737275 down w670872 (f.trans (pow.2 Ω R g.1 w281695 L _ ι p).1) (v.restrictScalars k) top W w327204
  refine ⟨L, _, _, ι, p, C, _, _, c, c.commutes, w153652, fun a => ?_⟩
  let _ : Algebra L L' := v.toRingHom.toAlgebra
  have m (b : L) (h : b ∈ adjoin Ω (range (c : C →+* L))) : IsAlgebraic (adjoin Ω (range (c : C →+* L))) (v b) := (w885977 h).algebraMap
  have w976298 (x : Ω) : IsAlgebraic (adjoin Ω (range (c : C →+* L))) (algebraMap Ω L' x) := v.commutes x ▸ m _ (IntermediateField.algebraMap_mem _ x)
  have hq (x : F) : IsAlgebraic (adjoin Ω (range (c : C →+* L))) (algebraMap F L' x) := w250809 (algebraMap F L') (fun x => by
    rw [← IsScalarTower.algebraMap_apply k F L', IsScalarTower.algebraMap_apply k Ω L']
    exact w976298 _) (Algebra.IsAlgebraic.isAlgebraic (R := k) x)
  exact (isAlgebraic_algebraMap_iff (algebraMap L L').injective).1 (w250809 (RingHom.id L') (fun d => w509251 (RingHom.id _)
    (fun x => w509251 (algebraMap Ω' L') hq (forall_mem_range.2 w976298) (f₀.1.ge mem_top))
    (fun w n => w509251 (RingHom.id _) hq (forall_mem_range.2 fun b => m _ (subset_adjoin _ _ ⟨b, rfl⟩)) (le n)) d.2) (w841399.isAlgebraic _))
include sub down pow cmp in
theorem w530723 [CharZero q] [Algebra q k] {P₀ : MvPolynomial (Option (τ ⊕ κ)) q} (hn : w662836 P₀ fun Ω R _ _ _ _ => ∃ m > 0, m ≤ n ∧ v568754 q Ω R m) :
    w662836 (MvPolynomial.map (algebraMap q k) P₀) fun Ω R _ _ _ _ => v568754 k Ω R n := by
  intro Ω R _ _ _ _ _ _ t y θ d w281695 g
  let _ : Algebra q Ω := ((algebraMap k Ω).comp (algebraMap q k)).toAlgebra
  have : IsScalarTower q k Ω := .of_algebraMap_eq fun _ => rfl
  let _ : Algebra q R := ((algebraMap Ω R).comp (algebraMap q Ω)).toAlgebra
  have : IsScalarTower q Ω R := .of_algebraMap_eq fun _ => rfl
  obtain ⟨Ω₀, R₀, t₀, y₀, w930615, d₀, fr, w725080⟩ := d.w807418 w281695
  have := w684624 q Ω₀
  have f₀ := d₀.v042171.2.2.2
  obtain ⟨m, m0, l, h⟩ := hn Ω₀ R₀ t₀ y₀ w930615 d₀ w725080 (down Ω₀ Ω R R₀ R₀.val f₀ fr g)
  exact all (q := q) (k := k) sub pow cmp (fun x => (IsScalarTower.algebraMap_apply q Ω₀ Ω x).symm) R₀.val fr f₀ w725080 g.1 w281695 m0 (w729349 pow f₀ h) l
include sub down w401430 pow cmp w670872 in
theorem v044035 [CharZero k] [CharZero q] (e : q →+* AlgebraicClosure k) (l : P.totalDegree ≤ s) (n0 : 0 < n) (H : ∀ (k₀ : Type) [Field k₀] [Algebra q k₀] (P₀ : MvPolynomial (Option (τ ⊕ κ)) k₀),
    v021549 q k₀ → Algebra.trdeg q k₀ ≤ ((s + 1) ^ card (Option (τ ⊕ κ)) : ℕ) → P₀.totalDegree ≤ s → w662836 P₀ fun Ω R _ _ _ _ => ∃ m > 0, m ≤ n ∧ v568754 k₀ Ω R m) :
    w662836 P fun Ω R _ _ _ _ => v568754 k Ω R n := by
  intro Ω R _ _ _ _ _ _ t y θ d w281695 g
  let _ := e.toAlgebra
  have l' := (v201174 (algebraMap k (AlgebraicClosure k)) P).trans_le l
  obtain ⟨k₀, P₀, f, tr, w188036⟩ := v325187 (q := q) _ l'
  have := w684624 q k₀
  have h := w530723 (k := AlgebraicClosure k) sub down pow cmp (H k₀ P₀ f tr ((v201174 _ P₀).ge.trans (w188036.symm ▸ l')))
  rw [w188036] at h
  exact all (q := k) (k := k) (Ω := Ω) (Ω₀ := Ω) (R₀ := R) sub pow cmp (fun _ => rfl) (.id Ω R) ⟨top_unique fun a _ => subset_adjoin _ _ ⟨a, rfl⟩, rfl⟩ g.1 w281695 g.1 w281695 n0
    (w746355 sub down w401430 pow w670872 h Ω R t y θ d w281695 g) le_rfl
end w258468.w496427.V
