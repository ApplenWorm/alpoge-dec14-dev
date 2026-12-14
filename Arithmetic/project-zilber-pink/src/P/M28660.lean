import P.M74626
import P.M61630
import P.M94096
import P.M91952

set_option autoImplicit false
noncomputable section
namespace w581521.w167885.w070497
open IsLocalRing TensorProduct w581521.v974137.T NumberField Function

theorem inj (R : Type) {D E : Type} [CommRing R] [CommRing D] [IsDomain D] [CommRing E] [Algebra R D] (al : ∀ d : D, IsAlgebraic R d)
    (f : D →+* E) (h : ∀ r, f (algebraMap R D r) = 0 → r = 0) : Injective f :=
  (injective_iff_map_eq_zero f).2 fun d u => by_contra fun n => by
    obtain ⟨r, w575353, c, e⟩ := (al d).exists_nonzero_dvd (mem_nonZeroDivisors_of_ne_zero n)
    exact w575353 (h r (by rw [e, map_mul, u, zero_mul]))

variable (V : ValuationSubring ℂ)
theorem v202846 {D : Type} [CommRing D] [IsDomain D] [Algebra V D] [FaithfulSMul V D] [a : Algebra.IsAlgebraic V D]
    (χ : D →+* ResidueField V) (c : ∀ v, χ (algebraMap V _ v) = residue V v) : Surjective (algebraMap V D) := fun d => by
  let ι : D →ₐ[V] ℂ := IsAlgClosed.lift
  have i : Injective ι := inj V a.1 ι.toRingHom fun v u => Subtype.ext ((ι.commutes v).symm.trans u)
  by_cases m : ι d ∈ V
  · exact ⟨⟨_, m⟩, i (ι.commutes _)⟩
  let u : V := ⟨_, (V.mem_or_inv_mem _).resolve_left m⟩
  have e : algebraMap V _ u * d = 1 := i (by
    rw [map_mul, ι.commutes, map_one]; exact inv_mul_cancel₀ fun z => m (z ▸ zero_mem V))
  obtain ⟨v, w⟩ := ((residue_ne_zero_iff_isUnit u).1 (left_ne_zero_of_mul_eq_one (b := χ d) (by
    rw [← c, ← map_mul, e, map_one]))).exists_left_inv
  exact ⟨v, by rw [← one_mul d, ← map_one (algebraMap V _), ← w, map_mul, mul_assoc, e, mul_one]⟩
theorem w113447 {A S : Type} [CommRing A] [CommRing S] [Algebra A S] [Module.Flat A S] (al : ∀ s : S, IsAlgebraic ℤ s) (ε : A →+* V)
    (x : S →+* ResidueField V) (h : x.comp (algebraMap A S) = (residue V).comp ε) :
    ∃ y : S →+* V, y.comp (algebraMap A S) = ε ∧ (residue V).comp y = x := by
  let := ε.toAlgebra
  let χ : V ⊗[A] S →ₐ[V] ResidueField V :=
    Algebra.TensorProduct.lift (Algebra.ofId _ _) ⟨x, fun a => RingHom.congr_fun h a⟩ fun _ _ => .all _ _
  have := RingHom.ker_isPrime χ
  obtain ⟨P, l, _, o⟩ := Ideal.exists_ideal_le_liesOver_of_le (p := ⊥) (q := (RingHom.ker χ).under V) (RingHom.ker χ) bot_le
  have j : Injective (algebraMap V ((V ⊗[A] S) ⧸ P)) := (injective_iff_map_eq_zero _).2 fun a u => by
    have : a ∈ P.under V := (Ideal.Quotient.eq_zero_iff_mem (I := P)).1 u
    rwa [← o.over] at this
  have := (faithfulSMul_iff_algebraMap_injective _ _).2 j
  let r : S →+* (V ⊗[A] S) ⧸ P := (Ideal.Quotient.mk P).comp (Algebra.TensorProduct.includeRight (R := A)).toRingHom
  have a : Algebra.IsAlgebraic V ((V ⊗[A] S) ⧸ P) := ⟨fun d => by
    obtain ⟨t, rfl⟩ := Ideal.Quotient.mk_surjective d
    induction t with
    | add a b u v => rw [map_add]; exact u.add v
    | tmul v s =>
      rw [show v ⊗ₜ[A] s = algebraMap V _ v * (1 ⊗ₜ s) by simp, map_mul]
      exact (isAlgebraic_algebraMap v).mul (((al s).algHom r.toIntAlgHom).extendScalars Int.cast_injective)⟩
  let χ' := Ideal.Quotient.lift P χ.toRingHom l
  have c : ∀ v, χ' (algebraMap V _ v) = residue V v := χ.commutes
  have s := v202846 V χ' c
  let e := RingEquiv.ofBijective _ ⟨j, s⟩
  refine ⟨e.symm.toRingHom.comp r, RingHom.ext fun b => e.symm_apply_eq.2 ?_, RingHom.ext fun b => ?_⟩
  · exact congrArg (Ideal.Quotient.mk P) ((Algebra.TensorProduct.includeRight (R := A) (A := V) (B := S)).commutes b)
  · refine (c _).symm.trans ((congrArg χ' (e.apply_symm_apply _)).trans ?_)
    show χ (1 ⊗ₜ b) = _
    simp [χ]; rfl

theorem w277309 {x : ℂ} : IsAlgebraic ℤ x ↔ IsAlgebraic ℚ x := IsFractionRing.isAlgebraic_iff ℤ ℚ ℂ
theorem ex {A : Type} [CommRing A] [IsDedekindDomain A] (i : A →+* V) (j : Injective i) (al : ∀ a, IsAlgebraic ℚ (i a : ℂ))
    (ε : A →+* V) (F : ResidueField V →+* ResidueField V) (h : ∀ a, F (residue V (i a)) = residue V (ε a)) :
    ∃ σ : ℂ ≃+* ℂ, (∀ a, σ (i a) = ε a) ∧
      ∀ x : V, IsAlgebraic ℚ (x : ℂ) → ∃ y : V, (y : ℂ) = σ x ∧ residue V y = F (residue V x) := by
  let U := V.comap (algebraMap w340002 ℂ)
  let u : U →+* ℂ := (algebraMap w340002 ℂ).comp U.subtype
  let i' : A →+* U := ((V.subtype.comp i).codRestrict w340002 fun a => mem_algebraicClosure_iff.2 (al a)).codRestrict U fun a => (i a).2
  let := i'.toAlgebra
  have : FaithfulSMul A U := (faithfulSMul_iff_algebraMap_injective _ _).2 fun a b e => j (Subtype.ext (congrArg u e))
  have a : ∀ s : U, IsAlgebraic ℤ s := fun s => (isAlgebraic_algHom_iff u.toIntAlgHom
    (Subtype.val_injective.comp Subtype.val_injective)).1 (w277309.2 (mem_algebraicClosure_iff.1 s.1.2))
  obtain ⟨y, w223984, y2⟩ := w113447 V a ε (F.comp ((residue V).comp (u.codRestrict V fun a => a.2))) (RingHom.ext h)
  have k : Injective (V.subtype.comp y) := inj ℤ a _ fun r e => by simpa using e
  obtain ⟨σ, s⟩ := (w810138.F.w094303 w340002.toSubfield ((Algebraic.countable ℚ ℂ).mono
    fun x e => mem_algebraicClosure_iff.1 e)).1 (IsFractionRing.lift (K := w340002) k)
  have t : ∀ b : U, σ (u b) = y b := fun b => (s b.1).trans (IsFractionRing.lift_algebraMap (K := w340002) k b)
  exact ⟨σ, fun b => (t (i' b)).trans (congrArg _ (RingHom.congr_fun w223984 b)), fun x e =>
    ⟨y ⟨⟨x, mem_algebraicClosure_iff.2 e⟩, x.2⟩, (t _).symm, RingHom.congr_fun y2 _⟩⟩

theorem v163401 {a b : V} : residue V a = residue V b ↔ V.valuation ((a : ℂ) - b) < 1 := by
  rw [← sub_eq_zero, ← map_sub, residue_eq_zero_iff, V.valuation_lt_one_iff]; rfl
theorem w685942 {σ : ℂ ≃+* ℂ} (h : ∀ x ∈ V, IsAlgebraic ℚ x → σ x ∈ V ∧ (V.valuation x < 1 → V.valuation (σ x) < 1)) : v821721 V σ :=
  fun x a => ⟨fun u => by_contra fun n => by
    rcases (v599491 V).1 ((h _ ((V.mem_or_inv_mem x).resolve_left n) a.inv).2 ((v599491 V).2 (.inr (by rwa [inv_inv])))) with e | e
    · exact n (by rw [show x = 0 by simpa using e]; exact zero_mem V)
    · exact e (by simpa using u), fun u => (h x u a).1⟩
theorem w062473 {σ : ℂ ≃+* ℂ} (h : w231743 V σ) : v821721 V σ := w685942 V fun x u a => by
  rw [← sub_add_cancel (σ x) x]
  exact ⟨add_mem ((V.valuation_le_one_iff _).1 (h x u a).le) u, fun e => V.valuation.map_add_lt (h x u a) e⟩
theorem w213098 {σ : ℂ ≃+* ℂ} (h : w231743 V σ) : w231743 V σ.symm := fun x u a => by
  have b : IsAlgebraic ℚ (σ.symm x) := a.algHom σ.symm.toRingHom.toRatAlgHom
  have := h _ ((w062473 V h _ b).1 (by simpa using u)) b
  rwa [σ.apply_symm_apply, V.valuation.map_sub_swap] at this

theorem den {a : ℂ} (u : a ∈ V) (h : IsAlgebraic ℚ a) :
    ∃ s, (∀ K : Subfield ℂ, a ∈ K → s ∈ K) ∧ ¬ V.valuation s < 1 ∧ IsIntegral ℤ s ∧ IsIntegral ℤ (s * a) := by
  obtain ⟨f, w085608, e⟩ := w277309.2 h
  have e' := Polynomial.aeval_primPart_eq_zero w085608 e
  rw [Polynomial.aeval_eq_sum_range] at e'
  have b : ∀ (O : ValuationSubring ℂ), ∀ a ∈ (⊥ : Subring ℂ), a ∈ O := fun O => bot_le (a := O.toSubring)
  obtain ⟨s, s1, s2, w624511, w886459⟩ := v807956 V ⊥ (b V) u _ (fun i => (f.primPart.coeff i : ℂ)) (fun i => intCast_mem _ _)
    (by simpa only [zsmul_eq_mul] using e') (by_contra fun n => by
      obtain ⟨P, i, k⟩ := v903378 (Int.castRingHom ℂ) V fun a => intCast_mem V a
      obtain ⟨r, rfl⟩ := (IsPrincipalIdealRing.principal P).principal
      refine i.ne_top (Ideal.span_singleton_eq_top.2 (f.isPrimitive_primPart r ((Polynomial.C_dvd_iff_dvd_coeff _ _).2 fun m => ?_)))
      by_cases c : m < f.primPart.natDegree + 1
      · exact Ideal.mem_span_singleton.1 ((k _).2 (by_contra fun z => n ⟨m, c, (w626910 V (intCast_mem V _)).2 z⟩))
      · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]; exact dvd_zero r)
  exact ⟨s, fun K k => Subring.closure_le (t := K.toSubring).2 (Set.insert_subset k (bot_le (a := K.toSubring))) s1, s2.not_lt,
    w566315 fun O _ => w090660 w624511 O fun a => b O _ a.2, w566315 fun O _ => w090660 w886459 O fun a => b O _ a.2⟩

def v817048 : Subfield ℂ := ⨅ σ : {σ // w231743 V σ}, RingHom.eqLocusField σ.1.toRingHom (RingHom.id ℂ)
theorem w282474 {a : ℂ} : a ∈ v817048 V ↔ ∀ σ, w231743 V σ → σ a = a := Subfield.mem_iInf.trans Subtype.forall
def w138154 (K : IntermediateField ℚ ℂ) : 𝓞 K →+* ℂ := (algebraMap K ℂ).comp (algebraMap (𝓞 K) K)
theorem w999862 (K : IntermediateField ℚ ℂ) (a : 𝓞 K) : IsIntegral ℤ (w138154 K a) := map_isIntegral_int (algebraMap K ℂ) a.2
theorem w374318 (K : IntermediateField ℚ ℂ) : Injective (w138154 K) := Subtype.val_injective.comp Subtype.val_injective
theorem w824238 (K : IntermediateField ℚ ℂ) {a : ℂ} (u : a ∈ K) (h : IsIntegral ℤ a) : ∃ b, w138154 K b = a :=
  ⟨⟨⟨a, u⟩, (isIntegral_algHom_iff (algebraMap K ℂ).toIntAlgHom Subtype.val_injective).1 h⟩, rfl⟩
def w628036 (K : IntermediateField ℚ ℂ) : 𝓞 K →+* V := (w138154 K).codRestrict V fun a => w090660 (w999862 K a) V fun a => intCast_mem V a
theorem w553694 (K : IntermediateField ℚ ℂ) {a : 𝓞 K} : a ∈ (maximalIdeal V).comap (w628036 V K) ↔ V.valuation (w138154 K a) < 1 :=
  V.valuation_lt_one_iff _

variable {p : ℕ} (hp : p.Prime) (w573381 : V.valuation p < 1)
include hp w573381
theorem w117176 (K : IntermediateField ℚ ℂ) : Ideal.span {(p : ℤ)} = ((maximalIdeal V).comap (w628036 V K)).under ℤ :=
  (PrincipalIdealRing.isMaximal_of_irreducible (Nat.prime_iff_prime_int.1 hp).irreducible).eq_of_le
    (Ideal.IsPrime.ne_top inferInstance) ((Ideal.span_singleton_le_iff_mem _).2 ((w553694 V K).2 (by simpa using w573381)))
theorem w420516 {a : ℂ} (h : IsAlgebraic ℚ a) (u : V.valuation a < 1) (f : a ∈ v817048 V) : a / p ∈ V := by
  obtain ⟨s, s1, s2, w624511, w886459⟩ := den V ((V.valuation_le_one_iff _).1 u.le) h
  let K := IntermediateField.adjoin ℚ ((minpoly ℚ a).rootSet ℂ)
  have := IntermediateField.adjoin_rootSet_isSplittingField (IsAlgClosed.splits ((minpoly ℚ a).map (algebraMap ℚ ℂ)))
  have : FiniteDimensional ℚ K := Polynomial.IsSplittingField.finiteDimensional K (minpoly ℚ a)
  have : Normal ℚ K := .of_isSplittingField (minpoly ℚ a)
  have : IsGalois ℚ K := ⟨⟩
  have : NumberField K := ⟨⟩
  have k : a ∈ K := IntermediateField.subset_adjoin _ _
    (Polynomial.mem_rootSet.2 ⟨minpoly.ne_zero h.isIntegral, minpoly.aeval _ _⟩)
  obtain ⟨z, e⟩ := w824238 K (mul_mem (s1 K.toSubfield k) k) w886459
  obtain ⟨t, t1, t2⟩ := w739387 (G := K ≃ₐ[ℚ] K) (A := ℤ) ((maximalIdeal V).comap (w628036 V K)) (z := z) ((w553694 V K).2 (by
      rw [e, map_mul]
      exact (mul_le_of_le_one_left' ((V.valuation_le_one_iff _).2 (w090660 w624511 V fun a => intCast_mem V a))).trans_lt u))
    fun g c => by
      obtain ⟨σ, σ1, σ2⟩ := ex V (w628036 V K) (fun a b e => w374318 K (congrArg V.subtype e)) (fun a => w277309.1 (w999862 K a).isAlgebraic)
        ((w628036 V K).comp (MulSemiringAction.toRingHom _ _ g)) (RingHom.id _) fun b => ((v163401 V).2 (by
          have := (w553694 V K).1 (c b); rwa [map_sub] at this)).symm
      refine w374318 K ((σ1 z).symm.trans ((w282474 V).1 (show w138154 K z ∈ _ from e ▸ mul_mem (s1 _ f) f) σ fun x m n => ?_))
      obtain ⟨y, w223984, y2⟩ := σ2 ⟨x, m⟩ n
      exact w223984 ▸ (v163401 V).1 y2
  rw [← w117176 V hp w573381 K, Ideal.map_span, Set.image_singleton, Ideal.mem_span_singleton] at t2
  obtain ⟨b, q⟩ := t2
  have q' := congrArg (w138154 K) q
  simp only [map_mul, map_natCast, e] at q'
  rw [w553694] at t1
  have n : ∀ c : ℂ, ¬ V.valuation c < 1 → c ≠ 0 := fun c m z => m (by simp [z])
  have p0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hp.ne_zero
  convert mul_mem (mul_mem (inv_mem' V t1) (inv_mem' V s2)) (w628036 V K b).2 using 1
  show _ = _ * w138154 K b
  have := n _ t1
  have := n _ s2
  field_simp
  linear_combination q'

theorem v122109 {a : ℂ} (u : a ∈ V) (h : IsAlgebraic ℚ a) (f : ∀ σ, v821721 V σ → σ a = a) : ∃ z : ℤ, (a - z) / p ∈ V := by
  have := Fact.mk hp
  have : CharP (ResidueField V) p := (CharP.charP_iff_prime_eq_zero hp).2 (by
    rw [← map_natCast (residue V), residue_eq_zero_iff, V.valuation_lt_one_iff]; exact w573381)
  obtain ⟨σ, -, s⟩ := ex V (Int.castRingHom V) Int.cast_injective (fun a => isAlgebraic_intCast a) (Int.castRingHom V)
    (frobenius _ p) fun a => by simp
  obtain ⟨y, w223984, y2⟩ := s ⟨a, u⟩ h
  obtain rfl : y = ⟨a, u⟩ := Subtype.ext (w223984.trans (f σ (w685942 V fun x m n => by
    obtain ⟨y, w223984, y2⟩ := s ⟨x, m⟩ n
    refine w223984 ▸ ⟨y.2, fun e => ?_⟩
    rw [← V.valuation_lt_one_iff, ← residue_eq_zero_iff, y2,
      (residue_eq_zero_iff _).2 ((V.valuation_lt_one_iff ⟨x, m⟩).2 e), map_zero])))
  obtain ⟨z, e⟩ := (mem_bot_iff_intCast p _).1 ((Subfield.mem_bot_iff_pow_eq_self _ p).2 y2.symm)
  exact ⟨z, w420516 V hp w573381 (h.sub (isAlgebraic_intCast z)) ((v163401 V (a := ⟨a, u⟩) (b := z)).1 (by rw [← e, map_intCast]))
    (sub_mem ((w282474 V).2 fun τ t => f τ (w062473 V t)) (intCast_mem _ z))⟩

theorem v715385 (E : Finset ℂ) (h : ∀ a ∈ E, IsAlgebraic ℚ a) : ∃ q : ℕ, q.Coprime p ∧ ∀ σ, v821721 V σ →
    (∀ ω, ω ^ q = 1 → σ ω = ω) → ∃ τ, w231743 V τ ∧ ∀ a ∈ E, τ a = σ a := by
  let K := IntermediateField.adjoin ℚ (E : Set ℂ)
  have : FiniteDimensional ℚ K := IntermediateField.finiteDimensional_adjoin fun a u => (h a u).isIntegral
  have : NumberField K := ⟨⟩
  have w246276 := @w553694 V K
  have : ((maximalIdeal V).comap (w628036 V K)).IsPrime := inferInstance
  generalize (maximalIdeal V).comap (w628036 V K) = q at *
  have w837989 : (p : 𝓞 K) ∈ q := w246276.2 (by simpa using w573381)
  have := Ideal.finiteQuotientOfFreeOfNeBot q fun z => hp.ne_zero (by simpa [z] using w837989)
  have := Fintype.ofFinite (𝓞 K ⧸ q)
  let := (Finite.isField_of_domain (𝓞 K ⧸ q)).toField
  have c : 0 < Fintype.card (𝓞 K ⧸ q) - 1 := Nat.sub_pos_of_lt Fintype.one_lt_card
  have al := fun a => w277309.1 (w999862 K a).isAlgebraic
  refine ⟨Fintype.card (𝓞 K ⧸ q) - 1, (hp.coprime_iff_not_dvd.2 fun e => ?_).symm, fun σ d f => ?_⟩
  · obtain ⟨r, e⟩ := e
    have := congrArg (Nat.cast : ℕ → 𝓞 K ⧸ q) e
    rw [Nat.cast_pred Fintype.card_pos, Nat.cast_card_eq_zero, Nat.cast_mul, ← map_natCast (Ideal.Quotient.mk q) p,
      Ideal.Quotient.eq_zero_iff_mem.2 w837989] at this
    simp at this
  obtain ⟨τ, t1, t2⟩ := ex V (w628036 V K) (fun a b e => w374318 K (congrArg V.subtype e)) al
    ((σ.toRingHom.comp (w138154 K)).codRestrict V fun a => (d _ (al a)).2 (w628036 V K a).2) (RingHom.id _) fun b => by
      obtain ⟨ω, a, w, l⟩ : ∃ ω, IsAlgebraic ℚ ω ∧ σ ω = ω ∧ V.valuation (w138154 K b - ω) < 1 := by
        by_cases u : b ∈ q
        · exact ⟨0, isAlgebraic_zero, map_zero σ, by simpa using w246276.1 u⟩
        have := w246276.1 (Ideal.Quotient.eq.1 (((map_pow _ _ _).trans (FiniteField.pow_card_sub_one_eq_one _
          (mt Ideal.Quotient.eq_zero_iff_mem.1 u))).trans (map_one (Ideal.Quotient.mk q)).symm))
        rw [map_sub, map_pow, map_one, ← one_pow (M := ℂ) (Fintype.card (𝓞 K ⧸ q) - 1),
          (Complex.isPrimitiveRoot_exp _ c.ne').pow_sub_pow_eq_prod_sub_mul _ _ c, map_prod] at this
        by_contra n
        refine this.not_ge (Finset.one_le_prod' fun ω o => not_lt.1 fun l => ?_)
        have o' := (Polynomial.mem_nthRootsFinset c 1).1 o
        exact n ⟨ω, .of_pow c (o' ▸ isAlgebraic_one), f ω o', by simpa using l⟩
      have l' : V.valuation (σ (w138154 K b - ω)) < 1 := (v599491 V).2 (((v599491 V).1 l).imp (fun z => by rw [z, map_zero])
        fun z y => z ((d _ ((al b).sub a).inv).1 (by rwa [map_inv₀])))
      rw [map_sub, w] at l'
      have := V.valuation.map_sub_lt l l'
      rw [sub_sub_sub_cancel_right] at this
      exact (v163401 V).2 this
  refine ⟨τ, fun x m n => ?_, fun a u => RingHom.congr_fun (IsFractionRing.ringHom_ext (A := 𝓞 K)
    (f1 := τ.toRingHom.comp (algebraMap K ℂ)) (f2 := σ.toRingHom.comp (algebraMap K ℂ)) t1) ⟨a, IntermediateField.subset_adjoin _ _ u⟩⟩
  obtain ⟨y, w223984, y2⟩ := t2 ⟨x, m⟩ n
  exact w223984 ▸ (v163401 V).1 y2

theorem v395425 (E : Finset ℂ) (h' : ∀ a ∈ E, IsAlgebraic ℚ a) (h : ∀ a ∈ E, a ∈ V ∧ ∀ σ, w231743 V σ → σ a = a) : ∃ W : Subring ℂ,
    (Int.castRingHom W).Etale ∧ W ≤ V.toSubring ⊓ (Subfield.closure E).toSubring ∧ ∀ a ∈ E, a ∈ W := by
  let K := IntermediateField.adjoin ℚ (E : Set ℂ)
  have : FiniteDimensional ℚ K := IntermediateField.finiteDimensional_adjoin fun a u => (h' a u).isIntegral
  have : NumberField K := ⟨⟩
  have l' : ∀ a ∈ K, a ∈ Subfield.closure (E : Set ℂ) := fun a u => IntermediateField.adjoin_le_subfield ℚ _
    (Set.range_subset_iff.2 fun r => SubfieldClass.ratCast_mem _ r) Subfield.subset_closure u
  have l : ∀ a ∈ K, a ∈ v817048 V := fun a u => Subfield.closure_le.2 (fun b v => (w282474 V).2 (h b v).2) (l' a u)
  have d : ∀ a ∈ K, a ∈ V → ∃ s ∉ (maximalIdeal V).comap (w628036 V K), ∃ b, w138154 K b = w138154 K s * a := fun a u v => by
    obtain ⟨s, s1, s2, w624511, w886459⟩ := den V v ((IsAlgebraic.of_finite ℚ (⟨a, u⟩ : K)).algHom K.val)
    obtain ⟨s, rfl⟩ := w824238 K (s1 K.toSubfield u) w624511
    exact ⟨s, mt (w553694 V K).1 s2, w824238 K (mul_mem s.1.2 u) w886459⟩
  have w246276 := @w553694 V K
  have o := w117176 V hp w573381 K
  have : ((maximalIdeal V).comap (w628036 V K)).IsPrime := inferInstance
  generalize (maximalIdeal V).comap (w628036 V K) = q at *
  have p0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hp.ne_zero
  have : Algebra.IsUnramifiedAt ℤ q := by
    let := Localization.AtPrime.algebraOfLiesOver (q.under ℤ) q
    have : Finite (ℤ ⧸ q.under ℤ) := Ideal.finiteQuotientOfFreeOfNeBot _ (by rw [← o]; simpa using hp.ne_zero)
    refine (Algebra.isUnramifiedAt_iff_map_eq ℤ (q.under ℤ) q).2 ⟨inferInstance, ?_⟩
    rw [← Localization.AtPrime.map_eq_maximalIdeal, IsScalarTower.algebraMap_eq ℤ (𝓞 K), ← Ideal.map_map]
    refine le_antisymm (Ideal.map_mono Ideal.map_comap_le) (Ideal.map_le_iff_le_comap.2 fun a u => ?_)
    obtain ⟨s, s1, b, e⟩ := d _ (div_mem a.1.2 (natCast_mem K p))
      (w420516 V hp w573381 (w277309.1 (w999862 K a).isAlgebraic) (w246276.1 u) (l _ a.1.2))
    have : s * a = b * algebraMap ℤ _ p := w374318 K (by
      simp only [map_mul, map_natCast, e]; rw [mul_assoc]; exact (congrArg _ (div_mul_cancel₀ _ p0)).symm)
    rw [Ideal.mem_comap, ← Ideal.unit_mul_mem_iff_mem _ (IsLocalization.map_units _ (⟨s, s1⟩ : q.primeCompl)), ← map_mul, this]
    exact Ideal.mem_map_of_mem _ (Ideal.mul_mem_left _ _ (Ideal.mem_map_of_mem _ (o ▸ Ideal.mem_span_singleton_self _)))
  obtain ⟨f, w085608, un⟩ := Algebra.exists_unramified_of_isUnramifiedAt (R := ℤ) q
  choose s s1 b e using fun a : E => d a (IntermediateField.subset_adjoin _ _ a.2) (h a a.2).1
  have c1 : f * ∏ a, s a ∈ q.primeCompl := mul_mem w085608 (prod_mem fun a _ => s1 a)
  have := Algebra.basicOpen_subset_unramifiedLocus_iff.1 (subset_trans (PrimeSpectrum.basicOpen_mul_le_left f (∏ a, s a))
    (Algebra.basicOpen_subset_unramifiedLocus_iff.2 un.1))
  have c2 : ∀ a, s a ∣ f * ∏ a, s a := fun a => (Finset.dvd_prod_of_mem _ (Finset.mem_univ a)).mul_left f
  generalize f * ∏ a, s a = c at *
  have w915672 : w138154 K c ≠ 0 := fun z => c1 (w246276.2 (by simp [z]))
  let y : Localization.Away c →+* ℂ := IsLocalization.Away.lift c w915672.isUnit
  have w223984 : ∀ a, y (algebraMap _ _ a) = w138154 K a := IsLocalization.Away.lift_eq c w915672.isUnit
  have y2 : ∀ a, ∃ n b, y a = w138154 K b * (w138154 K c)⁻¹ ^ n := fun a => by
    obtain ⟨n, b, e⟩ := IsLocalization.Away.surj c a
    exact ⟨n, b, by rw [← w223984 b, ← e, map_mul, map_pow, w223984, mul_assoc, ← mul_pow, mul_inv_cancel₀ w915672, one_pow, mul_one]⟩
  have i : Injective y := (IsLocalization.lift_injective_iff _).2 fun a b =>
    ⟨fun e => by rw [← w223984, e, w223984], fun e => by rw [w374318 K e]⟩
  have : Algebra.FinitePresentation ℤ (Localization.Away c) := Algebra.FinitePresentation.of_finiteType.1 inferInstance
  have w368920 : Algebra.Etale ℤ (Localization.Away c) := .of_formallyUnramified_of_flat
  refine ⟨y.range, ?_, ?_, fun a u => ?_⟩
  · exact RingHom.ext_int _ (Int.castRingHom y.range) ▸ RingHom.Etale.stableUnderComposition _ _ (RingHom.etale_algebraMap.2 w368920)
      (.of_bijective (f := y.rangeRestrict) ⟨fun a b e => i (congrArg Subtype.val e), y.rangeRestrict_surjective⟩)
  · rintro _ ⟨a, rfl⟩
    obtain ⟨n, b, e⟩ := y2 a
    exact e ▸ ⟨mul_mem (w628036 V K b).2 (pow_mem (inv_mem' V (mt w246276.2 c1)) n), mul_mem (l' _ b.1.2) (pow_mem (inv_mem (l' _ c.1.2)) n)⟩
  · obtain ⟨r, v⟩ := c2 ⟨a, u⟩
    refine ⟨algebraMap _ _ (b ⟨a, u⟩ * r) * IsLocalization.Away.invSelf c, mul_left_cancel₀ w915672 ?_⟩
    rw [← w223984 c, ← map_mul, mul_left_comm, IsLocalization.Away.mul_invSelf, mul_one, w223984, w223984, v, map_mul, map_mul, e]; ring

omit hp w573381
theorem v989340 : w024916 := fun _ V hp w573381 =>
  ⟨fun _ u h f => v122109 V hp w573381 u h f, fun _ h => ⟨w062473 V h, w213098 V h⟩, fun E h => ⟨v395425 V hp w573381 E h, v715385 V hp w573381 E h⟩⟩

end w581521.w167885.w070497
