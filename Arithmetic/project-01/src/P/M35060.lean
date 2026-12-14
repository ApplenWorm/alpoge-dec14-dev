import P.M13254
import P.M43109
import P.M39456
set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option pp.maxSteps 18

namespace w901613.w885523
open MvPolynomial hiding funext
open IntermediateField Matrix w955610
noncomputable section

section
variable {A S ι : Type} [CommRing A] [CommRing S]
theorem w615984 {P : MvPolynomial ι A} {m : ℕ} (h : P.IsHomogeneous m) (ρ : A →+* S) (c : S) (y : ι → S) :
    eval₂ ρ (fun i => c * y i) P = c ^ m * eval₂ ρ y P := by
  rw [eval₂_eq, eval₂_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun α hα => ?_
  have : ∑ i ∈ α.support, α i = m := (by_contra fun w => mem_support_iff.1 hα (h.coeff_eq_zero w) : α.degree = m)
  simp only [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, this, mul_left_comm]
theorem w905297 (g : MvPolynomial ι A →+* S) (P : MvPolynomial ι A) : g P = eval₂ (g.comp C) (fun i => g (X i)) P :=
  RingHom.congr_fun (ringHom_ext (f := g) (g := eval₂Hom (g.comp C) fun i => g (X i)) (by simp) (by simp)) P
def w070671 (F : ι → MvPolynomial ι A) : Prop :=
  ∀ (κ : Type) [Field κ] (ρ : A →+* κ) (y : ι → κ), (fun i => eval₂ ρ y (F i)) = 0 → y = 0
def v858917 (F : ι → MvPolynomial ι A) (n : ℕ) (i : ι) : MvPolynomial ι A := (bind₁ F ^ n) (X i)
theorem w442114 (F : ι → MvPolynomial ι A) (ρ : A →+* S) (P : MvPolynomial ι A) (n : ℕ) : ∀ y : ι → S,
    eval₂ ρ y ((bind₁ F ^ n) P) = eval₂ ρ ((fun y i => eval₂ ρ y (F i))^[n] y) P := by
  induction n with
  | zero => exact fun _ => rfl
  | succ n ih => exact fun y => by rw [pow_succ', AlgHom.mul_apply]; exact (eval₂Hom_bind₁ ρ y F _).trans (ih _)
theorem w958683 (F : ι → MvPolynomial ι A) (ρ : A →+* S) (n : ℕ) (y : ι → S) (i : ι) :
    eval₂ ρ y (v858917 F n i) = (fun y i => eval₂ ρ y (F i))^[n] y i := (w442114 F ρ _ n y).trans (eval₂_X _ _ _)
theorem w330569 {F : ι → MvPolynomial ι A} {d : ℕ} (h : ∀ i, (F i).IsHomogeneous d) (n : ℕ) (i : ι) :
    (v858917 F n i).IsHomogeneous (d ^ n) := by
  induction n with
  | zero => exact isHomogeneous_X A i
  | succ n ih => rw [v858917, pow_succ', pow_succ']; exact ih.aeval F h
theorem w070671.v858917 {F : ι → MvPolynomial ι A} (h : w070671 F) (n : ℕ) : w070671 (v858917 F n) := fun κ _ ρ y e => by
  rw [funext (w958683 F ρ n y)] at e
  induction n with
  | zero => exact e
  | succ n ih => exact ih (h κ ρ _ ((Function.iterate_succ_apply' _ n y).symm.trans e))
theorem w978553 [Fintype ι] {F : ι → MvPolynomial ι A} {M : ℕ} {q : ι → ι → MvPolynomial ι A}
    (h : ∀ s, ∑ i, q s i * F i = X s ^ M) : w070671 F := fun κ _ ρ y e => funext fun s => by
  have := congrArg (eval₂Hom ρ y) (h s)
  simp only [map_sum, map_mul, map_pow, coe_eval₂Hom, eval₂_X, show ∀ i, eval₂ ρ y (F i) = 0 from congrFun e, mul_zero,
    Finset.sum_const_zero] at this
  exact eq_zero_of_pow_eq_zero this.symm
theorem w566315 {Ω : Type} [Field Ω] (f : A →+* Ω) (x : Ω) (h : ∀ O : ValuationSubring Ω, (∀ a, f a ∈ O) → x ∈ O) :
    f.IsIntegralElem x := by
  have hx : x ∈ (integralClosure (Subring.closure (f.range : Set Ω)) Ω).toSubring := by
    rw [← iInf_valuationSubring_superset]
    exact Subring.mem_iInf.2 fun V => h V.1 fun a => V.2 ⟨a, rfl⟩
  rw [Subring.closure_eq] at hx
  obtain ⟨p, hp, e⟩ := hx
  obtain ⟨q, rfl, -, hq⟩ := Polynomial.lifts_and_natDegree_eq_and_monic
    (Polynomial.mem_lifts_of_surjective f.rangeRestrict_surjective p) hp
  exact ⟨q, hq, (Polynomial.eval₂_map f.rangeRestrict (algebraMap f.range Ω) x).symm.trans e⟩
theorem w113447 [IsDomain S] [IsIntegrallyClosed A] (ψ : A →+* S) (h : ψ.IsIntegral ∧ Function.Injective ψ) (Q : Ideal S)
    [Q.IsPrime] (p : Ideal A) [p.IsPrime] (le : p ≤ Q.comap ψ) : ∃ P ≤ Q, P.IsPrime ∧ p = P.comap ψ := by
  letI := ψ.toAlgebra
  haveI := (faithfulSMul_iff_algebraMap_injective A S).2 h.2
  haveI : Algebra.IsIntegral A S := ⟨h.1⟩
  obtain ⟨P, h1, h2, h3⟩ := Ideal.exists_ideal_le_liesOver_of_le (p := p) (q := Q.under A) Q le
  exact ⟨P, h1, h2, h3.over⟩
theorem v749107 {K : Type} [Field K] [IsAlgClosed K] [IsDomain S] [Nontrivial A] (θ : A →+* S) (h : θ.IsIntegral)
    (h1 : Function.Injective θ) (ζ : A →+* K) (h2 : Function.Injective ζ) :
    ∃ g : S →+* K, g.comp θ = ζ ∧ RingHom.ker g = ⊥ := by
  letI := θ.toAlgebra
  haveI : Algebra.IsIntegral A S := ⟨h⟩
  obtain ⟨g, hg⟩ := w955610.w593071.w053683 (A := S) ζ (((RingHom.injective_iff_ker_eq_bot θ).1 h1).trans_le bot_le)
  exact ⟨g, hg, Ideal.eq_bot_of_comap_eq_bot (R := A) ((RingHom.comap_ker g _).trans
    (by rw [hg]; exact (RingHom.injective_iff_ker_eq_bot ζ).1 h2))⟩
theorem w884758 {L M : Type} [Field L] [Field M] [IsAlgClosed L] (f : L →+* M) {a : M} (h : f.IsIntegralElem a) : ∃ b, f b = a := by
  letI := f.toAlgebra
  exact minpoly.degree_eq_one_iff.1 (IsAlgClosed.degree_eq_one_of_irreducible L (minpoly.irreducible h))
variable [IsDomain A]
theorem v666667 (A ι : Type) [CommRing A] [IsDomain A] [IsIntegrallyClosed A] [Finite ι] :
    IsIntegrallyClosed (MvPolynomial ι A) := by
  induction ι using Finite.induction_empty_option with
  | of_equiv e ih => exact .of_equiv (renameEquiv A e).toRingEquiv
  | h_empty => exact .of_equiv (isEmptyRingEquiv A _).symm
  | h_option ih => exact .of_equiv (optionEquivLeft A _).symm.toRingEquiv
theorem fin [Fintype ι] {G H : ι → MvPolynomial ι A} {e e' : ℕ} (hG : ∀ i, (G i).IsHomogeneous e)
    (hH : ∀ i, (H i).IsHomogeneous e') (lt : e' < e) (nz : w070671 G) :
    (bind₁ (G - H)).toRingHom.IsIntegral ∧ Function.Injective (bind₁ (G - H)).toRingHom := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_lt lt
  let j := algebraMap (MvPolynomial ι A) (FractionRing (MvPolynomial ι A))
  have h1 : ∀ i, (bind₁ (G - H)).toRingHom.IsIntegralElem (X i) := fun i => by
    obtain ⟨p, hp, e⟩ := w566315 (j.comp (bind₁ (G - H)).toRingHom) (j (X i)) fun O hO => by
      obtain ⟨l, -, hl⟩ := Finset.univ.exists_max_image (fun l => O.valuation (j (X l))) ⟨i, Finset.mem_univ i⟩
      refine (O.valuation_le_one_iff _).1 ((hl i (Finset.mem_univ i)).trans (not_lt.1 fun c => ?_))
      have c0 := zero_lt_one.trans c
      have t1 : O.valuation (j (X l))⁻¹ < 1 := by rwa [map_inv₀, inv_lt_one₀ c0]
      let t : O := ⟨_, (O.valuation_le_one_iff _).1 t1.le⟩
      let y : ι → O := fun m => ⟨t * j (X m), (O.valuation_le_one_iff _).1 (by
        rw [map_mul, map_inv₀, inv_mul_le_one₀ c0]; exact hl m (Finset.mem_univ m))⟩
      let ρ : A →+* O := (j.comp C).codRestrict O fun a => by simpa using hO (C a)
      have ev : ∀ {P : MvPolynomial ι A} {m}, P.IsHomogeneous m → O.subtype (eval₂ ρ y P) = t ^ m * j P := fun h => by
        rw [eval₂_comp_left, w905297 j]
        exact w615984 h _ _ _
      have := congrFun (nz _ ((IsLocalRing.residue O).comp ρ) (IsLocalRing.residue O ∘ y) (funext fun m => by
        rw [← eval₂_comp_left, show eval₂ ρ y (G m) = t * (t ^ n * (t ^ e' * ⟨_, hO (X m)⟩ + eval₂ ρ y (H m))) from
          O.subtype_injective (by
            simp only [map_mul, map_add, map_pow, ev (hG m), ev (hH m)]
            simp
            ring), map_mul, (IsLocalRing.residue_eq_zero_iff t).2 ((O.valuation_lt_one_iff t).2 t1), zero_mul]
        rfl)) l
      rw [Function.comp_apply, show y l = 1 from Subtype.ext (inv_mul_cancel₀ ((map_ne_zero _).1 c0.ne')), map_one] at this
      exact one_ne_zero this
    exact ⟨p, hp, IsFractionRing.injective _ _ ((Polynomial.hom_eval₂ p _ j _).trans (e.trans (map_zero j).symm))⟩
  have h2 : (bind₁ (G - H)).toRingHom.IsIntegral := fun P => by
    induction P using MvPolynomial.induction_on with
    | C a => exact bind₁_C_right (G - H) a ▸ RingHom.isIntegralElem_map (bind₁ (G - H)).toRingHom
    | add P Q a b => exact a.add _ b
    | mul_X P i a => exact a.mul _ (h1 i)
  haveI : Algebra.IsAlgebraic (Algebra.adjoin A (Set.range (G - H))) (MvPolynomial ι A) := by
    rw [Algebra.adjoin_range_eq_range_aeval]
    refine ⟨fun P => IsIntegral.isAlgebraic ?_⟩
    obtain ⟨p, hp, e⟩ := h2 P
    exact ⟨p.map (bind₁ (G - H)).rangeRestrict.toRingHom, hp.map _, (Polynomial.eval₂_map _ _ _).trans e⟩
  exact ⟨h2, (Algebra.IsAlgebraic.isTranscendenceBasis_of_le_trdeg_of_finite A (G - H)
    (by rw [trdeg_of_isDomain, Cardinal.lift_id])).1⟩
end

theorem w338969 (A : Type) [CommRing A] [Nontrivial A] [Algebra.FiniteType ℤ A] :
    ∃ (κ : Type) (_ : Field κ) (_ : Finite κ), Nonempty (A →+* κ) := by
  haveI : IsJacobsonRing ℤ := isJacobsonRing_iff_prime_eq.2 fun P hP => by
    by_cases h : P = ⊥
    · subst h
      refine eq_bot_iff.2 fun x hx => ?_
      rcases Int.isUnit_iff.1 (Ideal.mem_jacobson_bot.1 hx x) with e | e
      · exact mul_self_eq_zero.1 (by linarith)
      · nlinarith [mul_self_nonneg x]
    · haveI := hP.isMaximal h
      exact Ideal.jacobson_eq_self_of_isMaximal
  obtain ⟨m, hm⟩ := Ideal.exists_maximal A
  letI := Ideal.Quotient.field m
  haveI : Module.Finite ℤ (A ⧸ m) := finite_of_finite_type_of_isJacobsonRing ℤ _
  obtain ⟨n, h1, h2⟩ : ∃ n : ℤ, algebraMap ℤ (A ⧸ m) n = 0 ∧ n ≠ 0 := by
    by_contra! h
    exact Int.not_isField (isField_of_isIntegral_of_isField ((injective_iff_map_eq_zero _).2 h) (Field.toIsField _))
  exact ⟨A ⧸ m, inferInstance, Module.finite_of_fg_torsion _ fun x => ⟨⟨n, mem_nonZeroDivisors_of_ne_zero h2⟩,
    (Algebra.smul_def n x).trans (by rw [h1, zero_mul])⟩, ⟨Ideal.Quotient.mk m⟩⟩
theorem w749299 {A w568087 κ ι : Type} [CommRing A] [Field w568087] [Finite w568087] [Field κ] [Algebra w568087 κ] [Algebra.IsAlgebraic w568087 κ]
    [Fintype ι] (F : ι → MvPolynomial ι A) (ρ : A →+* κ) (y : ι → κ) :
    ∃ a b, b < a ∧ (fun y i => eval₂ ρ y (F i))^[b] y = (fun y i => eval₂ ρ y (F i))^[a] y := by
  let z : ι ⊕ (Σ i, (F i).support) → κ := Sum.elim y fun p => ρ ((F p.1).coeff p.2)
  haveI : FiniteDimensional w568087 (adjoin w568087 (Set.range z)) := finiteDimensional_adjoin fun a _ => Algebra.IsIntegral.isIntegral a
  haveI : Finite (adjoin w568087 (Set.range z)) := Module.finite_of_finite w568087
  obtain ⟨b, a, h⟩ := (Set.Finite.pi' fun _ : ι => Set.toFinite (adjoin w568087 (Set.range z) : Set κ)).exists_lt_map_eq_of_forall_mem
    (f := fun n : ℕ => (fun y i => eval₂ ρ y (F i))^[n] y) fun n => by
      induction n with
      | zero => exact fun i => subset_adjoin _ _ ⟨.inl i, rfl⟩
      | succ n ih =>
        intro i
        rw [Function.iterate_succ_apply', eval₂_eq]
        exact sum_mem fun α hα => mul_mem (subset_adjoin _ _ ⟨.inr ⟨i, α, hα⟩, rfl⟩) (prod_mem fun l _ => pow_mem (ih l) _)
  exact ⟨a, b, h⟩

theorem w440104 : w277387 := fun k ι _ _ _ d F hF q hq => by
  classical
  obtain ⟨M, r, -, hr⟩ := E291425.v560693 F d hF.hom hF.w721993
  obtain ⟨α, hα⟩ := ne_zero_iff.1 hq
  let T : Option (Option ι × ι) → MvPolynomial ι k := fun o => o.elim (C (q.coeff α)⁻¹ * q) fun p => p.1.elim (F p.2) (r · p.2)
  let s : Finset k := Finset.univ.biUnion fun o => (T o).coeffs
  haveI : Algebra.FiniteType ℤ (Algebra.adjoin ℤ (s : Set k)) :=
    (Subalgebra.fg_iff_finiteType _).1 (Subalgebra.fg_adjoin_finset s)
  obtain ⟨κ, _, _, ⟨w545084⟩⟩ := w338969 (Algebra.adjoin ℤ (s : Set k))
  obtain ⟨O, hO, ξ, -, -⟩ := w593874 (Algebra.adjoin ℤ (s : Set k)).toSubring
    ((algebraMap κ (AlgebraicClosure κ)).comp w545084)
  choose T' hT using fun o => (mem_range_map_iff_coeffs_subset (f := O.subtype) (x := T o)).2 fun c hc =>
    ⟨⟨c, hO (Algebra.subset_adjoin (Finset.mem_biUnion.2 ⟨o, Finset.mem_univ _, hc⟩))⟩, rfl⟩
  have inj := MvPolynomial.map_injective (σ := ι) O.subtype O.subtype_injective
  obtain ⟨G, hG⟩ : ∃ G : ι → MvPolynomial ι O, G = fun i => T' (some (none, i)) := ⟨_, rfl⟩
  have w586492 : ∀ i, MvPolynomial.map O.subtype (G i) = F i := fun i => hG ▸ hT _
  have g1 : ∀ i, (G i).IsHomogeneous d := fun i => .of_map O.subtype_injective ((w586492 i).symm ▸ hF.hom i)
  have g2 : w070671 G := w978553 (q := fun a i => T' (some (some a, i))) fun a => inj (by
    simp only [map_sum, map_mul, map_pow, map_X, hT, w586492]; exact hr a)
  obtain ⟨y, hy⟩ : ∃ y, eval₂ ξ y (T' none) ≠ 0 := by
    by_contra! h
    have := congrArg (fun P => P.coeff α) (MvPolynomial.funext (q := 0) fun y => (eval_map ξ y (T' none)).trans (h y))
    have e : (T' none).coeff α = 1 := O.subtype_injective (((coeff_map _ _ _).symm.trans
      (congrArg (fun P => P.coeff α) (hT none))).trans ((coeff_C_mul _ _ _).trans (inv_mul_cancel₀ hα)))
    simp [coeff_map, e] at this
  obtain ⟨a, b, lt, e⟩ := w749299 (w568087 := κ) G ξ y
  have f1 := fin (w330569 g1 a) (w330569 g1 b) (Nat.pow_lt_pow_right hF.two lt) (g2.v858917 a)
  haveI := v666667 O ι
  haveI := RingHom.ker_isPrime (eval₂Hom ξ y)
  haveI := RingHom.ker_isPrime (constantCoeff : MvPolynomial ι O →+* O)
  obtain ⟨P, p1, p2, w042049⟩ := w113447 _ f1 (RingHom.ker (eval₂Hom ξ y)) (RingHom.ker constantCoeff) (by
    rw [RingHom.comap_ker, ringHom_ext (f := (eval₂Hom ξ y).comp _) (g := ξ.comp constantCoeff) (by simp)
      fun i => by simp [w958683, e]]
    exact fun z hz => (congrArg ξ hz).trans (map_zero ξ))
  have w182631 : ∀ i, Ideal.Quotient.mk P (v858917 G a i) = Ideal.Quotient.mk P (v858917 G b i) := fun i =>
    Ideal.Quotient.eq.2 (by simpa using w042049.le (constantCoeff_X O i))
  obtain ⟨g, h1, h2⟩ := v749107 ((Ideal.Quotient.mk P).comp C) (RingHom.IsIntegral.tower_top constantCoeff _ (by
      rw [← ringHom_ext (f := (Ideal.Quotient.mk P).comp (bind₁ (v858917 G a - v858917 G b)).toRingHom)
        (g := ((Ideal.Quotient.mk P).comp C).comp constantCoeff) (by simp) fun i => by simp [w182631]]
      exact f1.1.trans _ _ (RingHom.isIntegral_of_surjective _ Ideal.Quotient.mk_surjective)))
    ((injective_iff_map_eq_zero _).2 fun c hc => by
      simpa using w042049.ge (show C c ∈ P.comap _ by simpa using Ideal.Quotient.eq_zero_iff_mem.1 hc)) O.subtype O.subtype_injective
  have ev : ∀ Q, g (Ideal.Quotient.mk P Q) = eval₂ O.subtype (fun i => g (Ideal.Quotient.mk P (X i))) Q := fun Q =>
    h1 ▸ w905297 (g.comp (Ideal.Quotient.mk P)) Q
  refine ⟨fun i => g (Ideal.Quotient.mk P (X i)), a, b, lt, funext fun i => ?_, fun z => hy (p1 (Ideal.Quotient.eq_zero_iff_mem.1
    (h2.le ((ev _).trans ?_))))⟩
  · rw [show v644959 F = fun y i => eval₂ O.subtype y (G i) from funext fun y => funext fun i => by rw [v644959, ← w586492, eval_map],
      ← w958683, ← w958683, ← ev, ← ev, w182631]
  · rw [← eval_map, hT]
    exact (map_mul _ _ _).trans (by rw [z, mul_zero])

variable {k ι : Type} [Field k] [Fintype ι] {d : ℕ} {F : ι → MvPolynomial ι k}
omit [Fintype ι] in
theorem w440814 (T : MvPolynomial ι k →+ MvPolynomial ι k) {g : ℕ → ℕ} (hg : Function.Injective g)
    (h : ∀ P n, P.IsHomogeneous n → (T P).IsHomogeneous (g n)) (P : MvPolynomial ι k) (n : ℕ) :
    homogeneousComponent (g n) (T P) = T (homogeneousComponent n P) := by
  rw [← P.sum_homogeneousComponent]
  simp only [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [homogeneousComponent_of_mem (h _ _ (homogeneousComponent_isHomogeneous i P)),
    homogeneousComponent_of_mem (homogeneousComponent_isHomogeneous i P), apply_ite T, map_zero]
  exact if_congr hg.eq_iff rfl rfl
omit [Fintype ι] in
theorem w378918 {B : MvPolynomial ι k} {m : ℕ} (h : B.IsHomogeneous m) (P : MvPolynomial ι k) (n : ℕ) :
    homogeneousComponent (m + n) (B * P) = B * homogeneousComponent n P :=
  w440814 (AddMonoidHom.mulLeft B) (add_right_injective m) (fun _ _ => h.mul) P n
omit [Fintype ι] in
theorem v838904.v926915 (h : v838904 d F) (P : MvPolynomial ι k) (n : ℕ) :
    homogeneousComponent (d * n) (bind₁ F P) = bind₁ F (homogeneousComponent n P) :=
  w440814 (bind₁ F).toRingHom.toAddMonoidHom (mul_right_injective₀ (by have := h.two; omega))
    (fun _ _ a => a.aeval F h.hom) P n
theorem v662648 {I : Ideal (MvPolynomial ι k)} (h : I.IsPrime) (a : MvPolynomial ι k) : a ≠ 0 → a ∈ I → ∃ p ∈ I, Prime p ∧ p ∣ a := by
  induction a using UniqueFactorizationMonoid.induction_on_prime with
  | h₁ => exact fun h => (h rfl).elim
  | h₂ x hx => exact fun _ m => (h.ne_top (I.eq_top_of_isUnit_mem m hx)).elim
  | h₃ a p ha hp ih =>
    exact fun _ m => (h.mem_or_mem m).elim (fun m => ⟨p, m, hp, dvd_mul_right _ _⟩)
      fun m => (ih ha m).imp fun r hr => ⟨hr.1, hr.2.1, hr.2.2.mul_left _⟩
variable [IsAlgClosed k] (h : v838904 d F)
include h
theorem v838904.nz : w070671 F := let ⟨_, _, _, hr⟩ := E291425.v560693 F d h.hom h.w721993; w978553 hr
theorem v838904.fin : (bind₁ F).toRingHom.IsIntegral ∧ Function.Injective (bind₁ F).toRingHom := by
  simpa only [sub_zero] using w885523.fin (H := 0) h.hom (fun _ => isHomogeneous_zero ι k 0) (zero_lt_two.trans_le h.two) h.nz
theorem v838904.v164908 {P : MvPolynomial ι k} (hP : P ≠ 0) : bind₁ F P ≠ 0 := (map_ne_zero_iff _ h.fin.2).2 hP
theorem v838904.w073250 {a b : MvPolynomial ι k} (c : IsRelPrime a b) : IsRelPrime (bind₁ F a) (bind₁ F b) := by
  by_cases ha : a = 0
  · exact ((isRelPrime_zero_left.1 (ha ▸ c)).map _).isRelPrime_right
  refine (UniqueFactorizationMonoid.isRelPrime_iff_no_prime_factors (h.v164908 ha)).2 fun π d1 d2 hπ => ?_
  haveI := (Ideal.span_singleton_prime hπ.ne_zero).2 hπ
  obtain ⟨ρ, r1, r2, w080042⟩ := v662648 (Ideal.comap_isPrime (bind₁ F).toRingHom (Ideal.span {π})) a ha (Ideal.mem_span_singleton.2 d1)
  haveI := (Ideal.span_singleton_prime r2.ne_zero).2 r2
  obtain ⟨Q, w087246, w105579, w358612⟩ := w113447 _ h.fin (Ideal.span {π}) (Ideal.span {ρ}) ((Ideal.span_singleton_le_iff_mem _).2 r1)
  obtain ⟨π', s1, s2, -⟩ := v662648 w105579 _ (h.v164908 r2.ne_zero) (w358612.le (Ideal.mem_span_singleton_self ρ))
  exact r2.not_isUnit (c w080042 (Ideal.mem_span_singleton.1 (w358612.ge (Q.mem_of_dvd
    ((hπ.associated_of_dvd s2 (Ideal.mem_span_singleton.1 (w087246 s1))).symm.dvd.trans d2) s1))))
theorem v838904.const {q : MvPolynomial ι k} (hq : q ≠ 0) (c : bind₁ F q ∣ q) : q = C (q.coeff 0) := by
  refine totalDegree_eq_zero_iff_eq_C.1 (by_contra fun n => ?_)
  obtain ⟨α, a1, a2⟩ := Finset.exists_mem_eq_sup _ (support_nonempty.2 hq) fun s : ι →₀ ℕ => s.sum fun _ e => e
  refine h.v164908 (P := homogeneousComponent q.totalDegree q) (fun z => mem_support_iff.1 a1 ?_) ((h.v926915 q _).symm.trans
    (homogeneousComponent_eq_zero _ _ ((totalDegree_le_of_dvd_of_isDomain c hq).trans_lt
      (lt_mul_of_one_lt_left (Nat.pos_of_ne_zero n) h.two))))
  have := coeff_homogeneousComponent q.totalDegree q α
  rw [if_pos (show α.degree = q.totalDegree from a2.symm), z] at this
  exact this.symm
theorem v838904.den {κ : Type} (q : MvPolynomial ι k) : ∀ a : κ → MvPolynomial ι k, q ≠ 0 →
    (∀ s, (∀ i, q ∣ s * a i) → ∀ i, bind₁ F q ∣ s * bind₁ F (a i)) → ∀ i, q ∣ a i := by
  refine wellFounded_dvdNotUnit.induction (C := fun q => ∀ a : κ → MvPolynomial ι k, q ≠ 0 →
    (∀ s, (∀ i, q ∣ s * a i) → ∀ i, bind₁ F q ∣ s * bind₁ F (a i)) → ∀ i, q ∣ a i) q fun q ih a hq H => ?_
  by_cases c : ∃ p, Prime p ∧ p ∣ q ∧ ∀ i, p ∣ a i
  · obtain ⟨p, p1, ⟨q, rfl⟩, p2⟩ := c
    choose a' e using p2
    obtain rfl := funext e
    refine fun i => mul_dvd_mul_left p (ih q ⟨right_ne_zero_of_mul hq, p, p1.not_isUnit, mul_comm _ _⟩ a'
      (right_ne_zero_of_mul hq) (fun s hs j => ?_) i)
    have := H s (fun j => by rw [mul_left_comm]; exact mul_dvd_mul_left p (hs j)) j
    rwa [map_mul, map_mul, mul_left_comm, mul_dvd_mul_iff_left (h.v164908 p1.ne_zero)] at this
  have : ∀ r, r ∣ q → bind₁ F r ∣ q := fun r => by
    induction r using UniqueFactorizationMonoid.induction_on_coprime with
    | h0 => rw [map_zero]; exact id
    | h1 hx => exact fun _ => (hx.map _).dvd
    | hpr n hp =>
      intro m
      obtain rfl | n0 := eq_or_ne n 0
      · simp
      obtain ⟨i, hi⟩ := not_forall.1 fun z => c ⟨_, hp, (dvd_pow_self _ n0).trans m, z⟩
      exact (h.w073250 (hp.irreducible.isRelPrime_iff_not_dvd.2 hi).pow_left).dvd_of_dvd_mul_right
        ((_root_.map_dvd _ m).trans (H q (fun _ => dvd_mul_right _ _) i))
    | hcp c x y =>
      intro m
      rw [map_mul]
      exact (h.w073250 c).mul_dvd (x (dvd_of_mul_right_dvd m)) (y (dvd_of_mul_left_dvd m))
  have e := h.const hq (this q dvd_rfl)
  rw [e] at hq ⊢
  exact fun i => ((Ne.isUnit (C_ne_zero.1 hq)).map C).dvd

end
end w901613.w885523
