import Mathlib

set_option autoImplicit false
noncomputable section

namespace w675311.W.w926680
open MvPolynomial

theorem v834982 {A B k : Type} [CommRing A] [CommRing B] [Field k] [Algebra A B] [Algebra.IsIntegral A B]
    (inj : Function.Injective (algebraMap A B)) (ev : A →+* k) (w592866 : Function.Surjective ev) :
    ∃ (k' : Type) (_ : Field k') (φ : k →+* k') (ψ : B →+* k'), ψ.comp (algebraMap A B) = φ.comp ev := by
  have := RingHom.ker_isMaximal_of_surjective ev w592866
  obtain ⟨Q, hQ, e⟩ := Ideal.exists_ideal_over_maximal_of_isIntegral (S := B) (RingHom.ker ev) (by
    rw [(RingHom.injective_iff_ker_eq_bot _).1 inj]
    exact bot_le)
  let _ := Ideal.Quotient.field Q
  have le : RingHom.ker ev ≤ RingHom.ker ((Ideal.Quotient.mk Q).comp (algebraMap A B)) := fun a ha => by
    rw [← e] at ha
    exact Ideal.Quotient.eq_zero_iff_mem.2 ha
  exact ⟨B ⧸ Q, inferInstance, _, Ideal.Quotient.mk Q, (ev.liftOfRightInverse_comp _ (Function.rightInverse_surjInv w592866) ⟨_, le⟩).symm⟩

theorem v852754 {A L ν : Type} (F : Type) [CommRing A] [IsDomain A] [IsIntegrallyClosed A] [Field F] [CharZero F] [Field L] [Algebra A F]
    [IsFractionRing A F] [Algebra F L] [Algebra A L] [IsScalarTower A F L] {ξ : ν → L} (hξ : ∀ i, IsIntegral A (ξ i))
    (l : MvPolynomial ν A) (hl : IsIntegral A (aeval ξ l)) : ∃ (B : Type) (_ : CommRing B) (_ : IsDomain B) (_ : Algebra A B) (M : Multiset B),
      Algebra.IsIntegral A B ∧ Function.Injective (algebraMap A B) ∧ M.Nodup ∧
      (minpoly A (aeval ξ l)).map (algebraMap A B) = (M.map fun r => Polynomial.X - Polynomial.C r).prod ∧
      ∀ r ∈ M, ∃ η : ν → B, (∀ g : MvPolynomial ν A, aeval ξ g = 0 → aeval η g = 0) ∧ aeval η l = r := by
  obtain ⟨Ω, _, _, _⟩ : ∃ (Ω : Type) (_ : Field Ω) (_ : Algebra F Ω), IsAlgClosed Ω := ⟨AlgebraicClosure F, inferInstance, inferInstance, inferInstance⟩
  let _ : Algebra A Ω := ((algebraMap F Ω).comp (algebraMap A F)).toAlgebra
  have : IsScalarTower A F Ω := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have e : (minpoly F (aeval ξ l)).map (algebraMap F Ω) = (minpoly A (aeval ξ l)).map (algebraMap A Ω) := by
    rw [minpoly.isIntegrallyClosed_eq_field_fractions' F hl, Polynomial.map_map, ← IsScalarTower.algebraMap_eq]
  have w097175 := minpoly.monic hl
  obtain ⟨M, hM⟩ : ∃ M : Multiset (integralClosure A Ω), M.map Subtype.val = ((minpoly A (aeval ξ l)).map (algebraMap A Ω)).roots := by
    refine CanLift.prf _ fun r hr => ⟨_, w097175, ?_⟩
    rw [← Polynomial.eval_map]
    exact Polynomial.isRoot_of_mem_roots hr
  have inj : Function.Injective (algebraMap A Ω) := (algebraMap F Ω).injective.comp (IsFractionRing.injective A F)
  refine ⟨integralClosure A Ω, inferInstance, inferInstance, inferInstance, M, inferInstance, fun a b h => inj (congrArg Subtype.val h),
    Multiset.Nodup.of_map Subtype.val ?_, Polynomial.map_injective (algebraMap _ Ω) Subtype.val_injective ?_, fun r hr => ?_⟩
  · rw [hM, ← e]
    exact Polynomial.nodup_roots (minpoly.irreducible hl.tower_top).separable.map
  · rw [Polynomial.map_map, ← IsScalarTower.algebraMap_eq, (IsAlgClosed.splits _).eq_prod_roots_of_monic (w097175.map _), ← hM,
      Polynomial.map_multiset_prod, Multiset.map_map, Multiset.map_map]
    refine congrArg _ (Multiset.map_congr rfl fun a _ => ?_)
    simp
  · let w005195 : ν → IntermediateField.adjoin F (Set.range ξ) := fun i => ⟨ξ i, IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩⟩
    have v : ∀ g : MvPolynomial ν A, ((aeval w005195 g : IntermediateField.adjoin F (Set.range ξ)) : L) = aeval ξ g := fun g =>
      comp_aeval_apply w005195 ((IntermediateField.adjoin F (Set.range ξ)).val.restrictScalars A) g
    have w022064 : Polynomial.aeval (r : Ω) (minpoly F (aeval ξ l)) = 0 := by
      rw [Polynomial.aeval_def, ← Polynomial.eval_map, e]
      exact Polynomial.isRoot_of_mem_roots (hM ▸ Multiset.mem_map_of_mem _ hr)
    obtain ⟨s, hs⟩ := IntermediateField.exists_algHom_adjoin_of_splits_of_aeval (S := Set.range ξ) (K := Ω)
      (by rintro _ ⟨i, rfl⟩; exact ⟨(hξ i).tower_top, IsAlgClosed.splits _⟩) (v l ▸ (aeval w005195 l).2) w022064
    let η : ν → integralClosure A Ω := fun i => ⟨s (w005195 i), IsIntegral.map (s.restrictScalars A)
      ((isIntegral_algHom_iff ((IntermediateField.adjoin F (Set.range ξ)).val.restrictScalars A) Subtype.val_injective).1 (hξ i))⟩
    have w : ∀ g : MvPolynomial ν A, ((aeval η g : integralClosure A Ω) : Ω) = s (aeval w005195 g) := fun g =>
      (comp_aeval_apply η (integralClosure A Ω).val g).trans (comp_aeval_apply w005195 (s.restrictScalars A) g).symm
    refine ⟨η, fun g z => Subtype.ext ?_, Subtype.ext ?_⟩
    · rw [w, show aeval w005195 g = 0 from Subtype.ext ((v g).trans z), map_zero]
      rfl
    · rw [w, ← hs]
      exact congrArg s (Subtype.ext (v l))

variable {O B k : Type} [CommRing O] [CommRing B] [CommRing k] {N c : ℕ}

theorem v393700 (ι : O →+* B) (ψ : B →+* k) {η η' : Fin N → B} {z : Fin N → k} (h : ψ ∘ η = z) (h' : ψ ∘ η' = z) (g : MvPolynomial (Fin N) O) :
    ∃ a : Fin N → B, eval₂ ι η g - eval₂ ι η' g = ∑ i, a i * (η i - η' i) ∧ ∀ i, ψ (a i) = eval₂ (ψ.comp ι) z (pderiv i g) := by
  induction g using MvPolynomial.induction_on with
  | C a => exact ⟨0, by simp, by simp⟩
  | add p q hp hq =>
    obtain ⟨a, a1, a2⟩ := hp
    obtain ⟨b, w747348, w583709⟩ := hq
    refine ⟨a + b, ?_, fun i => by simp [a2, w583709]⟩
    simp only [eval₂_add, Pi.add_apply, add_mul, Finset.sum_add_distrib, ← a1, ← w747348]
    ring
  | mul_X p l hp =>
    obtain ⟨a, a1, a2⟩ := hp
    refine ⟨fun i => a i * η l + if i = l then eval₂ ι η' p else 0, ?_, fun i => ?_⟩
    · simp only [eval₂_mul, eval₂_X, add_mul, Finset.sum_add_distrib, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true,
        mul_right_comm _ (η l), ← Finset.sum_mul, ← a1]
      ring
    · have e : ψ (eval₂ ι η' p) = eval₂ (ψ.comp ι) z p := by rw [eval₂_comp_left, h']
      have e' : ψ (η l) = z l := congrFun h l
      by_cases q : i = l
      · subst q
        simp [a2, e, e', mul_comm, add_comm]
      · simp [a2, e', q, Ne.symm q, mul_comm]

theorem v584265 [IsDomain B] (ι : O →+* B) (ψ : B →+* k) {η η' : Fin N → B} {z : Fin N → k} (h : ψ ∘ η = z) (h' : ψ ∘ η' = z) {κ : Fin c → Fin N}
    (off : ∀ i ∉ Set.range κ, η i = η' i) {G : Fin c → MvPolynomial (Fin N) O} (g : ∀ j, eval₂ ι η (G j) = 0) (g' : ∀ j, eval₂ ι η' (G j) = 0)
    (m : eval₂ (ψ.comp ι) z (Matrix.of fun i j => pderiv (κ j) (G i)).det ≠ 0) : η = η' := by
  choose a a1 a2 using fun j => v393700 ι ψ h h' (G j)
  have d : (Matrix.of fun i j => a i (κ j)).det ≠ 0 := fun e => m (by
    have := congrArg ψ e
    rw [map_zero, RingHom.map_det] at this
    rw [← this, ← coe_eval₂Hom, RingHom.map_det]
    congr 1
    ext i j
    simp [a2])
  have inj : Function.Injective κ := fun i j e => by
    by_contra n
    exact d (Matrix.det_zero_of_column_eq n fun l => by simp [e])
  have := Matrix.eq_zero_of_mulVec_eq_zero d (v := fun j => η (κ j) - η' (κ j)) (_root_.funext fun i => by
    have := a1 i
    rw [g, g', sub_self] at this
    exact (Fintype.sum_of_injective κ inj _ _ (fun l hl => by rw [off l hl, sub_self, mul_zero]) fun _ => rfl).trans this.symm)
  funext i
  by_cases q : i ∈ Set.range κ
  · obtain ⟨j, rfl⟩ := q
    exact sub_eq_zero.1 (congrFun this j)
  · exact off i q

variable {T : Type} (e : T → Fin N) (l : MvPolynomial (Fin N) O)

def w456816 : Polynomial (MvPolynomial T O) →+* MvPolynomial (Fin N) O := Polynomial.eval₂RingHom (rename e : _ →ₐ[O] _).toRingHom l

theorem w506528 (n : ℕ) (a : MvPolynomial T O) : w456816 e l (Polynomial.monomial n a) = rename e a * l ^ n := Polynomial.eval₂_monomial _ _

theorem w872403 (ρ : O →+* B) (z : Fin N → B) (q : Polynomial (MvPolynomial T O)) :
    eval₂ ρ z (w456816 e l q) = (q.map (eval₂Hom ρ (z ∘ e))).eval (eval₂ ρ z l) := by
  induction q using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, eval₂_add, hp, hq, Polynomial.map_add, Polynomial.eval_add]
  | monomial n a => rw [w506528, eval₂_mul, eval₂_pow, eval₂_rename, Polynomial.map_monomial, Polynomial.eval_monomial, coe_eval₂Hom]

theorem w731755 {i : Fin N} (hi : i ∉ Set.range e) (q : Polynomial (MvPolynomial T O)) :
    pderiv i (w456816 e l q) = w456816 e l q.derivative * pderiv i l := by
  induction q using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, map_add, hp, hq, map_add, map_add, add_mul]
  | monomial n a =>
    have : pderiv i (rename e a) = 0 := pderiv_eq_zero_of_notMem_vars fun h => by
      obtain ⟨j, -, hj⟩ := mem_vars_rename e a h
      exact hi ⟨j, hj⟩
    rw [w506528, Polynomial.derivative_monomial, w506528, pderiv_mul, this, pderiv_pow, map_mul, map_natCast]
    ring

theorem w378918 (hl : l.IsHomogeneous 1) (a : MvPolynomial T O) (i j : ℕ) :
    homogeneousComponent (i + j) (rename e a * l ^ j) = rename e (homogeneousComponent i a) * l ^ j := by
  have hm : ∀ n, rename e (homogeneousComponent n a) * l ^ j ∈ homogeneousSubmodule (Fin N) O (n + j) := fun n =>
    (homogeneousComponent_isHomogeneous n a).rename_isHomogeneous.mul (by simpa using hl.pow j)
  conv_lhs => rw [← sum_homogeneousComponent a, map_sum, Finset.sum_mul, map_sum]
  rw [Finset.sum_eq_single i (fun n _ h => ?_) fun h => ?_, homogeneousComponent_of_mem (hm i), if_pos rfl]
  · rw [homogeneousComponent_of_mem (hm n), if_neg (by omega)]
  · rw [homogeneousComponent_eq_zero i a (by simpa using h)]
    simp

theorem w785633 (hl : l.IsHomogeneous 1) {p : Polynomial (MvPolynomial T O)} (w097175 : p.Monic) : ∃ q : Polynomial (MvPolynomial T O),
    q.Monic ∧ q.natDegree ≤ p.natDegree ∧ homogeneousComponent p.natDegree (w456816 e l p) = w456816 e l q := by
  have le : (∑ j ∈ Finset.range (p.natDegree + 1), Polynomial.monomial j (homogeneousComponent (p.natDegree - j) (p.coeff j))).natDegree ≤
      p.natDegree := Polynomial.natDegree_sum_le_of_forall_le _ _ fun j hj =>
    (Polynomial.natDegree_monomial_le _).trans (Nat.lt_succ_iff.1 (Finset.mem_range.1 hj))
  refine ⟨_, Polynomial.monic_of_natDegree_le_of_coeff_eq_one _ le ?_, le, ?_⟩
  · simp [Polynomial.coeff_monomial, w097175.coeff_natDegree]
  · conv_lhs => arg 2; rw [p.as_sum_range]
    rw [map_sum, map_sum, map_sum]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [w506528, w506528, ← w378918 e l hl, Nat.sub_add_cancel (Nat.lt_succ_iff.1 (Finset.mem_range.1 hj))]

theorem v717013 [IsDomain k] (ψ : B →+* k) {M : Multiset B} (nd : M.Nodup) {a : k} {r : B} (hr : r ∈ M) (h : ψ r = a)
    (u : ∀ r' ∈ M, ψ r' = a → r' = r) : ((M.map fun r => Polynomial.X - Polynomial.C r).prod.map ψ).derivative.eval a ≠ 0 := by
  obtain ⟨M, rfl⟩ := Multiset.exists_cons_of_mem hr
  rw [Multiset.map_cons, Multiset.prod_cons, Polynomial.map_mul, Polynomial.derivative_mul, Polynomial.map_sub, Polynomial.map_X,
    Polynomial.map_C, h, Polynomial.derivative_X_sub_C, one_mul, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_sub,
    Polynomial.eval_X, Polynomial.eval_C, sub_self, zero_mul, add_zero, Polynomial.map_multiset_prod, Polynomial.eval_multiset_prod,
    Multiset.map_map, Multiset.map_map]
  refine Multiset.prod_ne_zero fun z => ?_
  obtain ⟨r', m, z⟩ := Multiset.mem_map.1 z
  have := u r' (Multiset.mem_cons_of_mem m) (sub_eq_zero.1 (by simpa using z)).symm
  exact (Multiset.nodup_cons.1 nd).1 (this ▸ m)

theorem v485831 [IsDomain k] (ψ : B →+* k) {M : Multiset B} {a : k}
    (h : ((M.map fun r => Polynomial.X - Polynomial.C r).prod.map ψ).eval a = 0) : ∃ r ∈ M, ψ r = a := by
  rw [Polynomial.map_multiset_prod, Polynomial.eval_multiset_prod, Multiset.map_map, Multiset.map_map, Multiset.prod_eq_zero_iff] at h
  obtain ⟨r, m, z⟩ := Multiset.mem_map.1 h
  exact ⟨r, m, (sub_eq_zero.1 (by simpa using z)).symm⟩

theorem w110703 {A L : Type} [CommRing A] [Field L] [Algebra A L] {S : Subring L} (h : S ≤ (algebraMap A L).range) {x : L}
    (hx : IsIntegral S x) : IsIntegral A x := by
  obtain ⟨p, w097175, z⟩ := hx
  obtain ⟨q, hq, -, w246276⟩ := Polynomial.lifts_and_natDegree_eq_and_monic (f := algebraMap A L) (p := p.map (algebraMap S L))
    ((Polynomial.lifts_iff_coeff_lifts _).2 fun n => by rw [Polynomial.coeff_map]; exact h (p.coeff n).2) (w097175.map _)
  exact ⟨q, w246276, by rw [← Polynomial.eval_map, hq, Polynomial.eval_map, z]⟩

theorem v666667 (O : Type) [CommRing O] [IsDomain O] [IsIntegrallyClosed O] (T : Type) [Finite T] : IsIntegrallyClosed (MvPolynomial T O) := by
  induction T using Finite.induction_empty_option with
  | of_equiv e h => exact IsIntegrallyClosed.of_equiv (renameEquiv O e).toRingEquiv
  | h_empty => exact IsIntegrallyClosed.of_equiv (isEmptyRingEquiv O _).symm
  | h_option h => exact IsIntegrallyClosed.of_equiv (optionEquivLeft O _).symm.toRingEquiv

theorem w348245 {K L T : Type} [Field K] [Field L] [Algebra K L] (O : ValuationSubring K) {y : T → L} (w465623 : AlgebraicIndependent K y)
    {F : IntermediateField K L} (hF : F = IntermediateField.adjoin K (Set.range y)) :
    ∃ (_ : Algebra (MvPolynomial T O) F) (_ : Algebra (MvPolynomial T O) L), IsScalarTower (MvPolynomial T O) F L ∧
      IsFractionRing (MvPolynomial T O) F ∧ algebraMap (MvPolynomial T O) L = eval₂Hom ((algebraMap K L).comp O.subtype) y ∧
      Subring.closure (algebraMap K L '' O ∪ Set.range y) ≤ (algebraMap (MvPolynomial T O) L).range := by
  have m : ∀ i, y i ∈ F := fun i => hF ▸ IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩
  let _ : Algebra (MvPolynomial T O) F := (eval₂Hom ((algebraMap K F).comp O.subtype) fun i => ⟨y i, m i⟩).toAlgebra
  let _ : Algebra (MvPolynomial T O) L := ((algebraMap F L).comp (algebraMap (MvPolynomial T O) F)).toAlgebra
  have : IsScalarTower (MvPolynomial T O) F L := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have e : algebraMap (MvPolynomial T O) L = eval₂Hom ((algebraMap K L).comp O.subtype) y := comp_eval₂Hom _ _ _
  have le : Subring.closure (algebraMap K L '' O ∪ Set.range y) ≤ (algebraMap (MvPolynomial T O) L).range := Subring.closure_le.2 (by
    rintro _ (⟨a, ha, rfl⟩ | ⟨i, rfl⟩)
    · exact ⟨C ⟨a, ha⟩, by rw [e, eval₂Hom_C]; rfl⟩
    · exact ⟨X i, by rw [e, eval₂Hom_X']⟩)
  have inj : Function.Injective (algebraMap (MvPolynomial T O) L) := fun a b h =>
    map_injective O.subtype O.subtype_injective (w465623 (by rwa [aeval_def, aeval_def, eval₂_map, eval₂_map, ← coe_eval₂Hom, ← e]))
  have : FaithfulSMul (MvPolynomial T O) F := (faithfulSMul_iff_algebraMap_injective _ _).2 fun a b h => inj (congrArg Subtype.val h)
  refine ⟨inferInstance, inferInstance, inferInstance, IsFractionRing.of_field _ _ fun z => ?_, e, le⟩
  have cl : F.toSubfield ≤ Subfield.closure (algebraMap K L '' O ∪ Set.range y) := by
    rw [hF, IntermediateField.adjoin_toSubfield, Subfield.closure_le]
    rintro _ (⟨a, rfl⟩ | h)
    · rcases O.mem_or_inv_mem a with h | h
      · exact Subfield.subset_closure (Or.inl ⟨a, h, rfl⟩)
      · rw [← inv_inv a, map_inv₀]
        exact inv_mem (Subfield.subset_closure (Or.inl ⟨_, h, rfl⟩))
    · exact Subfield.subset_closure (Or.inr h)
  obtain ⟨a, ha, b, hb, h⟩ := Subfield.mem_closure_iff.1 (cl z.2)
  obtain ⟨a, rfl⟩ := le ha
  obtain ⟨b, rfl⟩ := le hb
  exact ⟨a, b, Subtype.ext h.symm⟩

theorem v044035 {O F L k : Type} [CommRing O] [IsDomain O] [IsIntegrallyClosed O] [Field F] [CharZero F] [Field L] [Field k] [Algebra F L] {D : ℕ}
    (ι : O →+* L) (π : O →+* k) (w592866 : Function.Surjective π) (ξ : Fin N → L) (κ : Fin c → Fin N)
    [Algebra (MvPolynomial {i // i ∉ Set.range κ} O) F] [Algebra (MvPolynomial {i // i ∉ Set.range κ} O) L]
    [IsScalarTower (MvPolynomial {i // i ∉ Set.range κ} O) F L] [IsFractionRing (MvPolynomial {i // i ∉ Set.range κ} O) F]
    (al : algebraMap (MvPolynomial {i // i ∉ Set.range κ} O) L = eval₂Hom ι (ξ ∘ Subtype.val))
    (int : ∀ i, IsIntegral (MvPolynomial {i // i ∉ Set.range κ} O) (ξ i)) {I : Ideal (MvPolynomial (Fin N) O)} (hI : ∀ f, f ∈ I ↔ eval₂ ι ξ f = 0)
    (hom : ∀ f ∈ I, ∀ m, homogeneousComponent m f ∈ I) {l : MvPolynomial (Fin N) O} (hl : l.IsHomogeneous 1) (x : Fin N → k)
    {χ : Polynomial F} (w013014 : χ ≠ 0) (w917545 : χ.natDegree ≤ D) (w426893 : Polynomial.aeval (eval₂ ι ξ l) χ = 0)
    (sep : ∀ (k' : Type) [Field k'] (φ : k →+* k') (z : Fin N → k'), (∀ f ∈ I, eval₂ (φ.comp π) z f = 0) →
      (∀ i ∉ Set.range κ, z i = φ (x i)) → eval₂ (φ.comp π) z l = φ (eval₂ π x l) → z = φ ∘ x) :
    ∃ f ∈ I, ∃ m ≤ D, f.IsHomogeneous m ∧ ((∃ g ∈ I, eval₂ π x g ≠ 0) → eval₂ π x f ≠ 0) ∧
      ∀ G : Fin c → MvPolynomial (Fin N) O, (∀ j, G j ∈ I) → (∀ g ∈ I, eval₂ π x g = 0) →
        eval₂ π x (Matrix.of fun i j => pderiv (κ j) (G i)).det ≠ 0 →
          ∃ u ≠ 0, ∀ j, eval₂ π x (pderiv (κ j) f) = u * eval₂ π x (pderiv (κ j) l) := by
  have := v666667 O {i // i ∉ Set.range κ}
  have ev : ∀ (S : Type) [CommRing S] [Algebra (MvPolynomial {i // i ∉ Set.range κ} O) S] (z : Fin N → S) (g : MvPolynomial (Fin N) O),
      aeval z (map (C : O →+* MvPolynomial {i // i ∉ Set.range κ} O) g) = eval₂ ((algebraMap _ S).comp C) z g := fun S _ _ z g => by
    rw [aeval_def, eval₂_map]
  have w382967 : (algebraMap (MvPolynomial {i // i ∉ Set.range κ} O) L).comp C = ι := RingHom.ext fun a => by rw [al, RingHom.comp_apply, eval₂Hom_C]
  have el := (ev L ξ l).trans (by rw [w382967])
  have w281353 : IsIntegral (MvPolynomial {i // i ∉ Set.range κ} O) (aeval ξ (map (C : O →+* MvPolynomial {i // i ∉ Set.range κ} O) l)) :=
    (Algebra.adjoin_le (S := integralClosure _ L) (Set.range_subset_iff.2 int)) ((Algebra.adjoin_range_eq_range_aeval _ ξ).ge ⟨_, rfl⟩)
  obtain ⟨B, _, _, _, M, _, inj, nd, hM, w022064⟩ := v852754 F int _ w281353
  rw [el] at w281353 hM
  obtain ⟨k', _, φ, ψ, sq⟩ := v834982 inj (eval₂Hom π (x ∘ Subtype.val)) fun a => by
    obtain ⟨a, rfl⟩ := w592866 a
    exact ⟨C a, eval₂Hom_C _ _ _⟩
  have sc : ψ.comp ((algebraMap _ B).comp C) = φ.comp π := RingHom.ext fun a => by
    rw [← RingHom.comp_assoc, sq, RingHom.comp_apply, RingHom.comp_apply, eval₂Hom_C, RingHom.comp_apply]
  have w204303 : ∀ q, w456816 Subtype.val l q ∈ I ↔ Polynomial.aeval (eval₂ ι ξ l) q = 0 := fun q => by
    rw [hI, w872403, ← al, Polynomial.eval_map, Polynomial.aeval_def]
  have w097175 := minpoly.monic w281353
  have dg : (minpoly (MvPolynomial {i // i ∉ Set.range κ} O) (eval₂ ι ξ l)).natDegree ≤ D := by
    have := Polynomial.natDegree_le_of_dvd (minpoly.dvd F _ w426893) w013014
    rw [minpoly.isIntegrallyClosed_eq_field_fractions' F w281353, w097175.natDegree_map] at this
    exact this.trans w917545
  have w254510 := (w204303 _).2 (minpoly.aeval _ _)
  have w589363 : FaithfulSMul (MvPolynomial {i // i ∉ Set.range κ} O) L := (faithfulSMul_iff_algebraMap_injective _ _).2 (by
    rw [IsScalarTower.algebraMap_eq _ F L]
    exact (algebraMap F L).injective.comp (IsFractionRing.injective _ F))
  obtain ⟨q, w246276, dq, hq⟩ := w785633 Subtype.val l hl w097175
  rw [Polynomial.eq_of_monic_of_dvd_of_natDegree_le w097175 w246276 (minpoly.isIntegrallyClosed_dvd w281353 ((w204303 q).1 (hq ▸ hom _ w254510 _))) dq] at hq
  generalize minpoly (MvPolynomial {i // i ∉ Set.range κ} O) (eval₂ ι ξ l) = p at hq w254510 dg hM
  have w161593 : ∀ q, φ (eval₂ π x (w456816 Subtype.val l q)) = ((q.map (algebraMap _ B)).map ψ).eval (φ (eval₂ π x l)) := fun q => by
    rw [w872403, Polynomial.map_map, sq, ← Polynomial.map_map, Polynomial.eval_map φ, Polynomial.eval₂_hom]
  have pt : ∀ r ∈ M, ψ r = φ (eval₂ π x l) → ∃ η : Fin N → B, ψ ∘ η = φ ∘ x ∧ (∀ g ∈ I, eval₂ ((algebraMap _ B).comp C) η g = 0) ∧
      (∀ i (h : i ∉ Set.range κ), η i = algebraMap (MvPolynomial {i // i ∉ Set.range κ} O) B (X ⟨i, h⟩)) ∧
      eval₂ ((algebraMap _ B).comp C) η l = r := fun r hr h => by
    obtain ⟨η, z, e⟩ := w022064 r hr
    have a : ∀ g ∈ I, eval₂ ((algebraMap _ B).comp C) η g = 0 := fun g hg => (ev B η g).symm.trans (z _ (by rw [ev, w382967]; exact (hI g).1 hg))
    have b : ∀ i (h : i ∉ Set.range κ), η i = algebraMap (MvPolynomial {i // i ∉ Set.range κ} O) B (X ⟨i, h⟩) := fun i h => by
      have := z (X i - C (X ⟨i, h⟩)) (by rw [map_sub, aeval_X, aeval_C, al, eval₂Hom_X']; exact sub_self _)
      rwa [map_sub, aeval_X, aeval_C, sub_eq_zero] at this
    rw [ev] at e
    refine ⟨η, sep k' φ _ (fun g hg => ?_) (fun i hi => ?_) ?_, a, b, e⟩
    · rw [← sc, ← eval₂_comp_left, a g hg, map_zero]
    · rw [Function.comp_apply, b i hi, ← RingHom.comp_apply, sq, RingHom.comp_apply, eval₂Hom_X']
      rfl
    · rw [← sc, ← eval₂_comp_left, e, h]
  have w744206 : eval₂ π x (w456816 Subtype.val l p) = 0 → ∃ r ∈ M, ψ r = φ (eval₂ π x l) := fun z => v485831 ψ (by rw [← hM, ← w161593, z, map_zero])
  refine ⟨_, w254510, _, dg, hq ▸ homogeneousComponent_isHomogeneous _ _, ?_, fun G hG on m =>
    ⟨eval₂ π x (w456816 Subtype.val l p.derivative), fun z => ?_, fun j => ?_⟩⟩
  · rintro ⟨g, hg, n⟩ z
    obtain ⟨r, hr, h⟩ := w744206 z
    obtain ⟨η, e, a, -⟩ := pt r hr h
    refine n (φ.injective ?_)
    rw [eval₂_comp_left, ← sc, ← e, ← eval₂_comp_left, a g hg, map_zero, map_zero]
  · obtain ⟨r, hr, h⟩ := w744206 (on _ w254510)
    obtain ⟨η, e, a, b, rfl⟩ := pt r hr h
    refine v717013 ψ nd hr h (fun r' hr' h' => ?_) ?_
    · obtain ⟨η', e', a', b', rfl⟩ := pt r' hr' h'
      rw [v584265 _ ψ e' e (fun i hi => (b' i hi).trans (b i hi).symm) (fun j => a' _ (hG j)) (fun j => a _ (hG j)) ?_]
      rw [sc, ← eval₂_comp_left]
      exact (map_ne_zero φ).2 m
    · rw [← hM, Polynomial.derivative_map, Polynomial.derivative_map, ← w161593, z, map_zero]
  · rw [w731755 _ _ (by rintro ⟨i, h⟩; exact i.2 ⟨j, h.symm⟩), eval₂_mul]

theorem v761359 (N c D : ℕ) (K L : Type) [Field K] [CharZero K] [Field L] [Algebra K L]
    (O : ValuationSubring K) (ξ : Fin N → L) (κ : Fin c → Fin N) (I : Ideal (MvPolynomial (Fin N) O)) (t : Fin N → O)
    {k : Type} [Field k] (π : O →+* k) (w592866 : Function.Surjective π) (x : Fin N → k) {S : Set L} (hS : S = Set.range fun i : {i // i ∉ Set.range κ} => ξ i)
    (χ : Polynomial (IntermediateField.adjoin K S)) (hI : ∀ f, f ∈ I ↔ aeval ξ (map O.subtype f) = 0)
    (hom : ∀ f ∈ I, ∀ m, homogeneousComponent m f ∈ I) (w465623 : AlgebraicIndependent K fun i : {i // i ∉ Set.range κ} => ξ i)
    (int : ∀ i, IsIntegral (Subring.closure (algebraMap K L '' O ∪ S)) (ξ i)) (w013014 : χ ≠ 0) (w917545 : χ.natDegree ≤ D)
    (w426893 : Polynomial.aeval (∑ i, (t i : K) • ξ i) χ = 0)
    (sep : ∀ (k' : Type) [Field k'] (φ : k →+* k') (z : Fin N → k'), (∀ f ∈ I, eval₂ (φ.comp π) z f = 0) →
      (∀ i ∉ Set.range κ, z i = φ (x i)) → ∑ i, φ (π (t i)) * (z i - φ (x i)) = 0 → z = φ ∘ x) :
    ∃ f ∈ I, ∃ m ≤ D, f.IsHomogeneous m ∧ ((∃ g ∈ I, eval₂ π x g ≠ 0) → eval₂ π x f ≠ 0) ∧
      ∀ G : Fin c → MvPolynomial (Fin N) O, (∀ j, G j ∈ I) → (∀ g ∈ I, eval₂ π x g = 0) →
        eval₂ π x (Matrix.of fun i j => pderiv (κ j) (G i)).det ≠ 0 → ∃ u ≠ 0, ∀ j, eval₂ π x (pderiv (κ j) f) = u * π (t (κ j)) := by
  subst hS
  obtain ⟨_, _, _, _, al, le⟩ := w348245 O w465623 rfl
  have d : ∀ j, eval₂ π x (pderiv j (∑ i, C (t i) * X i : MvPolynomial (Fin N) O)) = π (t j) := fun j => by
    simp [pderiv_X, Pi.single_apply]
  have := v044035 ((algebraMap K L).comp O.subtype) π w592866 ξ κ al (fun i => w110703 le (int i)) (fun f => by rw [hI, aeval_def, eval₂_map]) hom
    (l := ∑ i, C (t i) * X i) (IsHomogeneous.sum _ _ _ fun i _ => isHomogeneous_C_mul_X _ i) x w013014 w917545 (by
      rw [← w426893]
      congr 2
      simp [Algebra.smul_def]) fun k' _ φ z a b h => sep k' φ z a b (by
      simp only [mul_sub, Finset.sum_sub_distrib, sub_eq_zero]
      simpa using h)
  simpa only [d] using this

end w675311.W.w926680
