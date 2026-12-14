import P.M74626
import P.M98524
import P.M18574

set_option autoImplicit false
noncomputable section
namespace w581521.w167885.w794955
open TensorProduct Function MvPolynomial IntermediateField
open scoped nonZeroDivisors

section
variable (A P : Type) [CommRing A] [IsDomain A] [CommRing P] [Algebra A P]
theorem v784864 [Algebra.Etale A P] : Algebra.IsAlgebraic A P := ⟨fun a => by
  have : Module.Finite (FractionRing A) (FractionRing A ⊗[A] P) := Algebra.FormallyUnramified.finite_of_free _ _
  exact (isAlgebraic_algHom_iff (Algebra.TensorProduct.includeRight (A := FractionRing A))
    (Algebra.TensorProduct.includeRight_injective (IsFractionRing.injective A _))).1
      (have := IsLocalization.isAlgebraic (FractionRing A) A⁰; (IsAlgebraic.of_finite (FractionRing A) _).restrictScalars A)⟩
variable [IsDomain P] [FaithfulSMul A P] [IsIntegrallyClosed A]
theorem w225675 [Algebra.Etale A P] : IsIntegrallyClosed P := by
  have := v784864 A P
  let e := IsLocalization.algEquiv (Algebra.algebraMapSubmonoid P A⁰) (P ⊗[A] FractionRing A) (FractionRing P)
  exact (isIntegrallyClosed_iff (FractionRing P)).2 fun {x} u =>
    (v974137.T.w695590 (FractionRing A) (u.map e.symm)).imp fun a v => (e.commutes a).symm.trans (e.eq_symm_apply.1 v)
theorem v832321 [CharZero A] [IsNoetherianRing A] (N : ℕ)
    (h : ∀ q : P, ∃ f : Polynomial A, f.Monic ∧ f.natDegree ≤ N ∧ f.eval₂ (algebraMap A P) q = 0) : Module.Finite A P := by
  have i : Algebra.IsIntegral A P := ⟨fun q => (h q).imp fun f u => ⟨u.1, u.2.2⟩⟩
  let := FractionRing.liftAlgebra A (FractionRing P)
  have := FractionRing.isScalarTower_liftAlgebra A (FractionRing P)
  have : FiniteDimensional (FractionRing A) (FractionRing P) := by_contra fun n => by
    obtain ⟨L, _, l⟩ := exists_lt_finrank_of_infinite_dimensional n N
    obtain ⟨α, a⟩ := Field.exists_primitive_element (FractionRing A) L
    obtain ⟨⟨b, _, c, c0, rfl⟩, e⟩ := IsLocalization.surj (Algebra.algebraMapSubmonoid P A⁰) α.1
    have j : IsIntegral (FractionRing A) (algebraMap P (FractionRing P) b) := (i.1 b).algebraMap.tower_top
    have := adjoin.finiteDimensional j
    obtain ⟨f, f1, f2, w207706⟩ := h b
    refine l.not_ge ((finrank_le_of_le_right (E := (FractionRing A)⟮algebraMap P (FractionRing P) b⟯) ?_).trans ?_)
    · rw [← lift_top _ L, ← a, lift_adjoin_simple, adjoin_simple_le_iff, eq_div_of_mul_eq (by
        simpa using nonZeroDivisors.ne_zero c0) e, ← IsScalarTower.algebraMap_apply,
        IsScalarTower.algebraMap_apply A (FractionRing A) (FractionRing P)]
      exact div_mem (mem_adjoin_simple_self _ _) (IntermediateField.algebraMap_mem _ _)
    · rw [adjoin.finrank j]
      exact ((Polynomial.natDegree_le_natDegree (minpoly.min _ _ (f1.map (algebraMap A _)) (by
        rw [Polynomial.aeval_map_algebraMap, Polynomial.aeval_algebraMap_apply, Polynomial.aeval_def, w207706, map_zero]))).trans
          Polynomial.natDegree_map_le).trans f2
  have := IsIntegralClosure.finite A (FractionRing A) (FractionRing P) (integralClosure A (FractionRing P))
  exact .of_injective ((IsScalarTower.toAlgHom A P (FractionRing P)).codRestrict (integralClosure A _)
    fun q => (i.1 q).algebraMap).toLinearMap fun a b e => IsFractionRing.injective P _ (congrArg Subtype.val e)
end

variable {k F P B : Type} [Field k] [CharZero k] [Field F] [CommRing P] [CommRing B] {n : ℕ}
  (g : MvPolynomial (Fin n) k →+* P) (d : Fin n → Derivation ℤ F F)
omit [CharZero k] in
theorem v592540 (s : P →+* F) (h1 : ∀ i j, d i (s (g (X j))) = if i = j then 1 else 0) (h2 : ∀ i a, d i (s (g (C a))) = 0) (i : Fin n)
    (a : MvPolynomial (Fin n) k) : d i (s (g a)) = s (g (pderiv i a)) := by
  induction a using MvPolynomial.induction_on with
  | C a => simp [h2]
  | add a b u v => simp [u, v]
  | mul_X a j u =>
    by_cases e : i = j
    · subst e; simp [u, h1]
    · simp [u, h1, e, Ne.symm]
theorem v202846 (w368920 : g.Etale) (ν : P →+* B) (e : B →+* F) (j : Injective e) (j' : Injective ν)
    (h : ∀ i a, d i (e (ν (g a))) = e (ν (g (pderiv i a)))) (st : ∀ i y, ∃ y', e y' = d i (e y)) (N : ℕ)
    (it : ∀ q, ∃ f : Polynomial P, f.Monic ∧ f.natDegree ≤ N ∧ f.eval₂ ν q = 0) :
    ν.Etale ∧ ν.Finite ∧ ∀ y, y ≠ 0 → ∃ r, r ≠ 0 ∧ y ∣ ν (g r) := by
  have := j.isDomain e
  have := j'.isDomain ν
  have w266215 : Injective g := (injective_iff_map_eq_zero g).2 fun a u => by_contra fun z => RingHom.ker_ne_top g (w934757.v717013
    (fun i b v => j' (j (by rw [← h, show g b = 0 from v]; simp))) u z)
  algebraize [g, ν, ν.comp g]
  let := ((ν.comp g).comp C).toAlgebra
  have : IsScalarTower k (MvPolynomial (Fin n) k) B := .of_algebraMap_eq' rfl
  have := (faithfulSMul_iff_algebraMap_injective (MvPolynomial (Fin n) k) P).2 w266215
  have := (faithfulSMul_iff_algebraMap_injective P B).2 j'
  have := w225675 (MvPolynomial (Fin n) k) P
  have := v784864 (MvPolynomial (Fin n) k) P
  have := Algebra.FiniteType.isNoetherianRing (MvPolynomial (Fin n) k) P
  have := charZero_of_injective_ringHom w266215
  have f := v832321 P B N it
  have a := Algebra.IsAlgebraic.trans (MvPolynomial (Fin n) k) P B
  obtain ⟨s, hs⟩ := (Algebra.FiniteType.trans (R := k) (S := MvPolynomial (Fin n) k) inferInstance
    (Algebra.FiniteType.trans (S := P) (A := B) inferInstance inferInstance)).1
  have q : (aeval (R := k) fun i => ν (g (X i))).toRingHom = ν.comp g := ringHom_ext (fun a => aeval_C _ a) fun i => aeval_X _ i
  have q' : ∀ a, aeval (R := k) (fun i => ν (g (X i))) a = ν (g a) := RingHom.congr_fun q
  choose D hD using st
  have t := w934757.w028737 (k := k) (fun i => ν (g (X i))) (Subtype.val : s → B) (fun a => by simp [hs])
    (fun b => (a.1 b.1).ringHom_of_comp_eq ((ν.comp g).codRestrict _ fun a => by
      rw [Algebra.adjoin_range_eq_range_aeval]; exact ⟨a, q' a⟩) (RingHom.id B)
        (fun a b u => w266215 (j' (congrArg Subtype.val u))) rfl) D
    (fun i => ⟨fun a b => j (by simp [hD]), fun a b => j (by simp [hD, mul_comm])⟩) fun i a => j (by rw [hD, q', q', h])
  have : Algebra.Etale (MvPolynomial (Fin n) k) B := (q ▸ t : (ν.comp g).Etale)
  exact ⟨Algebra.Etale.of_restrictScalars (MvPolynomial (Fin n) k) P B, f,
    fun y u => (a.1 y).exists_nonzero_dvd (mem_nonZeroDivisors_of_ne_zero u)⟩

theorem w994260 : w205751 := by
  intro F ι _ _ _ P Q _ μ pr n t d N k l w368920 h1 h2 c j st it
  let g : MvPolynomial (Fin n) k →+* P := eval₂Hom (Subring.inclusion l) t
  have h := v592540 g d P.subtype (fun i j => by rw [← h1]; simp [g]) fun i a => by
    rw [show g (C a) = _ from eval₂Hom_C _ _ _]; exact h2 i _ a.2
  have c' : ∀ b a, pr b (μ a) = P.subtype a := fun b => RingHom.congr_fun (c b)
  choose D hD using st
  have m := fun b => v202846 g d w368920 ((Ideal.Quotient.mk (RingHom.ker (pr b))).comp μ) (pr b).kerLift (pr b).kerLift_injective
    (fun a a' u => Subtype.ext ((c' b a).symm.trans ((congrArg (pr b).kerLift u).trans (c' b a'))))
    (fun i a => (congrArg _ (c' b _)).trans ((h i a).trans (c' b _).symm))
    (fun i y => let ⟨q, u⟩ := Ideal.Quotient.mk_surjective y; ⟨Ideal.Quotient.mk _ (D i q), u ▸ hD i q b⟩) N fun y => by
      obtain ⟨q, rfl⟩ := Ideal.Quotient.mk_surjective y
      exact (it q).imp fun f u => ⟨u.1, u.2.1, by rw [← Polynomial.hom_eval₂, u.2.2, map_zero]⟩
  have o : ∀ b b', ¬ RingHom.ker (pr b') ≤ RingHom.ker (pr b) → IsCoprime (RingHom.ker (pr b)) (RingHom.ker (pr b')) := fun b b' u => by
    obtain ⟨q, w087246, w105579⟩ := SetLike.not_le_iff_exists.1 u
    obtain ⟨r, w575353, y, v⟩ := (m b).2.2 _ (mt Ideal.Quotient.eq_zero_iff_mem.1 w105579)
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective y
    refine Ideal.isCoprime_iff_sup_eq.2 (Ideal.comap_eq_top_iff (f := μ.comp g).1 (w934757.v717013 (fun i a w => ?_)
      (Submodule.mem_sup.2 ⟨_, Ideal.Quotient.eq.1 v, _, Ideal.mul_mem_right y _ w087246, sub_add_cancel _ _⟩) w575353))
    obtain ⟨x, x0, x', x1, e⟩ := Submodule.mem_sup.1 w
    refine Submodule.mem_sup.2 ⟨D i x, (hD i x b).trans (by rw [show pr b x = 0 from x0, map_zero]), D i x',
      (hD i x' b').trans (by rw [show pr b' x' = 0 from x1, map_zero]), sub_eq_zero.1 (j _ fun β => ?_)⟩
    rw [map_sub, map_add, hD, hD, ← map_add, ← map_add, e, RingHom.comp_apply, RingHom.comp_apply, c', c', h, sub_self]
  let := μ.toAlgebra
  have m' : ∀ J : Set.range fun b => RingHom.ker (pr b), Algebra.Etale P (Q ⧸ J.1) ∧ Module.Finite P (Q ⧸ J.1) := by
    rintro ⟨_, b, rfl⟩
    exact ⟨RingHom.etale_algebraMap.1 (m b).1, RingHom.finite_algebraMap.1 (m b).2.1⟩
  have := fun J => (m' J).1
  have := fun J => (m' J).2
  let e := AlgEquiv.ofBijective (Pi.algHom P _ fun J : Set.range fun b => RingHom.ker (pr b) => Ideal.Quotient.mkₐ P J.1)
    ⟨(injective_iff_map_eq_zero _).2 fun q u => j q fun b => Ideal.Quotient.eq_zero_iff_mem.1 (congrFun u ⟨_, b, rfl⟩), fun x =>
      (Ideal.pi_quotient_surjective (by
        rintro ⟨_, b, rfl⟩ ⟨_, b', rfl⟩ u
        exact (not_and_or.1 fun v => u (Subtype.ext (le_antisymm_iff.2 v))).elim (fun v => (o _ _ v).symm) (o _ _)) x).imp
          fun r u => funext u⟩
  exact ⟨Algebra.Etale.of_equiv e.symm, Module.Finite.equiv e.symm.toLinearEquiv⟩

end w581521.w167885.w794955
