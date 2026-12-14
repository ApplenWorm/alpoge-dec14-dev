import Mathlib
set_option autoImplicit false
noncomputable section
namespace w581521.w556393.w141886
open PowerSeries
open Ideal (span)

variable {A B : Type} [CommRing A] [CommRing B]

theorem ev (I : Ideal B) (h : IsAdicComplete I B) (j : A →+* B) {s : B} (hs : s ∈ I) :
    ∃ E : A⟦X⟧ →+* B, (∀ c, E (C c) = j c) ∧ E X = s := by
  let : WithIdeal B := ⟨I⟩
  let : UniformSpace A := ⊥
  obtain ⟨_, _⟩ := (IsAdic.isAdicComplete_iff (I := I) rfl).1 h
  refine ⟨eval₂Hom (φ := j) continuous_of_discreteTopology (WithIdeal.isTopologicallyNilpotent_of_mem hs), fun c => ?_, ?_⟩
  · rw [coe_eval₂Hom, eval₂_C]
  · rw [coe_eval₂Hom, eval₂_X]

theorem w776646 (I : Ideal A) [IsPrecomplete I A] [Algebra A B] [Module.Finite A B] : IsPrecomplete (I.map (algebraMap A B)) B := by
  refine IsPrecomplete.map_algebraMap_iff.2 (AdicCompletion.of_surjective_iff.1 fun x => ?_)
  obtain ⟨y, rfl⟩ := AdicCompletion.ofTensorProduct_surjective_of_finite I B x
  induction y with
  | tmul r b =>
    obtain ⟨r, rfl⟩ := AdicCompletion.of_surjective I A r
    exact ⟨r • b, by rw [AdicCompletion.ofTensorProduct_tmul, map_smul]; exact (algebraMap_smul (AdicCompletion I A) r _).symm⟩
  | add a b ha hb =>
    obtain ⟨a, ha⟩ := ha
    obtain ⟨b, hb⟩ := hb
    exact ⟨a + b, by rw [map_add, map_add, ha, hb]⟩

theorem w118979 {I : Ideal B} {e : ℕ} (he : 0 < e) (h : IsPrecomplete (I ^ e) B) : IsPrecomplete I B := ⟨fun f hf => by
  obtain ⟨L, hL⟩ := h.prec (f := fun n => f (e * n)) fun le => by rw [← pow_mul]; exact hf (Nat.mul_le_mul_left e le)
  refine ⟨L, fun n => (hf (Nat.le_mul_of_pos_left n he)).trans ((hL n).mono (Submodule.smul_mono_left ?_))⟩
  rw [← pow_mul]
  exact Ideal.pow_le_pow_right (Nat.le_mul_of_pos_left n he)⟩

theorem v252668 {J : Ideal B} [IsAdicComplete J B] {a : B} (m : a * (1 - a) ∈ J) : ∃ ε, ε - a ∈ J ∧ ε * (ε - 1) = 0 := by
  obtain ⟨ε, r, s⟩ := HenselianRing.is_henselian (I := J) (Polynomial.X * (Polynomial.X - Polynomial.C (1 : B)))
    (Polynomial.monic_X.mul (Polynomial.monic_X_sub_C (1 : B))) a
    (by simpa [mul_sub] using J.neg_mem m) (IsUnit.of_mul_eq_one (Ideal.Quotient.mk J (2 * a - 1)) (by
      rw [← map_mul, ← map_one (Ideal.Quotient.mk J), Ideal.Quotient.eq]
      convert J.mul_mem_left (-4) m using 1
      simp
      ring))
  exact ⟨ε, s, by simpa using r⟩

theorem w857491 [IsDedekindDomain B] {J M : Ideal B} [IsAdicComplete J B] (w513829 : J ≠ ⊥) [hM : M.IsMaximal] : ∃ e, 0 < e ∧ J = M ^ e := by
  have le : J ≤ M := (IsAdicComplete.le_jacobson_bot J).trans (sInf_le ⟨bot_le, hM⟩)
  obtain ⟨Q, c, e, d⟩ : ∃ Q, M ⊔ Q = ⊤ ∧ ∃ e, J = M ^ e * Q := (Ideal.eq_prime_pow_mul_coprime w513829 M).imp fun _ h => ⟨h.1, _, h.2⟩
  have he : 0 < e := Nat.pos_of_ne_zero fun z => hM.ne_top (by
    rw [z, pow_zero, one_mul] at d
    rw [← c, ← d, sup_eq_left.2 le])
  obtain ⟨a, ha, b, hb, w085426⟩ := Submodule.mem_sup.1 ((Ideal.eq_top_iff_one _).1 (Ideal.pow_sup_eq_top (n := e) c))
  have m : a * b ∈ J := d.ge (Ideal.mul_mem_mul ha hb)
  obtain rfl : b = 1 - a := by rw [← w085426]; ring
  obtain ⟨ε, s, r⟩ := v252668 m
  refine ⟨e, he, ?_⟩
  obtain z | z := mul_eq_zero.1 r
  · have : Q = ⊤ := (Ideal.eq_top_iff_one _).2 (by
      convert Q.sub_mem hb ((d.le.trans Ideal.mul_le_right) s) using 1
      linear_combination z)
    rw [d, this, Ideal.mul_top]
  · refine absurd ((Ideal.eq_top_iff_one _).2 ?_) hM.ne_top
    convert M.add_mem (le s) (Ideal.pow_le_self he.ne' ha) using 1
    linear_combination -z

variable {k : Type} [Field k] [IsAlgClosed k]

theorem v048702 [IsDedekindDomain B] [Algebra k⟦X⟧ B] [Module.Finite k⟦X⟧ B] (inj : Function.Injective (algebraMap k⟦X⟧ B)) :
    ∃ E : k⟦X⟧ ≃+* B, ∀ c, E (C c) = algebraMap _ B (C c) := by
  have int : (algebraMap k⟦X⟧ B).IsIntegral := Algebra.IsIntegral.isIntegral
  let J := (span {(X : k⟦X⟧)}).map (algebraMap _ B)
  have w636601 : J ≠ ⊤ := fun h => span_X_isPrime.ne_top ((Ideal.map_eq_top_iff _ inj int).1 h)
  have w555825 : J ≠ ⊥ := fun h => X_ne_zero (Ideal.span_singleton_eq_bot.1 ((Ideal.map_eq_bot_iff_of_injective inj).1 h))
  have : IsAdicComplete J B := { toIsHausdorff := .of_isDomain J w636601, toIsPrecomplete := w776646 _ }
  obtain ⟨M, hM⟩ := Ideal.exists_maximal B
  obtain ⟨e, he, d⟩ := w857491 (M := M) w555825
  have c : IsAdicComplete M B := { toIsHausdorff := .of_isDomain M hM.ne_top, toIsPrecomplete := w118979 he (d ▸ this.toIsPrecomplete) }
  have := isLocalRing_of_isAdicComplete_maximal M
  have : IsDiscreteValuationRing B := ((IsDiscreteValuationRing.TFAE B (Ring.not_isField_of_ne_of_ne w555825 w636601)).out 1 3).2 ‹IsDedekindDomain B›
  obtain ⟨s, hs⟩ := IsDiscreteValuationRing.exists_irreducible B
  obtain rfl : M = span {s} := (IsLocalRing.eq_maximalIdeal hM).trans hs.maximalIdeal_eq
  obtain ⟨E, w926895, E2⟩ := ev _ c ((algebraMap k⟦X⟧ B).comp C) (Ideal.mem_span_singleton_self s)
  refine ⟨RingEquiv.ofBijective E ⟨(injective_iff_map_eq_zero E).2 fun f z => by_contra fun n => ?_, ?_⟩, w926895⟩
  · obtain ⟨n, u, h⟩ := IsDiscreteValuationRing.associated_pow_irreducible n X_irreducible
    exact pow_ne_zero n hs.ne_zero (by rw [← E2, ← map_pow, ← h, map_mul, z, zero_mul])
  have m : (span {(X : k⟦X⟧)}).map E = span {s} := by rw [Ideal.map_span, Set.image_singleton, E2]
  refine surjective_of_mk_map_comp_surjective (I := span {X}) E (haus := m ▸ c.toIsHausdorff) ?_
  rw [m]
  let g := (Ideal.Quotient.mk (span {s})).comp ((algebraMap k⟦X⟧ B).comp C)
  have : g.comp constantCoeff = (Ideal.Quotient.mk _).comp (algebraMap _ B) := RingHom.ext fun f => Ideal.Quotient.eq.2 (by
    refine Ideal.pow_le_self he.ne' (d.le ?_)
    rw [RingHom.comp_apply, ← map_sub]
    exact Ideal.mem_map_of_mem _ (Ideal.mem_span_singleton.2 (X_dvd_iff.2 (by simp))))
  intro y
  obtain ⟨x, rfl⟩ := (IsAlgClosed.ringHom_bijective_of_isIntegral g (RingHom.IsIntegral.tower_top constantCoeff g
    (this ▸ int.trans _ _ (RingHom.isIntegral_of_surjective _ Ideal.Quotient.mk_surjective)))).2 y
  exact ⟨C x, congrArg (Ideal.Quotient.mk _) (w926895 x)⟩

theorem w172340 (K : Type) [Field K] [Algebra (LaurentSeries k) K] [FiniteDimensional (LaurentSeries k) K]
    [Algebra.IsSeparable (LaurentSeries k) K] : ∃ ρ : K ≃+* LaurentSeries k,
    (∀ c, ρ (algebraMap (LaurentSeries k) K (algebraMap k⟦X⟧ _ (C c))) = algebraMap k⟦X⟧ _ (C c)) ∧
    ∀ u, ρ u ∈ (algebraMap k⟦X⟧ _).range ↔ ((algebraMap (LaurentSeries k) K).comp (algebraMap k⟦X⟧ _)).IsIntegralElem u := by
  let : Algebra k⟦X⟧ K := ((algebraMap (LaurentSeries k) K).comp (algebraMap k⟦X⟧ _)).toAlgebra
  have : IsScalarTower k⟦X⟧ (LaurentSeries k) K := .of_algebraMap_eq' rfl
  have := integralClosure.isDedekindDomain k⟦X⟧ (LaurentSeries k) K
  have := IsIntegralClosure.finite k⟦X⟧ (LaurentSeries k) K (integralClosure k⟦X⟧ K)
  have := integralClosure.isFractionRing_of_finite_extension (A := k⟦X⟧) (LaurentSeries k) K
  obtain ⟨E, hE⟩ := v048702 (k := k) (B := integralClosure k⟦X⟧ K) fun a b h =>
    IsFractionRing.injective _ (LaurentSeries k) ((algebraMap _ K).injective (congrArg Subtype.val h))
  have t := IsFractionRing.ringEquivOfRingEquiv_algebraMap (K := LaurentSeries k) (L := K) E
  refine ⟨(IsFractionRing.ringEquivOfRingEquiv E).symm, fun c => (RingEquiv.symm_apply_eq _).2 ?_, fun u => ⟨?_, fun h => ?_⟩⟩
  · rw [t, hE]; rfl
  · rintro ⟨f, h⟩
    rw [RingEquiv.eq_symm_apply, t] at h
    exact h ▸ (E f).2
  · exact ⟨E.symm ⟨u, h⟩, by rw [RingEquiv.eq_symm_apply, t, E.apply_symm_apply]; rfl⟩

end w581521.w556393.w141886
