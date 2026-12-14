import P.M71681

noncomputable section

namespace w439130.w611278.w732448

open Function

section w339383

variable {k : Type} [Field k]

theorem w644793 : v910903 k ∈ v942309 (v910903 k) :=
  (mem_integralClosure_iff _ _).2 (isIntegral_algebraMap (R := Algebra.adjoin k {v910903 k})
    (x := ⟨v910903 k, Algebra.self_mem_adjoin_singleton k _⟩))

theorem w118845 {c : v251379 k} (hc : IsAlgebraic k c) :
    c ∈ v942309 (v910903 k) :=
  (mem_integralClosure_iff _ _).2 (hc.isIntegral.tower_top (A := Algebra.adjoin k {v910903 k}))

theorem w322999 :
    algebraMap (Polynomial k) (v251379 k) = (Polynomial.aeval (v910903 k)).toRingHom := by
  refine Polynomial.ringHom_ext (fun c => ?_) ?_
  · rw [IsScalarTower.algebraMap_apply (Polynomial k) (RatFunc k) (v251379 k), RatFunc.algebraMap_C,
      ← RatFunc.algebraMap_eq_C, ← IsScalarTower.algebraMap_apply]
    simp
  · simp [v910903, IsScalarTower.algebraMap_apply (Polynomial k) (RatFunc k) (v251379 k),
      RatFunc.algebraMap_X]

theorem w933629 (x : v942309 (v910903 k)) (f : Polynomial k) :
    ((Polynomial.aeval x f : v942309 (v910903 k)) : v251379 k) =
      Polynomial.aeval (x : v251379 k) f := by
  simpa using (Polynomial.aeval_algHom_apply
    (IsScalarTower.toAlgHom k (v942309 (v910903 k)) (v251379 k)) x f).symm

theorem w930322 {y : v251379 k} (hy : y ∈ v942309 (v910903 k)) :
    IsIntegral (Polynomial k) y := by
  obtain ⟨p, w527694, hp⟩ := (mem_integralClosure_iff _ _).1 hy
  let ψ : Polynomial k →ₐ[k] Algebra.adjoin k {v910903 k} :=
    Polynomial.aeval ⟨v910903 k, Algebra.self_mem_adjoin_singleton k _⟩
  have hψ : Surjective ψ := by
    rintro ⟨r, hr⟩
    rw [Algebra.adjoin_singleton_eq_range_aeval] at hr
    obtain ⟨h, rfl⟩ := hr
    exact ⟨h, Subtype.ext (by simp [ψ, Polynomial.aeval_subalgebra_coe])⟩
  obtain ⟨q, hq, -, hqm⟩ := Polynomial.lifts_and_natDegree_eq_and_monic
    ((Polynomial.mem_lifts p).2 (Polynomial.map_surjective ψ.toRingHom hψ p)) w527694
  refine ⟨q, hqm, ?_⟩
  have hcomp : algebraMap (Polynomial k) (v251379 k) =
      (algebraMap (Algebra.adjoin k {v910903 k}) (v251379 k)).comp ψ.toRingHom := by
    rw [w322999]
    refine Polynomial.ringHom_ext (fun c => ?_) ?_ <;> simp [ψ]
  rw [hcomp, ← Polynomial.eval₂_map, hq]
  exact hp

theorem w237510 (τ : v251379 k →+* v251379 k)
    (hk : ∀ c : k, τ (algebraMap k _ c) = algebraMap k _ c) (ht : τ (v910903 k) = v910903 k) :
    ∀ x ∈ v942309 (v910903 k), τ x ∈ v942309 (v910903 k) := by
  have hR : ∀ r ∈ Algebra.adjoin k {v910903 k}, τ r = r := by
    intro r hr
    induction hr using Algebra.adjoin_induction with
    | mem x hx => rw [Set.mem_singleton_iff.1 hx]; exact ht
    | algebraMap c => exact hk c
    | add x y _ _ hx hy => rw [map_add, hx, hy]
    | mul x y _ _ hx hy => rw [map_mul, hx, hy]
  intro x hx
  obtain ⟨p, w527694, hp⟩ := (mem_integralClosure_iff _ _).1 hx
  refine (mem_integralClosure_iff _ _).2 ⟨p, w527694, ?_⟩
  have hc : τ.comp (algebraMap (Algebra.adjoin k {v910903 k}) (v251379 k)) = algebraMap _ _ := by
    ext r; exact hR r.1 r.2
  rw [← hc, ← Polynomial.hom_eval₂, hp, map_zero]

theorem w946598 {P : Ideal (v942309 (v910903 k))} (hP : P ≠ ⊤)
    {z : v942309 (v910903 k)} (hz : IsAlgebraic k (z : v251379 k)) (w138866 : z ∈ P) : z = 0 := by
  by_contra h
  have w333658 : (z : v251379 k) ≠ 0 := fun h' => h (Subtype.ext h')
  have hinv := w118845 hz.inv
  exact hP (Ideal.eq_top_of_isUnit_mem P w138866
    (IsUnit.of_mul_eq_one (a := z) ⟨_, hinv⟩ (Subtype.ext (mul_inv_cancel₀ w333658))))

theorem w011783 [Fintype k] {R : Type} [CommRing R] [Algebra k R] (n : ℕ)
    (x : R) : ((FiniteField.frobeniusAlgHom k R).toRingHom ^ n) x = x ^ (Fintype.card k ^ n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [RingHom.coe_pow] at ih ⊢
    rw [Function.iterate_succ_apply', ih]
    simp [← pow_mul, pow_succ]

end w339383

section w331753

variable {k : Type} [Field k]

theorem w830168 (k : Type) [Field k] (N : ℕ) :
    ∃ f : Fin N → Polynomial k, Injective f ∧
      ∀ i, ∃ b : v251379 k, IsIntegral k b ∧ f i = minpoly k b := by
  let A : Set (v251379 k) := {b | IsIntegral k b}
  let M : Set (Polynomial k) := (fun b => minpoly k b) '' A
  have hA : A.Infinite := by
    have : IsAlgClosed (algebraicClosure k (v251379 k)) :=
      (inferInstance : IsAlgClosure k (algebraicClosure k (v251379 k))).isAlgClosed
    have hsub : Set.range (fun x : algebraicClosure k (v251379 k) => (x : v251379 k)) ⊆ A := by
      rintro _ ⟨x, rfl⟩
      exact (mem_algebraicClosure_iff.1 x.2).isIntegral
    exact Set.Infinite.mono hsub (Set.infinite_range_of_injective Subtype.val_injective)
  have hM : M.Infinite := by
    intro hfin
    apply hA
    refine (hfin.biUnion fun f _ => f.rootSet_finite (v251379 k)).subset ?_
    intro b hb
    simp only [Set.mem_iUnion]
    refine ⟨minpoly k b, ⟨b, hb, rfl⟩, ?_⟩
    rw [Polynomial.mem_rootSet]
    exact ⟨minpoly.ne_zero hb, minpoly.aeval k b⟩
  let e := hM.natEmbedding
  refine ⟨fun i => (e i.val).1, fun i j h => Fin.ext (e.injective (Subtype.ext h)), fun i => ?_⟩
  obtain ⟨b, hb, hbe⟩ := (e i.val).2
  exact ⟨b, hb, hbe.symm⟩

theorem w055830 {f : Polynomial k} (hf : 0 < f.natDegree) :
    ∃ P : Ideal (v942309 (v910903 k)), P.IsMaximal ∧
      Polynomial.aeval (⟨v910903 k, w644793⟩ : v942309 (v910903 k)) f ∈ P := by
  let w669257 := Algebra.adjoin k {v910903 k}
  let t0 : w669257 := ⟨v910903 k, Algebra.self_mem_adjoin_singleton k _⟩
  have w592256 : Transcendental k (v910903 k) := by
    unfold v910903
    rw [transcendental_algebraMap_iff (algebraMap (RatFunc k) (v251379 k)).injective]
    exact RatFunc.transcendental_X
  have w247376 : ¬ IsUnit (Polynomial.aeval t0 f) := by
    rintro ⟨u, hu⟩
    obtain ⟨h, hh⟩ : ∃ h : Polynomial k, Polynomial.aeval (v910903 k) h = ((u⁻¹ : w669257ˣ) : w669257) := by
      have := ((u⁻¹ : w669257ˣ) : w669257).2
      change _ ∈ Algebra.adjoin k {v910903 k} at this
      rw [Algebra.adjoin_singleton_eq_range_aeval] at this
      obtain ⟨h, hh⟩ := this
      exact ⟨h, hh⟩
    have h1 : Polynomial.aeval (v910903 k) (f * h - 1) = 0 := by
      have hmul : ((u : w669257) * ((u⁻¹ : w669257ˣ) : w669257)) = 1 := u.mul_inv
      rw [hu] at hmul
      have hc := congrArg Subtype.val hmul
      rw [map_sub, map_mul, map_one, hh, ← sub_eq_zero.2 hc]
      simp [t0, w669257, Polynomial.aeval_subalgebra_coe]
    have h2 : f * h - 1 = 0 := by
      by_contra w713276
      exact w592256 ⟨_, w713276, h1⟩
    have h3 : IsUnit f := IsUnit.of_mul_eq_one h (sub_eq_zero.1 h2)
    have := Polynomial.natDegree_eq_zero_of_isUnit h3
    omega
  obtain ⟨P0, hP0, w942735⟩ := Ideal.exists_le_maximal (Ideal.span {Polynomial.aeval t0 f})
    (by rwa [Ne, Ideal.span_singleton_eq_top])
  obtain ⟨Q, hQ, hQP⟩ := Ideal.exists_ideal_over_maximal_of_isIntegral
    (S := v942309 (v910903 k)) P0 (by
      intro x hx
      have hx0 : x = 0 := Subtype.ext (by
        have := congrArg Subtype.val ((RingHom.mem_ker).1 hx)
        exact this)
      rw [hx0]; exact P0.zero_mem)
  refine ⟨Q, hQ, ?_⟩
  have hmem : Polynomial.aeval t0 f ∈ Q.under w669257 := hQP ▸ w942735 (Ideal.subset_span rfl)
  have heq : algebraMap w669257 (v942309 (v910903 k)) (Polynomial.aeval t0 f) =
      Polynomial.aeval (⟨v910903 k, w644793⟩ : v942309 (v910903 k)) f := by
    apply Subtype.ext
    rw [w933629]
    simp [t0, w669257, Polynomial.aeval_subalgebra_coe]
  rw [← heq]
  exact hmem

theorem w168987 (E : IntermediateField (RatFunc k) (v251379 k))
    [FiniteDimensional (RatFunc k) E] {y : v251379 k} (w716559 : y ∈ E)
    (hyi : IsIntegral (Polynomial k) y) :
    (minpoly (Polynomial k) y).natDegree ≤ Module.finrank (RatFunc k) E := by
  have h1 := minpoly.isIntegrallyClosed_eq_field_fractions' (RatFunc k) hyi
  have h2 : (minpoly (RatFunc k) y).natDegree ≤ Module.finrank (RatFunc k) E := by
    rw [← IntermediateField.minpoly_eq (⟨y, w716559⟩ : E)]
    exact minpoly.natDegree_le _
  rwa [h1, Polynomial.natDegree_map_eq_of_injective
    (IsFractionRing.injective (Polynomial k) (RatFunc k))] at h2

end w331753

section w147441

variable {k : Type} [Field k]

theorem w877914 (y : v942309 (v910903 k)) (g : Polynomial (Polynomial k))
    (hg : Polynomial.aeval (y : v251379 k) g = 0) :
    g.eval₂ (Polynomial.aeval (⟨v910903 k, w644793⟩ : v942309 (v910903 k))).toRingHom y
      = 0 := by
  apply Subtype.ext
  have hc : (algebraMap (v942309 (v910903 k)) (v251379 k)).comp
      (Polynomial.aeval (⟨v910903 k, w644793⟩ : v942309 (v910903 k))).toRingHom =
      algebraMap (Polynomial k) (v251379 k) := by
    rw [w322999]
    refine Polynomial.ringHom_ext (fun c => ?_) ?_
    · simp only [RingHom.coe_comp, comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
        Polynomial.aeval_C]
      rfl
    · simp only [RingHom.coe_comp, comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
        Polynomial.aeval_X]
      rfl
  have := Polynomial.hom_eval₂ g
    (Polynomial.aeval (⟨v910903 k, w644793⟩ : v942309 (v910903 k))).toRingHom
    (algebraMap (v942309 (v910903 k)) (v251379 k)) y
  rw [hc] at this
  exact this.trans hg

theorem w707622 [Fintype k] {F : Type} [Field F] [Algebra k F]
    (f : Polynomial k) (w029106 : f ≠ 0) (A D : ℕ) (hfA : f.natDegree ≤ A) (b z : F)
    (hb : Polynomial.aeval b f = 0) (g : Polynomial (Polynomial k)) (hgm : g.Monic)
    (w003901 : g.natDegree ≤ D) (hz : g.eval₂ (Polynomial.aeval b).toRingHom z = 0) :
    z ^ (Fintype.card k ^ (A * D).factorial) = z := by
  classical
  have w521748 : IsIntegral k b := (show IsAlgebraic k b from ⟨f, w029106, hb⟩).isIntegral
  let w459039 := IntermediateField.adjoin k {b}
  have : FiniteDimensional k w459039 := IntermediateField.adjoin.finiteDimensional w521748
  have : Finite w459039 := Module.finite_of_finite k
  let _ : Fintype w459039 := Fintype.ofFinite _
  have w110546 : Fintype.card w459039 = Fintype.card k ^ Module.finrank k w459039 := Module.card_eq_pow_finrank
  have w854712 : Module.finrank k w459039 ≤ A := by
    rw [IntermediateField.adjoin.finrank w521748]
    exact (Polynomial.natDegree_le_of_dvd (minpoly.dvd k b hb) w029106).trans hfA
  have w786167 : 0 < Module.finrank k w459039 := Module.finrank_pos
  let w747348 : w459039 := ⟨b, IntermediateField.mem_adjoin_simple_self k b⟩
  let G := g.map (Polynomial.aeval w747348).toRingHom
  have w723505 : G.Monic := hgm.map _
  have w944467 : G.natDegree ≤ D := by
    rw [hgm.natDegree_map]; exact w003901
  have hG : Polynomial.aeval z G = 0 := by
    have hc1 : (algebraMap (↥w459039) F).comp (Polynomial.aeval w747348).toRingHom =
        (Polynomial.aeval (R := k) b).toRingHom := by
      refine Polynomial.ringHom_ext (fun c => ?_) ?_
      · simp only [RingHom.coe_comp, comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
          Polynomial.aeval_C]
        rfl
      · simp only [RingHom.coe_comp, comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
          Polynomial.aeval_X]
        rfl
    rw [Polynomial.aeval_def, Polynomial.eval₂_map, hc1, hz]
  have hzi : IsIntegral w459039 z := ⟨G, w723505, hG⟩
  let w367924 := IntermediateField.adjoin w459039 {z}
  have : FiniteDimensional w459039 w367924 := IntermediateField.adjoin.finiteDimensional hzi
  have : Finite w367924 := Module.finite_of_finite w459039
  let _ : Fintype w367924 := Fintype.ofFinite _
  have w469865 : Fintype.card w367924 = Fintype.card w459039 ^ Module.finrank w459039 w367924 :=
    Module.card_eq_pow_finrank
  have w269182 : Module.finrank w459039 w367924 ≤ D := by
    rw [IntermediateField.adjoin.finrank hzi]
    exact (Polynomial.natDegree_le_of_dvd (minpoly.dvd w459039 _ hG) w723505.ne_zero).trans w944467
  have w211935 : 0 < Module.finrank w459039 w367924 := Module.finrank_pos
  obtain ⟨j, hj⟩ : Module.finrank k w459039 * Module.finrank w459039 w367924 ∣ (A * D).factorial :=
    Nat.dvd_factorial (Nat.mul_pos w786167 w211935) (Nat.mul_le_mul w854712 w269182)
  have key := FiniteField.pow_card_pow j
    (⟨z, IntermediateField.mem_adjoin_simple_self w459039 _⟩ : w367924)
  rw [w469865, w110546, ← pow_mul, ← pow_mul, ← mul_assoc, ← hj] at key
  exact congrArg Subtype.val key

theorem w354216 [Fintype k] (P : Ideal (v942309 (v910903 k))) [P.IsMaximal]
    (f : Polynomial k) (w029106 : f ≠ 0) (A D : ℕ) (hfA : f.natDegree ≤ A)
    (hfP : Polynomial.aeval (⟨v910903 k, w644793⟩ : v942309 (v910903 k)) f ∈ P)
    (y : v942309 (v910903 k)) (hyi : IsIntegral (Polynomial k) (y : v251379 k))
    (w492350 : (minpoly (Polynomial k) (y : v251379 k)).natDegree ≤ D) :
    y ^ (Fintype.card k ^ (A * D).factorial) - y ∈ P := by
  let _ : Field (v942309 (v910903 k) ⧸ P) := Ideal.Quotient.field P
  let w014643 : v942309 (v910903 k) := ⟨v910903 k, w644793⟩
  let π := Ideal.Quotient.mkₐ k P
  have hb : Polynomial.aeval (π w014643) f = 0 := by
    rw [Polynomial.aeval_algHom_apply, Ideal.Quotient.mkₐ_eq_mk,
      Ideal.Quotient.eq_zero_iff_mem.2 hfP]
  have hgm : (minpoly (Polynomial k) (y : v251379 k)).Monic := minpoly.monic hyi
  have hz : (minpoly (Polynomial k) (y : v251379 k)).eval₂ (Polynomial.aeval (π w014643)).toRingHom
      (π y) = 0 := by
    have hc1 : (Polynomial.aeval (R := k) (π w014643)).toRingHom =
        π.toRingHom.comp (Polynomial.aeval (R := k) w014643).toRingHom := by
      refine Polynomial.ringHom_ext (fun c => ?_) ?_
      · simp only [RingHom.coe_comp, comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
          Polynomial.aeval_C, AlgHom.commutes]
      · simp only [RingHom.coe_comp, comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
          Polynomial.aeval_X]
    rw [hc1]
    refine (Polynomial.hom_eval₂ (minpoly (Polynomial k) (y : v251379 k))
      (Polynomial.aeval (R := k) w014643).toRingHom π.toRingHom y).symm.trans ?_
    rw [w877914 y _ (minpoly.aeval _ _), map_zero]
  have key := w707622 f w029106 A D hfA (π w014643) (π y) hb _ hgm w492350 hz
  rw [← Ideal.Quotient.eq]
  simpa [π, map_pow] using key

theorem w034311 (P : Ideal (v942309 (v910903 k))) [hP : P.IsPrime]
    (O : ValuationSubring (v251379 k))
    (hO : ∀ x, x ∈ O ↔ ∃ a b : v942309 (v910903 k), b ∉ P ∧ x * b = a)
    (hN : ∀ x : v942309 (v910903 k), x.1 ∈ O.nonunits ↔ x ∈ P)
    (φ : v251379 k →+* v251379 k) (Q : ℕ)
    (w511682 : ∀ x ∈ v942309 (v910903 k), φ x ∈ v942309 (v910903 k))
    (hφ : ∀ x : v942309 (v910903 k), (⟨φ x, w511682 x x.2⟩ : v942309 (v910903 k)) - x ^ Q ∈ P) :
    v154270 O φ (· ^ Q) := by
  intro x hx
  obtain ⟨a, b, hb, hab⟩ := (hO x).1 hx
  let w535676 : v942309 (v910903 k) := ⟨φ a, w511682 a a.2⟩
  let w914706 : v942309 (v910903 k) := ⟨φ b, w511682 b b.2⟩
  have w959584 : b ^ Q ∉ P := fun h => hb (hP.mem_of_pow_mem Q h)
  have w316684 : w914706 ∉ P := by
    intro h
    apply w959584
    have : b ^ Q = w914706 - (w914706 - b ^ Q) := by ring
    rw [this]
    exact P.sub_mem h (hφ b)
  have w827762 : φ x * φ b = φ a := by rw [← map_mul, hab]
  have w281227 : φ x ∈ O := (hO _).2 ⟨w535676, w914706, w316684, w827762⟩
  refine ⟨w281227, O.pow_mem hx Q, ?_⟩
  let B : v942309 (v910903 k) := w914706 * b ^ Q
  have hB : B ∉ P := by
    intro h
    rcases hP.mem_or_mem h with h | h
    · exact w316684 h
    · exact w959584 h
  let n : v942309 (v910903 k) := w535676 * b ^ Q - a ^ Q * w914706
  have hn : n ∈ P := by
    have : n = (w535676 - a ^ Q) * b ^ Q - a ^ Q * (w914706 - b ^ Q) := by ring
    rw [this]
    exact P.sub_mem (P.mul_mem_right _ (hφ a)) (P.mul_mem_left _ (hφ b))
  have hab' : x ^ Q * (b : v251379 k) ^ Q = (a : v251379 k) ^ Q := by rw [← mul_pow, hab]
  have w728137 : (φ x - x ^ Q) * (B : v251379 k) = (n : v251379 k) := by
    simp only [B, n, w535676, w914706, Subalgebra.coe_mul, Subalgebra.coe_sub, Subalgebra.coe_pow]
    linear_combination ((b : v251379 k) ^ Q) * w827762 - (φ b) * hab'
  have w868228 : (B : v251379 k) ∈ O :=
    (hO _).2 ⟨B, 1, fun h => hP.ne_top ((Ideal.eq_top_iff_one _).2 h),
    by simp⟩
  have hv1 : O.valuation (B : v251379 k) = 1 := by
    have h1 := (O.valuation_le_one_iff _).2 w868228
    have h2 : ¬ O.valuation (B : v251379 k) < 1 := fun h => hB ((hN B).1
      ((O.mem_nonunits_iff).2 h))
    exact le_antisymm h1 (not_lt.1 h2)
  have w865778 : O.valuation (n : v251379 k) < 1 := (O.mem_nonunits_iff).1 ((hN n).2 hn)
  rw [O.mem_nonunits_iff]
  rw [← w728137, map_mul, hv1, mul_one] at w865778
  exact w865778

end w147441

section w457673

variable {k : Type} [Field k]

theorem w532883 [Fintype k] (hconj : v935882) (s : Set (v251379 k))
    (E : IntermediateField (RatFunc k) (v251379 k)) [FiniteDimensional (RatFunc k) E]
    (w036893 : insert (v910903 k) s ⊆ E) (P : Ideal (v942309 (v910903 k))) [P.IsMaximal]
    (f : Polynomial k) (w029106 : f ≠ 0) (A : ℕ) (hfA : f.natDegree ≤ A)
    (hfP : Polynomial.aeval (⟨v910903 k, w644793⟩ : v942309 (v910903 k)) f ∈ P) :
    ∃ φ : v251379 k ≃ₐ[k] v251379 k, (∀ x ∈ insert (v910903 k) s, φ x = x) ∧
      ∃ hS : ∀ x ∈ v942309 (v910903 k), φ x ∈ v942309 (v910903 k),
        ∀ x : v942309 (v910903 k), (⟨φ x, hS x x.2⟩ : v942309 (v910903 k)) -
          x ^ (Fintype.card k ^ (A * Module.finrank (RatFunc k) E).factorial) ∈ P := by
  classical
  obtain ⟨p, hchar⟩ := CharP.exists k
  have hp : p.Prime := CharP.char_is_prime k p
  have : ExpChar k p := ExpChar.prime hp
  let D := Module.finrank (RatFunc k) E
  let Q := Fintype.card k ^ (A * D).factorial
  let L := perfectClosure E (v251379 k)
  have : ExpChar E p := expChar_of_injective_ringHom (algebraMap k E).injective p
  have : Algebra.IsAlgebraic E (v251379 k) := Algebra.IsAlgebraic.tower_top (K := RatFunc k) E
  have : Algebra.IsAlgebraic L (v251379 k) := Algebra.IsAlgebraic.tower_top (K := E) L
  have : IsAlgClosure L (v251379 k) := ⟨inferInstance, inferInstance⟩
  have : IsGalois L (v251379 k) := ⟨⟩
  let S := v942309 (v910903 k)
  let _ : Field (S ⧸ P) := Ideal.Quotient.field P
  have : ExpChar (S ⧸ P) p := expChar_of_injective_ringHom (algebraMap k (S ⧸ P)).injective p
  have hfix : ∀ z ∈ E, ∀ σ : v251379 k ≃ₐ[L] v251379 k, σ z = z := by
    intro z hz σ
    have w811480 : z ∈ L := by
      simpa using IntermediateField.algebraMap_mem L (⟨z, hz⟩ : E)
    exact σ.commutes (⟨z, w811480⟩ : L)
  have w029414 : ∀ c : k, algebraMap k (v251379 k) c ∈ E := fun c => by
    rw [IsScalarTower.algebraMap_apply k (RatFunc k) (v251379 k)]
    exact E.algebraMap_mem _
  have w021880 : v910903 k ∈ E := w036893 (Set.mem_insert _ _)
  have hstab : ∀ σ : v251379 k ≃ₐ[L] v251379 k, ∀ x ∈ S.toSubring, σ x ∈ S.toSubring :=
    fun σ x hx => w237510 (σ : v251379 k →+* v251379 k)
      (fun c => hfix _ (w029414 c) σ) (hfix _ w021880 σ) x hx
  let j : S.toSubring →+* S := S.toSubring.subtype.codRestrict S (fun x => x.2)
  let fr : S →+* S := (FiniteField.frobeniusAlgHom k S).toRingHom ^ (A * D).factorial
  have hfr : ∀ x : S, fr x = x ^ Q := w011783 _
  let e : S.toSubring →+* S ⧸ P := (Ideal.Quotient.mk P).comp j
  let e' : S.toSubring →+* S ⧸ P := (Ideal.Quotient.mk P).comp (fr.comp j)
  have w763468 : ∀ (x : S.toSubring) (c : L), (x : v251379 k) = algebraMap L (v251379 k) c →
      e x = e' x := by
    intro x c hxc
    obtain ⟨n, w, hw⟩ := (mem_perfectClosure_iff_pow_mem p).1 c.2
    let y : S := (j x) ^ (p ^ n)
    have w716559 : (y : v251379 k) ∈ E := by
      have hy : (y : v251379 k) = (c : v251379 k) ^ p ^ n := by
        rw [Subalgebra.coe_pow]
        exact congrArg (fun z => z ^ p ^ n) hxc
      rw [hy, ← hw]
      exact w.2
    have hyi := w930322 y.2
    have hres := w354216 P f w029106 A D hfA hfP y hyi
      (w168987 E w716559 hyi)
    have h1 : (Ideal.Quotient.mk P (j x) ^ Q) ^ p ^ n = (Ideal.Quotient.mk P (j x)) ^ p ^ n := by
      rw [pow_right_comm, ← map_pow, ← map_pow]
      exact Ideal.Quotient.eq.2 hres
    have h2 : Ideal.Quotient.mk P (j x) ^ Q = Ideal.Quotient.mk P (j x) :=
      iterateFrobenius_inj (S ⧸ P) p n
        (by rw [iterateFrobenius_def, iterateFrobenius_def]; exact h1)
    simp only [e, e', RingHom.coe_comp, comp_apply, hfr, map_pow]
    exact h2.symm
  obtain ⟨σ, hσ⟩ := hconj L (v251379 k) (S ⧸ P) S.toSubring hstab e e' w763468
  refine ⟨AlgEquiv.ofRingEquiv (f := σ.toRingEquiv) (fun c => hfix _ (w029414 c) σ), ?_,
    fun x hx => hstab σ x hx, ?_⟩
  · intro x hx
    exact hfix x (w036893 hx) σ
  · intro x
    have h := hσ ⟨x.1, x.2⟩
    simp only [e, e', RingHom.coe_comp, comp_apply, hfr] at h
    rw [← Ideal.Quotient.eq]
    exact h.symm

end w457673

theorem w910527 : w165298 := by
  intro hconj hloc k _ _ s N hs
  classical
  let E := IntermediateField.adjoin (RatFunc k) (insert (v910903 k) s)
  have : Finite (insert (v910903 k) s : Set (v251379 k)) := (hs.insert _).to_subtype
  have : FiniteDimensional (RatFunc k) E :=
    IntermediateField.finiteDimensional_adjoin (fun x _ => Algebra.IsIntegral.isIntegral x)
  obtain ⟨f, hfinj, hfb⟩ := w830168 k N
  choose b w521748 w101730 using hfb
  let A := Finset.univ.sup (fun i => (f i).natDegree)
  have hfA : ∀ i, (f i).natDegree ≤ A := fun i =>
    Finset.le_sup (f := fun i => (f i).natDegree) (Finset.mem_univ i)
  have w029106 : ∀ i, f i ≠ 0 := fun i => by rw [w101730 i]; exact minpoly.ne_zero (w521748 i)
  have w547617 : ∀ i, 0 < (f i).natDegree := fun i => by
    rw [w101730 i]; exact minpoly.natDegree_pos (w521748 i)
  choose P w044968 hfP using fun i => w055830 (w547617 i)
  have hL := fun i => hloc k (v910903 k) (P i) (Or.inl rfl) (w044968 i)
  choose c hc using fun i => (hL i).1 ⟨v910903 k, w644793⟩
  choose O hO hN using fun i => (hL i).2
  have w036893 : insert (v910903 k) s ⊆ E := IntermediateField.subset_adjoin _ _
  have hfr := fun i => @w532883 k _ _ hconj s E _ w036893 (P i) (w044968 i) (f i)
    (w029106 i) A (hfA i) (hfP i)
  choose φ w701573 w511682 hφ using hfr
  have w432456 : ∀ i, Polynomial.aeval (c i : v251379 k) (f i) = 0 := by
    intro i
    let w014643 : v942309 (v910903 k) := ⟨v910903 k, w644793⟩
    have w141082 : Polynomial.aeval (c i) (f i) ∈ P i := by
      obtain ⟨r, hr⟩ := Polynomial.sub_dvd_eval_sub (c i) w014643
        ((f i).map (algebraMap k (v942309 (v910903 k))))
      rw [Polynomial.eval_map_algebraMap, Polynomial.eval_map_algebraMap] at hr
      have hsplit : Polynomial.aeval (c i) (f i) =
          (Polynomial.aeval (c i) (f i) - Polynomial.aeval w014643 (f i)) +
            Polynomial.aeval w014643 (f i) := by
        ring
      rw [hsplit, hr]
      refine (P i).add_mem ((P i).mul_mem_right r ?_) (hfP i)
      have := (P i).neg_mem (hc i).2
      rwa [neg_sub] at this
    have halg : IsAlgebraic k ((Polynomial.aeval (c i) (f i) : v942309 (v910903 k)) : v251379 k) := by
      rw [w933629]
      exact ((mem_integralClosure_iff _ _).1 (adjoin_le_integralClosure (hc i).1.isIntegral
        (Polynomial.aeval_mem_adjoin_singleton k _))).isAlgebraic
    have h0 := w946598 (w044968 i).ne_top halg w141082
    have := congrArg Subtype.val h0
    rwa [w933629] at this
  have w159613 : ∀ i, f i = minpoly k (c i : v251379 k) := fun i =>
    minpoly.eq_of_irreducible_of_monic (by rw [w101730 i]; exact minpoly.irreducible (w521748 i))
      (w432456 i) (by rw [w101730 i]; exact minpoly.monic (w521748 i))
  refine ⟨(A * Module.finrank (RatFunc k) E).factorial, fun i => (c i : v251379 k), O, φ,
    Nat.factorial_pos _, ?_, fun i => ⟨(hc i).1, ?_, ?_, w701573 i, ?_⟩⟩
  · intro i j hij
    apply hfinj
    rw [w159613 i, w159613 j]
    simp only at hij
    rw [hij]
  · intro y hy
    exact (hO i y).2 ⟨⟨y, hy⟩, 1, fun h => (w044968 i).ne_top ((Ideal.eq_top_iff_one _).2 h),
      by simp⟩
  · exact (hN i (⟨v910903 k, w644793⟩ - c i)).2 (hc i).2
  · exact w034311 (P i) (O i) (hO i) (hN i) (φ i : v251379 k →+* v251379 k) _
      (w511682 i) (hφ i)

end w439130.w611278.w732448
