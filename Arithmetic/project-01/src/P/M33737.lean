import Mathlib
set_option autoImplicit false

namespace w803620.w723555
open Matrix
theorem v709014 {A κ : Type} [CommRing A] [IsDomain A] [CharZero A] [CommRing κ] (φ : A →+* κ) (inj : Function.Injective φ) (x : κ) (n : ℕ) :
    ∀ P : Polynomial A, P.natDegree = n → P ≠ 0 → P.eval₂ φ x = 0 → ∃ Q : Polynomial A, Q.eval₂ φ x = 0 ∧ Q.derivative.eval₂ φ x ≠ 0 := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro P e P0 h
    by_cases q : P.derivative.eval₂ φ x = 0
    · have d0 : P.natDegree ≠ 0 := fun z => P0 (by
        rw [Polynomial.eq_C_of_natDegree_eq_zero z] at h ⊢
        rw [Polynomial.eval₂_C] at h
        rw [inj (h.trans (map_zero φ).symm), map_zero])
      exact ih _ (e ▸ Polynomial.natDegree_derivative_lt d0) _ rfl (fun z => d0 (Polynomial.derivative_eq_zero.1 z)) q
    · exact ⟨P, h, q⟩
section
variable {k K σ : Type} [Field k] [Field K] [Algebra k K]
theorem v113546 {A : Type} [CommRing A] (δ : Derivation k K K) (f : A →+* K) (h : ∀ c, δ (f c) = 0) (u : K) (Q : Polynomial A) :
    δ (Q.eval₂ f u) = Q.derivative.eval₂ f u * δ u := by
  induction Q using Polynomial.induction_on' with
  | add p q a b => rw [Polynomial.eval₂_add, map_add, map_add, Polynomial.eval₂_add, a, b, add_mul]
  | monomial n c =>
    rw [Polynomial.derivative_monomial, Polynomial.eval₂_monomial, Polynomial.eval₂_monomial, δ.leibniz, δ.leibniz_pow, h]
    simp only [smul_eq_mul, nsmul_eq_mul, map_mul, map_natCast]
    ring
theorem v407508 {ι : Type} (δ : Derivation k K K) (w : ι → K) (h : ∀ i, δ (w i) = 0) (c : MvPolynomial ι k) : δ (MvPolynomial.aeval w c) = 0 := by
  induction c using MvPolynomial.induction_on <;> simp [*]
variable [Fintype σ]
theorem w107538 {ι : Type} [Fintype ι] (D : σ → Derivation k K K) (x : ι → K) (lt : Fintype.card ι < Fintype.card σ) :
    ∃ (δ : Derivation k K K) (c : σ → K) (i : σ), c i ≠ 0 ∧ (∀ y, δ y = ∑ a, c a * D a y) ∧ ∀ o, δ (x o) = 0 := by
  obtain ⟨c, h, i, hi⟩ := Fintype.not_linearIndependent_iff.1 fun l : LinearIndependent K fun a o => D a (x o) =>
    lt.not_ge (l.fintype_card_le_finrank.trans_eq (Module.finrank_fintype_fun_eq_card K))
  have e : ∀ (s : Finset σ) y, (∑ a ∈ s, c a • D a) y = ∑ a ∈ s, c a * D a y := fun s y => by
    induction s using Finset.cons_induction with
    | empty => rfl
    | cons a s m ih => rw [Finset.sum_cons, Finset.sum_cons, ← ih]; rfl
  exact ⟨_, c, i, hi, e _, fun o => by simpa [e] using congrFun h o⟩
theorem v832321 [DecidableEq σ] (O : ValuationSubring K) (z : σ → K) (D : σ → Derivation k K K) (du : ∀ a b, D a (z b) = if a = b then 1 else 0) (δ : Derivation k K K) (c : σ → K) (i : σ)
    (ci : c i ≠ 0) (e : ∀ y, δ y = ∑ a, c a * D a y) (a : K) (h : ∀ u : σ → K, (∀ i, u i ∈ O) → O.valuation (Matrix.of fun a j => D a (u j)).det ≤ O.valuation a) :
    (∃ b ∈ O, δ b ≠ 0) ∧ ∃ t, ∀ b ∈ O, O.valuation (δ b) ≤ O.valuation t := by
  have ex : ∀ j, ∃ y ∈ O, ∃ s : K, s ≠ 0 ∧ ∀ a, D a y = if a = j then s else 0 := fun j => by
    by_cases m : z j ∈ O
    · exact ⟨_, m, 1, one_ne_zero, fun a => du a j⟩
    · refine ⟨_, (O.mem_or_inv_mem _).resolve_left m, -(z j)⁻¹ ^ 2, neg_ne_zero.2 (pow_ne_zero _ (inv_ne_zero fun q => m (q ▸ O.zero_mem))), fun a => ?_⟩
      rw [Derivation.leibniz_inv, du]
      simp
  choose y hy s s0 hs using ex
  refine ⟨⟨y i, hy i, by simpa [e, hs] using ⟨ci, s0 i⟩⟩, ?_⟩
  have w847787 : (Matrix.of fun a j => D a (y j)).det ≠ 0 := by
    have q : (Matrix.of fun a j => D a (y j)) = diagonal s := by
      ext a j
      rw [of_apply, hs, diagonal_apply]
      split_ifs with q
      · rw [q]
      · rfl
    rw [q, det_diagonal]
    exact Finset.prod_ne_zero_iff.2 fun j _ => s0 j
  have : Nonempty σ := ⟨i⟩
  obtain ⟨m, hm⟩ := Finite.exists_max fun j => O.valuation (δ (y j))
  refine ⟨δ (y m) * a / (Matrix.of fun a j => D a (y j)).det, fun b hb => ?_⟩
  rw [map_div₀, le_div_iff₀ (zero_lt_iff.2 ((map_ne_zero _).2 w847787)), ← map_mul]
  have cr := congrArg (c ⬝ᵥ ·) (mulVec_cramer (Matrix.of fun a j => D a (y j)) fun a => D a b)
  beta_reduce at cr
  rw [dotProduct_mulVec, dotProduct_smul, smul_eq_mul, mul_comm] at cr
  rw [e]
  refine (congrArg O.valuation cr).ge.trans (O.valuation.map_sum_le fun j _ => ?_)
  rw [map_mul, map_mul]
  refine mul_le_mul' (le_trans (congrArg O.valuation (e _)).ge (hm j)) (le_trans (le_of_eq ?_) (h (Function.update y j b) fun l => ?_))
  · rw [cramer_apply]
    congr 2
    ext a l
    rw [updateCol_apply, of_apply, of_apply, Function.update_apply]
    split_ifs <;> rfl
  · rw [Function.update_apply]
    split_ifs
    exacts [hb, hy l]
end
theorem w461789 {K : Type} [Field K] (O : ValuationSubring K) [IsDiscreteValuationRing O] {π : O} (hπ : Irreducible π) (δ : K → K) {b t : K} (hb : b ∈ O) (w277002 : δ b ≠ 0)
    (h : ∀ b ∈ O, O.valuation (δ b) ≤ O.valuation t) (st : ∀ u ∈ O, ∃ b ∈ O, O.valuation (δ u) = O.valuation π * O.valuation (δ b)) : False := by
  have le : ∀ (j : ℕ), ∀ b ∈ O, O.valuation (δ b) ≤ O.valuation π ^ j * O.valuation t := fun j => by
    induction j with
    | zero => simpa using h
    | succ j ih =>
      intro u hu
      obtain ⟨b, hb, e⟩ := st u hu
      rw [e, pow_succ', mul_assoc]
      exact mul_le_mul' le_rfl (ih b hb)
  have t0 : 0 < O.valuation t := (zero_lt_iff.2 ((map_ne_zero _).2 w277002)).trans_le (h b hb)
  have m : δ b / t ∈ O := (O.valuation_le_one_iff _).1 (by rw [map_div₀]; exact div_le_one_of_le₀ (h b hb) t0.le)
  obtain ⟨n, u, e⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible (x := ⟨_, m⟩)
    (fun q => div_ne_zero w277002 ((map_ne_zero _).1 t0.ne') (congrArg Subtype.val q)) hπ
  have e' : δ b / t = (u : O) * (π : K) ^ n := congrArg Subtype.val e
  have q := le (n + 1) b hb
  have p0 : 0 < O.valuation π := zero_lt_iff.2 ((map_ne_zero _).2 fun q => hπ.ne_zero (Subtype.ext q))
  rw [← div_le_iff₀ t0, ← map_div₀, e', map_mul, map_pow, O.valuation_unit, one_mul] at q
  exact q.not_gt (pow_lt_pow_right_of_lt_one₀ p0 ((O.valuation_lt_one_iff π).1 hπ.not_isUnit) n.lt_succ_self)
theorem v537254 {k K σ : Type} [Field k] [CharZero k] [Field K] [Algebra k K] [Fintype σ] [DecidableEq σ] (z : σ → K) (D : σ → Derivation k K K)
    (tb : IsTranscendenceBasis k z) (du : ∀ a b, D a (z b) = if a = b then 1 else 0) (O : ValuationSubring K) [IsDiscreteValuationRing O] (w628036 : ∀ c, algebraMap k K c ∈ O) :
    (∀ a, ∃ u : σ → K, (∀ i, u i ∈ O) ∧ O.valuation a ≤ O.valuation (Matrix.of fun a j => D a (u j)).det) ∨ ∃ (u : σ → K) (i : σ),
      (IsTranscendenceBasis k u ∧ O.valuation (u i) < 1 ∧ ∀ P : MvPolynomial σ k, P ≠ 0 → i ∉ P.vars → O.valuation (MvPolynomial.aeval u P) = 1) ∧
        u i ≠ 0 ∧ O.valuation (u i) < 1 ∧ ∀ a, O.valuation a < 1 → O.valuation a ≤ O.valuation (u i) := by
  let _ : Algebra k O := ((algebraMap k K).codRestrict O w628036).toAlgebra
  let ι : O →ₐ[k] K := ⟨O.subtype, fun _ => rfl⟩
  let ρ : O →ₐ[k] IsLocalRing.ResidueField O := ⟨IsLocalRing.residue O, fun _ => rfl⟩
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible O
  have w269440 : ∀ a : O, ρ a = 0 → π ∣ a := fun a h => Ideal.mem_span_singleton.1 (hπ.maximalIdeal_eq ▸ (IsLocalRing.residue_eq_zero_iff a).1 h)
  have un : ∀ a : O, ρ a ≠ 0 → IsUnit a := fun a => (IsLocalRing.residue_ne_zero_iff_isUnit a).1
  obtain ⟨s, hs⟩ := exists_isTranscendenceBasis k (IsLocalRing.ResidueField O)
  choose w hw using fun j : s => IsLocalRing.residue_surjective j.1
  have w364621 : ∀ Q, ρ (MvPolynomial.aeval w Q) = MvPolynomial.aeval ((↑) : s → _) Q := fun Q => by
    rw [← AlgHom.comp_apply, MvPolynomial.comp_aeval]
    exact congrArg (fun f => MvPolynomial.aeval f Q) (funext hw)
  have w585824 : ∀ Q : MvPolynomial s k, Q ≠ 0 → IsUnit (MvPolynomial.aeval w Q) := fun Q n => un _ fun q => n (hs.1.eq_zero_of_aeval_eq_zero Q ((w364621 Q).symm.trans q))
  have w465623 : AlgebraicIndependent k fun o : Option s => o.elim π w := AlgebraicIndependent.option_iff.2
    ⟨algebraicIndependent_iff.2 fun Q q => by_contra fun n => (w585824 Q n).ne_zero q, fun al => by
      obtain ⟨⟨r, hr⟩, w575353, d⟩ := al.exists_nonzero_dvd (mem_nonZeroDivisors_of_ne_zero hπ.ne_zero)
      obtain ⟨Q, rfl⟩ := (Algebra.adjoin_range_eq_range_aeval k w).le hr
      exact hπ.not_isUnit (isUnit_of_dvd_unit d (w585824 Q fun q => w575353 (Subtype.ext (by simp [q]))))⟩
  have w075445 := w465623.map' (f := ι) Subtype.val_injective
  rcases (w075445.cardinalMk_le_trdeg.trans_eq tb.cardinalMk_eq_trdeg.symm).eq_or_lt with q | q
  · obtain ⟨e⟩ := Cardinal.eq.1 q
    have v1 : O.valuation π < 1 := (O.valuation_lt_one_iff π).1 hπ.not_isUnit
    obtain ⟨u, hu⟩ : ∃ u : σ → K, u = (ι ∘ fun o : Option s => o.elim π w) ∘ e.symm := ⟨_, rfl⟩
    have u0 : u (e none) = π := by rw [hu, Function.comp_apply, e.symm_apply_apply]; rfl
    refine .inr ⟨u, e none, ⟨hu ▸ (w075445.comp _ e.symm.injective).isTranscendenceBasis_of_trdeg_le_of_finite tb.cardinalMk_eq_trdeg.ge, u0 ▸ v1, fun P P0 n => ?_⟩,
      u0 ▸ fun q => hπ.ne_zero (Subtype.ext q), u0 ▸ v1, fun a ha => ?_⟩
    · obtain ⟨Q, rfl⟩ := MvPolynomial.exists_rename_eq_of_vars_subset_range P (e ∘ some) (e.injective.comp (Option.some_injective _)) fun j hj => by
        obtain ⟨o, rfl⟩ := e.surjective j
        cases o with
        | none => exact (n hj).elim
        | some o => exact ⟨o, rfl⟩
      have c : u ∘ e ∘ some = fun j => ι (w j) := funext fun j => by simp [hu]
      rw [MvPolynomial.aeval_rename, c, ← MvPolynomial.comp_aeval]
      exact (O.valuation_eq_one_iff _).1 (w585824 Q fun q => P0 (by rw [q, map_zero]))
    · obtain ⟨b, hb⟩ := w269440 ⟨a, (O.valuation_le_one_iff a).1 ha.le⟩ ((IsLocalRing.residue_eq_zero_iff _).2 ((O.valuation_lt_one_iff _).2 ha))
      rw [u0, show a = π * b from congrArg Subtype.val hb, map_mul]
      exact mul_le_of_le_one_right' (O.valuation_le_one b)
  · refine .inl fun a => by_contra fun n => ?_
    have : Finite (Option s) := Cardinal.lt_aleph0_iff_finite.1 (q.trans (Cardinal.lt_aleph0_of_finite σ))
    have := Fintype.ofFinite (Option s)
    obtain ⟨δ, c, i, ci, e, h⟩ := w107538 D (ι ∘ fun o : Option s => o.elim π w) (by rwa [Cardinal.mk_fintype, Cardinal.mk_fintype, Nat.cast_lt] at q)
    obtain ⟨⟨b, hb, w277002⟩, t, ht⟩ := v832321 O z D du δ c i ci e a fun u hu => le_of_not_ge fun q => n ⟨u, hu, q⟩
    refine w461789 O hπ δ hb w277002 ht fun u hu => ?_
    obtain ⟨P, P0, hP⟩ := hs.isAlgebraic.isAlgebraic (ρ ⟨u, hu⟩)
    obtain ⟨P, rfl⟩ := Polynomial.map_surjective (hs.1.aevalEquiv : MvPolynomial s k →+* _) hs.1.aevalEquiv.surjective P
    rw [Polynomial.aeval_def, Polynomial.eval₂_map] at hP
    have w382967 : (algebraMap (Algebra.adjoin k (Set.range ((↑) : s → IsLocalRing.ResidueField O))) (IsLocalRing.ResidueField O)).comp hs.1.aevalEquiv =
        (ρ : O →+* _).comp (MvPolynomial.aeval w : MvPolynomial s k →ₐ[k] O) := RingHom.ext fun Q => (hs.1.algebraMap_aevalEquiv Q).trans (w364621 Q).symm
    rw [w382967] at hP
    obtain ⟨Q, q0, w087246⟩ := v709014 ((ρ : O →+* IsLocalRing.ResidueField O).comp (MvPolynomial.aeval w : MvPolynomial s k →ₐ[k] O))
      ((injective_iff_map_eq_zero _).2 fun Q q => hs.1.eq_zero_of_aeval_eq_zero Q ((w364621 Q).symm.trans q)) _ _ P rfl (fun q => P0 (by rw [q, Polynomial.map_zero])) hP
    have he := fun Q : Polynomial (MvPolynomial s k) => Polynomial.hom_eval₂ Q (MvPolynomial.aeval w : MvPolynomial s k →ₐ[k] O) (ρ : O →+* IsLocalRing.ResidueField O) ⟨u, hu⟩
    obtain ⟨y, hy⟩ := w269440 _ ((he Q).trans q0)
    have v := (O.valuation_eq_one_iff _).1 (un _ fun q => w087246 ((he _).symm.trans q))
    have ch := v113546 δ ((ι : O →+* K).comp (MvPolynomial.aeval w : MvPolynomial s k →ₐ[k] O)) (fun c => by
      have := v407508 δ (fun j => ι (w j)) (fun j => h (some j)) c
      rwa [← MvPolynomial.comp_aeval] at this) ((ι : O →+* K) ⟨u, hu⟩) Q
    rw [← Polynomial.hom_eval₂, ← Polynomial.hom_eval₂, hy, map_mul, δ.leibniz, show δ ((ι : O →+* K) π) = 0 from h none, smul_zero, add_zero] at ch
    refine ⟨y, y.2, ?_⟩
    rw [← one_mul (O.valuation (δ u)), ← v, ← map_mul, ← map_mul]
    exact congrArg O.valuation ch.symm
end w803620.w723555
