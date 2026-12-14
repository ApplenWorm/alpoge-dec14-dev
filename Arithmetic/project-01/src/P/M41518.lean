import P.M55674

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace w955610.D
open MvPolynomial IntermediateField E291425
noncomputable section
variable {k Ω ι : Type} [Field k] [Field Ω] [Algebra k Ω]

theorem w600456 {K L : Type} [Field K] [Field L] [Algebra K L] [FiniteDimensional K L]
    (hp : ∀ p : ℕ, p.Prime → (p : K) = 0 → Module.finrank K L < p) : Algebra.IsSeparable K L := ⟨fun x => by
  have hi : IsIntegral K x := Algebra.IsIntegral.isIntegral x
  have h2 := Nat.le_of_dvd Module.finrank_pos (minpoly.degree_dvd hi)
  refine (Polynomial.separable_iff_derivative_ne_zero (minpoly.irreducible hi)).2 fun h3 => ?_
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (minpoly.natDegree_pos hi).ne'
  have h4 := Polynomial.coeff_derivative (minpoly K x) m
  have h5 : (minpoly K x).coeff (m + 1) = 1 := by
    have := (minpoly.monic hi).coeff_natDegree
    rwa [hm] at this
  rw [h3, h5, Polynomial.coeff_zero, one_mul, ← Nat.cast_succ, eq_comm, ringChar.spec] at h4
  have w911673 := Nat.le_of_dvd (Nat.succ_pos m) h4
  rcases CharP.char_is_prime_or_zero K (ringChar K) with h7 | h7
  · have := hp _ h7 ((ringChar.spec K _).2 dvd_rfl)
    omega
  · rw [h7] at h4; exact Nat.succ_ne_zero m (Nat.eq_zero_of_zero_dvd h4)⟩

theorem w003350 [Fintype ι] {t : ι → Ω} (ht : AlgebraicIndependent k t) {x : Ω} (hx : x ∈ adjoin k (Set.range t))
    {e : ℕ} (h : ∀ O : ValuationSubring Ω, Over k O → O.valuation x ≤ max 1 (w874281 O t) ^ e) :
    ∃ P : MvPolynomial ι k, P.totalDegree ≤ e ∧ aeval t P = x := by
  haveI : IsIntegrallyClosed (Algebra.adjoin k (Set.range t)) := IsIntegrallyClosed.of_equiv ht.aevalEquiv.toRingEquiv
  have hi : IsIntegral (Algebra.adjoin k (Set.range t)) x := (w466619 _ x).2 fun O hO => by
    have h1 : w874281 O t ≤ 1 := Finset.sup_le fun i _ =>
      (O.valuation_le_one_iff _).2 (hO _ (Algebra.subset_adjoin (Set.mem_range_self i)))
    have h2 := h O fun c => hO _ (Subalgebra.algebraMap_mem _ c)
    rwa [max_eq_left h1, one_pow, O.valuation_le_one_iff] at h2
  obtain ⟨P, rfl⟩ : ∃ P : MvPolynomial ι k, aeval t P = x := by
    open scoped algebraAdjoinAdjoin in
    obtain ⟨z, hz⟩ := (IsIntegrallyClosed.isIntegral_iff (R := Algebra.adjoin k (Set.range t))
      (K := adjoin k (Set.range t)) (x := ⟨x, hx⟩)).1 ((isIntegral_algebraMap_iff (B := Ω)).1 hi)
    obtain ⟨P, rfl⟩ := ht.aevalEquiv.surjective z
    exact ⟨P, congrArg Subtype.val hz⟩
  refine ⟨P, not_lt.1 fun hlt => ?_, rfl⟩
  have h0 : P ≠ 0 := fun h0 => by simp [h0] at hlt
  have h1 : ∀ j, (P ^ j).totalDegree = j * P.totalDegree := fun j => by
    induction j with
    | zero => simp
    | succ j ih => rw [pow_succ, totalDegree_mul_of_isDomain (pow_ne_zero _ h0) h0, ih, add_one_mul]
  obtain ⟨n, c, h2, h3, h4⟩ := w774440 t _ e h
  have h5 : P ^ n = ∑ i ∈ Finset.range n, c i * P ^ i := ht (by simpa only [map_pow, map_sum, map_mul] using h4)
  have w911673 : (P ^ n).totalDegree ≤ n * P.totalDegree - 1 := by
    rw [h5]
    refine totalDegree_finsetSum_le fun i hi => (totalDegree_mul _ _).trans (Nat.le_sub_one_of_lt ?_)
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt (Finset.mem_range.1 hi)
    have := h3 i
    rw [add_assoc, Nat.add_sub_cancel_left] at this
    rw [h1]
    nlinarith
  have h7 := Nat.mul_pos h2 (Nat.zero_lt_of_lt hlt)
  rw [h1] at w911673
  omega

def w764856 (S : w593071 k) (g : S.R) (H : ℕ) : Prop := ∀ (Ω : Type) [Field Ω] [Algebra k Ω] (y : S.ι → Ω)
  (O : ValuationSubring Ω), Over k O → S.w662836 y → O.valuation (aeval y g) ≤ max 1 (w874281 O fun i => y (.inl i)) ^ H

theorem w530241 (S : w593071 k) (hS : S.w733139) (hex : ∀ g, ∃ H, w764856 S g H) {y : S.ι → Ω} (h : S.v893965 y) (top : S.w397363 y = ⊤) :
    ∃ (κ : Type) (_ : Fintype κ) (β : κ → Ω) (c : ℕ), ∀ g H, w764856 S g H → ∃ P : κ → S.R,
      (∀ i, (P i).totalDegree ≤ H + c) ∧ aeval y g = ∑ i, β i * aeval y (P i) := by
  classical
  let t : Fin S.n → Ω := fun i => y (.inl i)
  let K := adjoin k (Set.range t)
  have ht : AlgebraicIndependent k t := algebraicIndependent_iff.2 fun P hP =>
    S.indep P (h.le ((aeval_rename Sum.inl y P).trans hP))
  have hK : ∀ P : MvPolynomial (Fin S.n) k, aeval t P ∈ K := fun P =>
    algebra_adjoin_le_adjoin _ _ ((Algebra.adjoin_range_eq_range_aeval k t).ge ⟨P, rfl⟩)
  have hi : ∀ x ∈ Set.range y, IsIntegral K x := by
    rintro _ ⟨i | j, rfl⟩
    · exact isIntegral_algebraMap (R := K) (x := ⟨_, subset_adjoin _ _ (Set.mem_range_self (f := t) i)⟩)
    · obtain ⟨χ, h1, h2⟩ := S.integral j
      refine ⟨χ.map ((aeval t : MvPolynomial (Fin S.n) k →ₐ[k] Ω).toRingHom.codRestrict K hK), h1.map _, ?_⟩
      have h3 := Polynomial.hom_eval₂ χ (rename Sum.inl : _ →ₐ[k] S.R).toRingHom (aeval y : S.R →ₐ[k] Ω).toRingHom
        (X (.inr j))
      rw [Polynomial.eval₂_map]
      refine Eq.trans ?_ (h3.symm.trans (h.ge h2))
      congr 1
      · exact RingHom.ext fun P => (aeval_rename Sum.inl y P).symm
      · exact (aeval_X y _).symm
  have h1 : ∀ x, x ∈ adjoin K (Set.range y) := fun x =>
    (adjoin_le_iff.2 (subset_adjoin K _) : S.w397363 y ≤ (adjoin K (Set.range y)).restrictScalars k) (top.ge trivial)
  haveI := finiteDimensional_adjoin hi
  haveI : FiniteDimensional K Ω :=
    Module.Finite.of_surjective (adjoin K (Set.range y)).val.toLinearMap fun x => ⟨⟨x, h1 x⟩, rfl⟩
  haveI : Algebra.IsSeparable K Ω := w600456 fun p hp h0 => by
    have h2 := hS p hp (by rwa [← map_natCast (algebraMap k K), map_eq_zero] at h0) Ω y h
    rw [top, relfinrank_top_right] at h2
    exact lt_of_le_of_lt (Nat.le_mul_of_pos_right _ (pow_pos (lt_of_lt_of_le two_pos S.two_le) _)) h2
  obtain ⟨κ, s, -, h2, h3⟩ := exists_linearIndependent' K fun g : S.R => aeval y g
  have h4 : ⊤ ≤ Submodule.span K (Set.range fun g : S.R => aeval y g) := fun x _ => by
    have h5 : x ∈ Subalgebra.toSubmodule (Algebra.adjoin K (Set.range y)) :=
      (adjoin_toSubalgebra_of_isAlgebraic fun x hx => (hi x hx).isAlgebraic).le (h1 x)
    rw [Algebra.adjoin_eq_span] at h5
    refine Submodule.span_mono ((Submonoid.closure_le (S := (aeval y : S.R →ₐ[k] Ω).range.toSubmonoid)).2 ?_) h5
    rintro _ ⟨i, rfl⟩
    exact ⟨X i, aeval_X y i⟩
  let b := Module.Basis.mk h3 (h4.trans h2.ge)
  haveI : Finite κ := Module.Finite.finite_basis b
  haveI := Fintype.ofFinite κ
  choose c hc using fun i => hex (s i)
  refine ⟨κ, inferInstance, b.traceDual, Finset.univ.sup c, fun g H hg => ?_⟩
  let f := IsScalarTower.toAlgHom k Ω (AlgebraicClosure Ω)
  have h5 : ∀ i, ∃ P : MvPolynomial (Fin S.n) k, P.totalDegree ≤ H + c i ∧
      aeval t P = b.traceDual.repr (aeval y g) i := fun i => by
    obtain ⟨P, w911673, h7⟩ := w003350 (ht.map' f.injective) (x := f (b.traceDual.repr (aeval y g) i)) (e := H + c i) (by
      rw [Set.range_comp, ← adjoin_map]; exact ⟨_, Subtype.property _, rfl⟩) fun O hO => by
        rw [Module.Basis.traceDual_repr_apply, Algebra.traceForm_apply,
          show f (Algebra.trace K Ω (aeval y g * b i) : K) = _ from
            trace_eq_sum_embeddings (K := K) (L := Ω) (AlgebraicClosure Ω), pow_add]
        refine O.valuation.map_sum_le fun σ _ => ?_
        have a1 : ∀ g : S.R, σ (aeval y g) = aeval (fun j => σ (y j)) g := fun g =>
          comp_aeval_apply y (σ.restrictScalars k) g
        have a2 : S.w662836 fun j => σ (y j) := fun P hP => (a1 P).symm.trans (by
          rw [show aeval y P = 0 from h.ge hP, map_zero])
        have a3 : f ∘ t = fun i => σ (y (.inl i)) := funext fun i =>
          (σ.commutes ⟨_, subset_adjoin _ _ (Set.mem_range_self (f := t) i)⟩).symm
        rw [Module.Basis.mk_apply, Function.comp_apply, map_mul, map_mul, a1, a1, a3]
        exact mul_le_mul' (hg _ _ O hO a2) (hc i _ _ O hO a2)
    exact ⟨P, w911673, f.injective ((comp_aeval_apply t f P).trans h7)⟩
  choose P w911673 h7 using h5
  refine ⟨fun i => rename Sum.inl (P i), fun i => (totalDegree_rename_le _ _).trans ((w911673 i).trans
    (Nat.add_le_add_left (Finset.le_sup (Finset.mem_univ i)) _)), (b.traceDual.sum_repr _).symm.trans ?_⟩
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [aeval_rename, mul_comm]
  exact congrArg (· * b.traceDual i) (h7 i).symm

theorem w127987 [Infinite k] (S : w593071 k) (hS : S.w733139) (hex : ∀ g, ∃ H, w764856 S g H) (Ψ : IntermediateField k Ω)
    {y : S.ι → Ω} (h : S.v893965 y) {m : ℕ} (hm : v159054 Ψ (Set.range y) = m) : ∃ C : ℕ,
    ∀ H, Module.rank Ψ (Submodule.span Ψ {a | ∃ g, w764856 S g H ∧ a = aeval y g}) ≤ (C * (H + 1) ^ m : ℕ) := by
  classical
  let y' : S.ι → S.w397363 y := fun i => ⟨y i, subset_adjoin _ _ ⟨i, rfl⟩⟩
  have h1 : ∀ P : S.R, (S.w397363 y).val (aeval y' P) = aeval y P := fun P => comp_aeval_apply y' _ P
  obtain ⟨κ, _, β, c, h2⟩ := w530241 S hS hex (y := y') (Eq.trans (Ideal.ext fun P => by
      show aeval y' P = 0 ↔ aeval y P = 0
      rw [← h1, map_eq_zero (S.w397363 y).val]) h)
    (lift_injective (S.w397363 y) ((lift_adjoin k _ _).trans
      ((congrArg (adjoin k) (Set.range_comp Subtype.val y').symm).trans (lift_top k _).symm)))
  obtain ⟨u, -, h3⟩ := w721912 Ψ y hm
  obtain ⟨c', h4⟩ := v894845 u y h3
  generalize (adjoin Ψ (Set.range u)).relfinrank (adjoin Ψ (Set.range u ∪ Set.range y)) = e at h4
  refine ⟨Fintype.card κ * (e * (c + c' + m + 1) ^ m), fun H => ?_⟩
  have h5 := h4 (H + c)
  set V := Submodule.span Ψ {a | ∃ P : MvPolynomial S.ι Ψ, P.totalDegree ≤ H + c ∧ a = aeval y P}
  have w911673 : ∀ s : Finset κ, Module.rank Ψ (s.sup fun i => V.map (LinearMap.mulLeft Ψ (β i : Ω)) : Submodule Ψ Ω) ≤
      s.card * Module.rank Ψ V := fun s => by
    induction s using Finset.induction_on with
    | empty => simp
    | insert i s hi ih =>
      rw [Finset.sup_insert, Finset.card_insert_of_notMem hi, Nat.cast_succ, add_one_mul, add_comm]
      exact (Submodule.rank_add_le_rank_add_rank _ _).trans (add_le_add (rank_map_le _ _) ih)
  refine (Submodule.rank_mono (Submodule.span_le.2 ?_)).trans ((w911673 Finset.univ).trans
    ((mul_le_mul' le_rfl h5).trans ?_))
  · rintro _ ⟨g, hg, rfl⟩
    obtain ⟨P, a1, a2⟩ := h2 g H hg
    rw [← h1, a2, map_sum]
    refine sum_mem fun i hi => Finset.le_sup (f := fun i => V.map (LinearMap.mulLeft Ψ (β i : Ω))) hi
      ⟨aeval y (P i), Submodule.subset_span ⟨MvPolynomial.map (algebraMap k Ψ) (P i),
        le_trans (Finset.sup_mono (support_map_subset _ _)) (a1 i), (aeval_map_algebraMap Ψ y (P i)).symm⟩, ?_⟩
    rw [map_mul, h1]; rfl
  · rw [← Nat.cast_mul, Nat.cast_le, Finset.card_univ, mul_assoc, mul_assoc, ← mul_pow]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ ((Nat.choose_le_pow _ _).trans
      (Nat.pow_le_pow_left (by nlinarith) _)))

end
end w955610.D
