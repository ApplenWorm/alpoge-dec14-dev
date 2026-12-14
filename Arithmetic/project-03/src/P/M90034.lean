import P.M71681

noncomputable section

namespace w439130.w611278.w732448

open Function

theorem w399252 {R Ω : Type*} [CommRing R] [Field Ω] [Algebra R Ω] {x : Ω}
    (q : Polynomial Ω) (hq : q.Monic) (hx : q.eval x = 0)
    (hc : ∀ n, IsIntegral R (q.coeff n)) : IsIntegral R x := by
  have hl : q ∈ Polynomial.lifts (algebraMap (integralClosure R Ω) Ω) := by
    rw [Polynomial.lifts_iff_coeff_lifts]
    intro n
    exact ⟨⟨_, hc n⟩, rfl⟩
  obtain ⟨r, hr, -, hrm⟩ := Polynomial.lifts_and_natDegree_eq_and_monic hl hq
  have h : IsIntegral (integralClosure R Ω) x :=
    ⟨r, hrm, by rw [← Polynomial.eval_map, hr]; exact hx⟩
  exact isIntegral_trans x h

theorem w935246 {k : Type} [Field k] {u x : v251379 k}
    (hx : x ∈ Algebra.adjoin k {u}) : IsIntegral (Algebra.adjoin k {u}) x :=
  isIntegral_algebraMap (R := Algebra.adjoin k {u}) (x := ⟨x, hx⟩)

theorem w313997 {k : Type} [Field k] {u : v251379 k} (hu : u ≠ 0) {b : v251379 k}
    (hb : b ∈ Algebra.adjoin k {u⁻¹}) : ∃ j : ℕ, u ^ j * b ∈ Algebra.adjoin k {u} := by
  have hu' : u ∈ Algebra.adjoin k {u} := Algebra.self_mem_adjoin_singleton k u
  induction hb using Algebra.adjoin_induction with
  | mem x hx =>
    rw [Set.mem_singleton_iff] at hx
    subst hx
    exact ⟨1, by rw [pow_one, mul_inv_cancel₀ hu]; exact one_mem _⟩
  | algebraMap r => exact ⟨0, by rw [pow_zero, one_mul]; exact Subalgebra.algebraMap_mem _ r⟩
  | add x y _ _ hx hy =>
    obtain ⟨i, hi⟩ := hx
    obtain ⟨j, hj⟩ := hy
    refine ⟨i + j, ?_⟩
    have e : u ^ (i + j) * (x + y) = u ^ j * (u ^ i * x) + u ^ i * (u ^ j * y) := by ring
    rw [e]
    exact add_mem (mul_mem (pow_mem hu' _) hi) (mul_mem (pow_mem hu' _) hj)
  | mul x y _ _ hx hy =>
    obtain ⟨i, hi⟩ := hx
    obtain ⟨j, hj⟩ := hy
    refine ⟨i + j, ?_⟩
    have e : u ^ (i + j) * (x * y) = (u ^ i * x) * (u ^ j * y) := by ring
    rw [e]
    exact mul_mem hi hj

theorem w257823 {k : Type} [Field k] {u b : v251379 k} {i j : ℕ} (hij : i ≤ j)
    (h : u ^ i * b ∈ Algebra.adjoin k {u}) : u ^ j * b ∈ Algebra.adjoin k {u} := by
  have e : u ^ j * b = u ^ (j - i) * (u ^ i * b) := by
    rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel hij]
  rw [e]
  exact mul_mem (pow_mem (Algebra.self_mem_adjoin_singleton k u) _) h

theorem w212276 {k : Type} [Field k] {u : v251379 k} (hu : u ≠ 0) {z : v251379 k}
    (hz : z ∈ v942309 u⁻¹) : ∃ j : ℕ, u ^ j * z ∈ v942309 u := by
  obtain ⟨P, w022361, hPz⟩ := hz
  set Q := P.map (algebraMap (Algebra.adjoin k {u⁻¹}) (v251379 k)) with hQ
  have w544475 : Q.Monic := w022361.map _
  have hQz : Q.eval z = 0 := by rw [hQ, Polynomial.eval_map]; exact hPz
  have hc : ∀ n, ∃ j : ℕ, u ^ j * Q.coeff n ∈ Algebra.adjoin k {u} := by
    intro n
    rw [hQ, Polynomial.coeff_map]
    exact w313997 hu (P.coeff n).2
  choose w825404 w410702 using hc
  refine ⟨(Finset.range (Q.natDegree + 1)).sup w825404, ?_⟩
  set J := (Finset.range (Q.natDegree + 1)).sup w825404
  have hu' : u ∈ Algebra.adjoin k {u} := Algebra.self_mem_adjoin_singleton k u
  refine w399252 (Q.scaleRoots (u ^ J)) ((Polynomial.monic_scaleRoots_iff _).2 w544475)
    (by rw [Polynomial.scaleRoots_eval_mul, hQz, mul_zero]) ?_
  intro n
  rw [Polynomial.coeff_scaleRoots]
  by_cases hn : n < Q.natDegree
  · have hle : w825404 n ≤ J := Finset.le_sup (Finset.mem_range.2 (by omega))
    have h1 := w257823 hle (w410702 n)
    obtain ⟨m, hm⟩ : ∃ m, Q.natDegree - n = m + 1 := ⟨Q.natDegree - n - 1, by omega⟩
    have e : Q.coeff n * (u ^ J) ^ (Q.natDegree - n) = (u ^ J * Q.coeff n) * (u ^ J) ^ m := by
      rw [hm, pow_succ]; ring
    rw [e]
    exact (w935246 h1).mul (w935246 (pow_mem (pow_mem hu' _) _))
  · rw [Nat.sub_eq_zero_of_le (by omega), pow_zero, mul_one]
    rcases Nat.eq_or_lt_of_le (not_lt.1 hn) with h | h
    · rw [← h, w544475.coeff_natDegree]; exact isIntegral_one
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt h]; exact isIntegral_zero

theorem w728833 {F Ω : Type*} [Field F] [Field Ω] [Algebra F Ω] [IsAlgClosed Ω]
    [Algebra.IsAlgebraic F Ω] (p : ℕ) [Fact p.Prime] [CharP Ω p] (E : IntermediateField F Ω)
    (c : Ω) (hc : ∀ σ : Ω ≃ₐ[E] Ω, σ c = c) :
    ∃ i : ℕ, c ^ p ^ i ∈ E ⊓ separableClosure F Ω := by
  classical
  have w998288 : Algebra.IsAlgebraic E Ω :=
    Algebra.IsAlgebraic.extendScalars (R := F) (algebraMap F E).injective
  have : IsAlgClosure E Ω := ⟨inferInstance, w998288⟩
  have w613851 : IsAlgebraic E c := Algebra.IsAlgebraic.isAlgebraic c
  have hsep : (minpoly E c).natSepDegree = 1 := by
    rw [Polynomial.natSepDegree_eq_of_isAlgClosed Ω, Finset.card_eq_one]
    refine ⟨c, ?_⟩
    ext x
    rw [Multiset.mem_toFinset, Finset.mem_singleton, Polynomial.mem_aroots]
    constructor
    · rintro ⟨-, hx⟩
      obtain ⟨σ, hσ⟩ := minpoly.exists_algEquiv_of_root' w613851 hx
      rw [← hσ]
      exact hc σ
    · intro hx
      rw [hx]
      exact ⟨minpoly.ne_zero w613851.isIntegral, minpoly.aeval E c⟩
  have hpc : c ∈ perfectClosure E Ω := mem_perfectClosure_iff_natSepDegree_eq_one.2 hsep
  have : CharP E p := (algebraMap E Ω).charP (algebraMap E Ω).injective p
  have : ExpChar E p := ExpChar.prime Fact.out
  obtain ⟨i, y, hy⟩ := (mem_perfectClosure_iff_pow_mem p).1 hpc
  have hi : c ^ p ^ i ∈ E := by rw [← hy]; exact y.2
  have : CharP (separableClosure F Ω) p := RingHom.charP _ (algebraMap _ Ω).injective p
  have : ExpChar (separableClosure F Ω) p := ExpChar.prime Fact.out
  obtain ⟨n, z, hz⟩ := IsPurelyInseparable.pow_mem (F := separableClosure F Ω) (E := Ω) (q := p)
    (x := c ^ p ^ i)
  refine ⟨i + n, ?_, ?_⟩
  · rw [pow_add, pow_mul]
    exact pow_mem hi _
  · rw [pow_add, pow_mul, ← hz]
    exact z.2

theorem w490947 {k' Ω : Type} [Field k'] [Field Ω] [Algebra (RatFunc k') Ω]
    [Algebra (Polynomial k') Ω] [IsScalarTower (Polynomial k') (RatFunc k') Ω]
    (K : IntermediateField (RatFunc k') Ω) [FiniteDimensional (RatFunc k') K]
    [Algebra.IsSeparable (RatFunc k') K] :
    ∃ (ι : Type) (_ : Fintype ι) (g : ι → Ω), (∀ x, g x ∈ K ∧ IsIntegral (Polynomial k') (g x)) ∧
      ∀ z ∈ K, IsIntegral (Polynomial k') z →
        ∃ f : ι → Polynomial k', z = ∑ x, algebraMap (Polynomial k') Ω (f x) * g x := by
  classical
  let C := integralClosure (Polynomial k') K
  have hfin : Module.Finite (Polynomial k') C :=
    IsIntegralClosure.finite (Polynomial k') (RatFunc k') K C
  obtain ⟨G, hG⟩ := hfin.fg_top
  have : IsScalarTower (Polynomial k') K Ω := IsScalarTower.of_algebraMap_eq (fun P => by
    rw [IsScalarTower.algebraMap_apply (Polynomial k') (RatFunc k') K,
      ← IsScalarTower.algebraMap_apply (RatFunc k') K Ω,
      ← IsScalarTower.algebraMap_apply (Polynomial k') (RatFunc k') Ω])
  have hiff : ∀ z : K, IsIntegral (Polynomial k') (z : Ω) ↔ IsIntegral (Polynomial k') z :=
    fun z => isIntegral_algHom_iff (IsScalarTower.toAlgHom (Polynomial k') K Ω)
      (algebraMap K Ω).injective
  refine ⟨{x // x ∈ G}, Finset.fintypeCoeSort G, fun x => ((x.1 : K) : Ω),
    fun x => ⟨(x.1 : K).2, (hiff _).2 x.1.2⟩, ?_⟩
  intro z w769612 hz
  let w : C := ⟨⟨z, w769612⟩, (hiff ⟨z, w769612⟩).1 hz⟩
  have hw : w ∈ Submodule.span (Polynomial k') (G : Set C) := by rw [hG]; trivial
  obtain ⟨f, -, hf⟩ := Submodule.mem_span_finset.1 hw
  let ρ : C →+* Ω := (algebraMap K Ω).comp (algebraMap C K)
  have hρ : ∀ P, ρ (algebraMap (Polynomial k') C P) = algebraMap (Polynomial k') Ω P := fun P => by
    simp only [ρ, RingHom.comp_apply]
    rw [← IsScalarTower.algebraMap_apply (Polynomial k') C K,
      ← IsScalarTower.algebraMap_apply (Polynomial k') K Ω]
  have hsum : ∑ g ∈ G, algebraMap (Polynomial k') Ω (f g) * ((g : K) : Ω) = z := by
    have := congrArg ρ hf
    rw [map_sum] at this
    simp only [Algebra.smul_def, map_mul, hρ] at this
    exact this
  refine ⟨fun x => f x.1, ?_⟩
  rw [← hsum, ← Finset.sum_coe_sort G]

theorem w434392 (k : Type) [Field k] (p : ℕ) [Fact p.Prime] [CharP k p]
    (s : Set (v251379 k)) (hs : s.Finite) :
    ∃ (ι : Type) (_ : Fintype ι) (g : ι → v251379 k),
      (∀ x, g x ∈ v942309 (v910903 k) ∧ ∀ σ ∈ w386139 s, σ (g x) = g x) ∧
      ∀ c : v251379 k, (∀ σ ∈ w386139 s, σ c = c) →
        (∃ j : ℕ, v910903 k ^ j * c ∈ v942309 (v910903 k)) →
        ∃ i J : ℕ, ∃ f : ι → Polynomial (algebraicClosure k (v251379 k)),
          v910903 k ^ J * c ^ p ^ i = ∑ x, (f x).eval₂
            (algebraMap (algebraicClosure k (v251379 k)) (v251379 k)) (v910903 k) * g x := by
  classical
  let k' := algebraicClosure k (v251379 k)
  have w192993 : ∀ c : k', IsAlgebraic k (c : v251379 k) := fun c => mem_algebraicClosure_iff.1 c.2
  have w445146 : ∀ (u : v251379 k) (c : k'), (c : v251379 k) ∈ v942309 u := fun u c =>
    ((w192993 c).isIntegral).tower_top
  have w256465 : Transcendental k (v910903 k) := by
    unfold v910903
    rw [transcendental_algebraMap_iff (algebraMap (RatFunc k) (v251379 k)).injective]
    exact RatFunc.transcendental_X
  have w846707 : v910903 k ≠ 0 := w256465.ne_zero
  have w502904 : Transcendental k' (v910903 k) := fun h => w256465 (h.restrictScalars k)
  let w425015 : Polynomial k' →+* v251379 k :=
    Polynomial.eval₂RingHom (algebraMap k' (v251379 k)) (v910903 k)
  have w018247 : nonZeroDivisors (Polynomial k') ≤ (nonZeroDivisors (v251379 k)).comap w425015 := by
    intro P hP
    rw [Submonoid.mem_comap, mem_nonZeroDivisors_iff_ne_zero]
    have hP' : P ≠ 0 := nonZeroDivisors.ne_zero hP
    intro h0
    exact w502904 ⟨P, hP', by rw [Polynomial.aeval_def]; exact h0⟩
  let φ : RatFunc k' →+* v251379 k := RatFunc.liftRingHom w425015 w018247
  let w768789 : Algebra (RatFunc k') (v251379 k) := φ.toAlgebra
  let iA : Algebra (Polynomial k') (v251379 k) :=
    (φ.comp (algebraMap (Polynomial k') (RatFunc k'))).toAlgebra
  have : IsScalarTower (Polynomial k') (RatFunc k') (v251379 k) :=
    IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have hA : ∀ P : Polynomial k', algebraMap (Polynomial k') (v251379 k) P =
      Polynomial.eval₂ (algebraMap k' (v251379 k)) (v910903 k) P := fun P =>
    RatFunc.liftRingHom_algebraMap w425015 w018247 P
  have hAC : ∀ c : k', algebraMap (Polynomial k') (v251379 k) (Polynomial.C c) = c := fun c => by
    rw [hA, Polynomial.eval₂_C]; rfl
  have w611673 : algebraMap (Polynomial k') (v251379 k) Polynomial.X = v910903 k := by
    rw [hA, Polynomial.eval₂_X]
  let ψ : RatFunc k →+* RatFunc k' := RatFunc.liftRingHom
    ((algebraMap (Polynomial k') (RatFunc k')).comp (Polynomial.mapRingHom (algebraMap k k'))) (by
      intro P hP
      rw [Submonoid.mem_comap, mem_nonZeroDivisors_iff_ne_zero]
      have hP' : P ≠ 0 := nonZeroDivisors.ne_zero hP
      rw [RingHom.comp_apply, ne_eq, map_eq_zero_iff _ (IsFractionRing.injective _ _)]
      rw [Polynomial.coe_mapRingHom, Polynomial.map_eq_zero_iff (algebraMap k k').injective]
      exact hP')
  have hcomp : (algebraMap (RatFunc k') (v251379 k)).comp ψ =
      (RingHom.id (v251379 k)).comp (algebraMap (RatFunc k) (v251379 k)) := by
    apply IsLocalization.ringHom_ext (nonZeroDivisors (Polynomial k))
    apply Polynomial.ringHom_ext
    · intro a
      simp only [RingHom.comp_apply, ψ, RatFunc.liftRingHom_algebraMap, Polynomial.coe_mapRingHom,
        Polynomial.map_C, RingHom.id_apply]
      rw [← IsScalarTower.algebraMap_apply, hAC]
      change _ = algebraMap (RatFunc k) (v251379 k)
        (algebraMap (Polynomial k) (RatFunc k) (algebraMap k (Polynomial k) a))
      rw [← IsScalarTower.algebraMap_apply k (Polynomial k) (RatFunc k),
        ← IsScalarTower.algebraMap_apply k (RatFunc k) (v251379 k)]
      rfl
    · simp only [RingHom.comp_apply, ψ, RatFunc.liftRingHom_algebraMap, Polynomial.coe_mapRingHom,
        Polynomial.map_X, RingHom.id_apply]
      rw [← IsScalarTower.algebraMap_apply, w611673, RatFunc.algebraMap_X]
      rfl
  have halg : Algebra.IsAlgebraic (RatFunc k') (v251379 k) := ⟨fun x =>
    (Algebra.IsAlgebraic.isAlgebraic (R := RatFunc k) x).ringHom_of_comp_eq ψ (RingHom.id _)
      ψ.injective hcomp⟩
  have w702938 : ∀ σ ∈ w386139 s, ∀ y ∈ insert (v910903 k) s ∪ {x | IsAlgebraic k x}, σ y = y :=
    fun σ hσ y hy => by
      have := (mem_fixingSubgroup_iff _).1 hσ y hy
      rwa [AlgEquiv.smul_def] at this
  let E : IntermediateField (RatFunc k') (v251379 k) := IntermediateField.adjoin (RatFunc k') s
  have w931777 : ∀ c : k', (c : v251379 k) ∈ E := fun c => by
    rw [← hAC c, IsScalarTower.algebraMap_apply (Polynomial k') (RatFunc k') (v251379 k)]
    exact E.algebraMap_mem _
  have w021880 : v910903 k ∈ E := by
    rw [← w611673, IsScalarTower.algebraMap_apply (Polynomial k') (RatFunc k') (v251379 k)]
    exact E.algebraMap_mem _
  have w036893 : s ⊆ E := IntermediateField.subset_adjoin _ _
  have w365351 : ∀ σ ∈ w386139 s, ∀ x : RatFunc k',
      σ (algebraMap (RatFunc k') (v251379 k) x) = algebraMap (RatFunc k') (v251379 k) x := by
    intro σ hσ x
    have h : ((σ : v251379 k ≃ₐ[k] v251379 k) : v251379 k →+* v251379 k).comp φ = φ := by
      apply IsLocalization.ringHom_ext (nonZeroDivisors (Polynomial k'))
      apply Polynomial.ringHom_ext
      · intro c
        change σ (algebraMap (Polynomial k') (v251379 k) (Polynomial.C c)) =
          algebraMap (Polynomial k') (v251379 k) (Polynomial.C c)
        rw [hAC]
        exact w702938 σ hσ _ (Or.inr (w192993 c))
      · change σ (algebraMap (Polynomial k') (v251379 k) Polynomial.X) =
          algebraMap (Polynomial k') (v251379 k) Polynomial.X
        rw [w611673]
        exact w702938 σ hσ _ (Or.inl (Set.mem_insert _ _))
    exact RingHom.congr_fun h x
  have w562297 : ∀ σ ∈ w386139 s, ∀ x ∈ E, σ x = x := by
    intro σ hσ x hx
    induction hx using IntermediateField.adjoin_induction with
    | mem x hx => exact w702938 σ hσ x (Or.inl (Set.mem_insert_of_mem _ hx))
    | algebraMap x => exact w365351 σ hσ x
    | add x y _ _ hx hy => rw [map_add, hx, hy]
    | inv x _ hx => rw [map_inv₀, hx]
    | mul x y _ _ hx hy => rw [map_mul, hx, hy]
  let K : IntermediateField (RatFunc k') (v251379 k) :=
    E ⊓ separableClosure (RatFunc k') (v251379 k)
  have w075212 : K ≤ E := inf_le_left
  have : CharP (v251379 k) p := charP_of_injective_algebraMap (algebraMap k (v251379 k)).injective p
  have w779677 : ∀ c : v251379 k, (∀ σ ∈ w386139 s, σ c = c) → ∃ i : ℕ, c ^ p ^ i ∈ K := by
    intro c hc
    refine w728833 p E c (fun σ => ?_)
    let τ : v251379 k ≃ₐ[k] v251379 k := AlgEquiv.ofRingEquiv (f := σ.toRingEquiv) (fun a => by
      have ha : algebraMap k (v251379 k) a ∈ E := w931777 (algebraMap k k' a)
      exact σ.commutes ⟨_, ha⟩)
    have hτ : τ ∈ w386139 s := (mem_fixingSubgroup_iff _).2 (fun y hy => by
      rw [AlgEquiv.smul_def]
      have w716559 : y ∈ E := by
        rcases hy with hy | hy
        · rcases hy with rfl | hy
          · exact w021880
          · exact w036893 hy
        · exact w931777 ⟨y, mem_algebraicClosure_iff.2 hy⟩
      exact σ.commutes ⟨y, w716559⟩)
    exact hc τ hτ
  have : Finite s := hs.to_subtype
  have : FiniteDimensional (RatFunc k') E := IntermediateField.finiteDimensional_adjoin
    (fun x _ => (Algebra.IsAlgebraic.isAlgebraic x).isIntegral)
  have : FiniteDimensional (RatFunc k') K := FiniteDimensional.of_injective
    (IntermediateField.inclusion w075212).toLinearMap (IntermediateField.inclusion w075212).injective
  have : Algebra.IsSeparable (RatFunc k') K :=
    ⟨fun x => IsSeparable.of_algHom _ K.val (x.2.2 : IsSeparable _ _)⟩
  have w299284 : v910903 k ∈ v942309 (v910903 k) :=
    w935246 (Algebra.self_mem_adjoin_singleton k (v910903 k))
  have w858620 : v910903 k ∈ K := by
    rw [← w611673, IsScalarTower.algebraMap_apply (Polynomial k') (RatFunc k') (v251379 k)]
    exact K.algebraMap_mem _
  have w127870 : ∀ y : v251379 k, IsIntegral (Polynomial k') y → y ∈ v942309 (v910903 k) := by
    rintro y ⟨P, w022361, w595624⟩
    refine w399252 (P.map (algebraMap (Polynomial k') (v251379 k))) (w022361.map _)
      (by rw [Polynomial.eval_map]; exact w595624) ?_
    intro n
    show _ ∈ v942309 (v910903 k)
    rw [Polynomial.coeff_map, hA, Polynomial.eval₂_eq_sum_range]
    exact sum_mem (fun m _ => mul_mem (w445146 _ _) (pow_mem w299284 _))
  have w974735 : ∀ y ∈ v942309 (v910903 k), IsIntegral (Polynomial k') y := by
    rintro y ⟨P, w022361, w595624⟩
    refine w399252 (P.map (algebraMap (Algebra.adjoin k {v910903 k}) (v251379 k)))
      (w022361.map _) (by rw [Polynomial.eval_map]; exact w595624) ?_
    intro n
    rw [Polynomial.coeff_map]
    have h2 : ∀ z ∈ Algebra.adjoin k {v910903 k}, IsIntegral (Polynomial k') z := by
      intro z hz
      induction hz using Algebra.adjoin_induction with
      | mem x hx =>
        rw [Set.mem_singleton_iff] at hx
        rw [hx, ← w611673]
        exact isIntegral_algebraMap
      | algebraMap r =>
        have e : algebraMap k (v251379 k) r =
            algebraMap (Polynomial k') (v251379 k) (Polynomial.C (algebraMap k k' r)) := by
          rw [hAC]; rfl
        rw [e]
        exact isIntegral_algebraMap
      | add x y _ _ hx hy => exact hx.add hy
      | mul x y _ _ hx hy => exact hx.mul hy
    exact h2 _ (P.coeff n).2
  obtain ⟨ι, hι, g, hg, w477261⟩ := w490947 K
  refine ⟨ι, hι, g, fun x => ⟨w127870 _ (hg x).2, fun σ hσ => w562297 σ hσ _ (w075212 (hg x).1)⟩, ?_⟩
  rintro c hc ⟨j, hj⟩
  obtain ⟨i, w982931⟩ := w779677 c hc
  have hint : v910903 k ^ (j * p ^ i) * c ^ p ^ i ∈ v942309 (v910903 k) := by
    rw [pow_mul, ← mul_pow]
    exact pow_mem hj _
  obtain ⟨f, hf⟩ := w477261 _ (mul_mem (pow_mem w858620 _) w982931) (w974735 _ hint)
  refine ⟨i, j * p ^ i, f, ?_⟩
  rw [hf]
  exact Finset.sum_congr rfl (fun x _ => by rw [hA])

theorem w799866 : v766692 := by
  intro k _ p _ _ s hs
  classical
  obtain ⟨ι, _, g, hg, w418967⟩ := w434392 k p s hs
  let k' := algebraicClosure k (v251379 k)
  have w192993 : ∀ c : k', IsAlgebraic k (c : v251379 k) := fun c => mem_algebraicClosure_iff.1 c.2
  have w445146 : ∀ (u : v251379 k) (c : k'), (c : v251379 k) ∈ v942309 u := fun u c =>
    ((w192993 c).isIntegral).tower_top
  have w846707 : v910903 k ≠ 0 := by
    unfold v910903
    rw [ne_eq, map_eq_zero_iff _ (algebraMap (RatFunc k) (v251379 k)).injective]
    exact RatFunc.X_ne_zero
  have w702938 : ∀ σ ∈ w386139 s, ∀ y ∈ insert (v910903 k) s ∪ {x | IsAlgebraic k x}, σ y = y :=
    fun σ hσ y hy => by
      have := (mem_fixingSubgroup_iff _).1 hσ y hy
      rwa [AlgEquiv.smul_def] at this
  have w299284 : v910903 k ∈ v942309 (v910903 k) :=
    w935246 (Algebra.self_mem_adjoin_singleton k (v910903 k))
  have w276450 : (v910903 k)⁻¹ ∈ v942309 (v910903 k)⁻¹ :=
    w935246 (Algebra.self_mem_adjoin_singleton k (v910903 k)⁻¹)
  have w369194 : ∀ x, ∃ N : ℕ, (v910903 k)⁻¹ ^ N * g x ∈ v942309 (v910903 k)⁻¹ := fun x =>
    w212276 (inv_ne_zero w846707) (by rw [inv_inv]; exact (hg x).1)
  choose Nf w945698 using w369194
  let N := Finset.univ.sup Nf
  let v : Finset (v251379 k) :=
    (Finset.univ ×ˢ Finset.range N).image (fun xl => (v910903 k)⁻¹ ^ xl.2 * g xl.1)
  refine ⟨v, ?_⟩
  let w767388 : Submodule k' (v251379 k) :=
    { carrier := {z | ∃ a ∈ v942309 (v910903 k), ∃ a' ∈ v942309 (v910903 k)⁻¹,
        (∀ σ ∈ w386139 s, σ a = a) ∧ z - a - a' ∈ Submodule.span k' (v : Set (v251379 k))}
      add_mem' := by
        rintro w617143 w020316 ⟨a1, w350689, w317265, w440422, w400209, h1⟩ ⟨a2, w158765, a2', w996628, w238992, h2⟩
        refine ⟨a1 + a2, add_mem w350689 w158765, w317265 + a2', add_mem w440422 w996628,
          fun σ hσ => by rw [map_add, w400209 σ hσ, w238992 σ hσ], ?_⟩
        have e : w617143 + w020316 - (a1 + a2) - (w317265 + a2') = (w617143 - a1 - w317265) + (w020316 - a2 - a2') := by ring
        rw [e]
        exact add_mem h1 h2
      zero_mem' := ⟨0, zero_mem _, 0, zero_mem _, fun σ _ => map_zero σ, by simp⟩
      smul_mem' := by
        rintro c z ⟨a, ha, a', ha', hE, h⟩
        refine ⟨c • a, ?_, c • a', ?_, fun σ hσ => ?_, ?_⟩
        · rw [Algebra.smul_def]; exact mul_mem (w445146 _ c) ha
        · rw [Algebra.smul_def]; exact mul_mem (w445146 _ c) ha'
        · have h1 : σ (algebraMap k' (v251379 k) c) = algebraMap k' (v251379 k) c :=
            w702938 σ hσ _ (Or.inr (w192993 c))
          rw [Algebra.smul_def, map_mul, h1, hE σ hσ]
        · rw [← smul_sub, ← smul_sub]; exact Submodule.smul_mem _ c h }
  have w864562 : ∀ z, z ∈ w767388 ↔ ∃ a ∈ v942309 (v910903 k), ∃ a' ∈ v942309 (v910903 k)⁻¹,
      (∀ σ ∈ w386139 s, σ a = a) ∧ z - a - a' ∈ Submodule.span k' (v : Set (v251379 k)) :=
    fun z => Iff.rfl
  have hmono : ∀ x, ∀ e : ℤ, (v910903 k) ^ e * g x ∈ w767388 := by
    intro x e
    have w254376 : Nf x ≤ N := Finset.le_sup (Finset.mem_univ x)
    rcases le_or_gt 0 e with he | he
    · obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le he
      rw [zpow_natCast]
      refine (w864562 _).2 ⟨v910903 k ^ m * g x, mul_mem (pow_mem w299284 _) (hg x).1, 0, zero_mem _,
        fun σ hσ => ?_, by simp⟩
      rw [map_mul, map_pow, w702938 σ hσ _ (Or.inl (Set.mem_insert _ _)), (hg x).2 σ hσ]
    · obtain ⟨l, hl⟩ := Int.exists_eq_neg_ofNat (le_of_lt he)
      have e1 : v910903 k ^ e * g x = (v910903 k)⁻¹ ^ l * g x := by
        rw [hl, zpow_neg, zpow_natCast, inv_pow]
      rw [e1]
      rcases lt_or_ge l N with w160814 | w160814
      · refine (w864562 _).2 ⟨0, zero_mem _, 0, zero_mem _, fun σ _ => map_zero σ, ?_⟩
        rw [sub_zero, sub_zero]
        apply Submodule.subset_span
        exact Finset.mem_coe.2 (Finset.mem_image.2
          ⟨(x, l), Finset.mem_product.2 ⟨Finset.mem_univ x, Finset.mem_range.2 w160814⟩, rfl⟩)
      · refine (w864562 _).2 ⟨0, zero_mem _, (v910903 k)⁻¹ ^ l * g x, ?_, fun σ _ => map_zero σ,
          by simp⟩
        have e2 : (v910903 k)⁻¹ ^ l * g x = (v910903 k)⁻¹ ^ (l - Nf x) * ((v910903 k)⁻¹ ^ Nf x * g x) := by
          rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel (le_trans w254376 w160814)]
        rw [e2]
        exact mul_mem (pow_mem w276450 _) (w945698 x)
  have w220495 : ∀ x, ∀ J : ℕ, ∀ P : Polynomial k',
      ((v910903 k) ^ J)⁻¹ * P.eval₂ (algebraMap k' (v251379 k)) (v910903 k) * g x ∈ w767388 := by
    intro x J P
    induction P using Polynomial.induction_on' with
    | add P Q hP hQ => rw [Polynomial.eval₂_add, mul_add, add_mul]; exact add_mem hP hQ
    | monomial n c =>
      have e : ((v910903 k) ^ J)⁻¹ * (Polynomial.monomial n c).eval₂ (algebraMap k' (v251379 k))
          (v910903 k) * g x = c • ((v910903 k) ^ ((n : ℤ) - J) * g x) := by
        rw [Polynomial.eval₂_monomial, zpow_sub₀ w846707, zpow_natCast, zpow_natCast,
          Algebra.smul_def, div_eq_mul_inv]
        ring
      rw [e]
      exact w767388.smul_mem c (hmono x _)
  intro y hy y' hy' hfix
  obtain ⟨j, hj⟩ := w212276 w846707 hy'
  have hj' : v910903 k ^ j * (y - y') ∈ v942309 (v910903 k) := by
    rw [mul_sub]
    exact sub_mem (mul_mem (pow_mem w299284 _) hy) hj
  obtain ⟨i, J, f, hsum⟩ := w418967 (y - y') hfix ⟨j, hj'⟩
  have w732933 : (y - y') ^ p ^ i ∈ w767388 := by
    have e : (y - y') ^ p ^ i = ((v910903 k) ^ J)⁻¹ * (v910903 k ^ J * (y - y') ^ p ^ i) := by
      rw [← mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ w846707), one_mul]
    rw [e, hsum, Finset.mul_sum]
    exact sum_mem (fun x _ => by rw [← mul_assoc]; exact w220495 x J (f x))
  obtain ⟨a, ha, a', ha', w741467, w477261⟩ := (w864562 _).1 w732933
  exact ⟨i, a, ha, a', ha', w741467, w477261⟩

end w439130.w611278.w732448
