import Mathlib.LinearAlgebra.Matrix.FiniteDimensional
import Mathlib.RingTheory.MvPolynomial.IrreducibleQuadratic
import Mathlib.RingTheory.TotallySplit
import P.M79665

section

open Module
noncomputable section
namespace w403962.v310521

variable {k : Type} [Field k]

theorem w420871 {R S : Type} [CommRing R] [IsDomain R]
    [CommRing S] [IsDomain S] [Algebra k R]
    [Algebra k S] (φ : R →ₐ[k] S) (h : Function.Surjective φ) (h' : ¬ Function.Injective φ) :
    Algebra.trdeg k S + 1 ≤ Algebra.trdeg k R := by
  obtain ⟨s, hs⟩ := exists_isTranscendenceBasis k S
  choose l hl using h
  have hc : φ ∘ (fun i : s => l i) = ((↑) : s → S) := funext fun i => hl i
  have hx : AlgebraicIndependent k (fun i : s => l i) :=
    AlgebraicIndependent.of_comp φ (by rw [hc]; exact hs.1)
  obtain ⟨a, ha, ha0⟩ : ∃ a, φ a = 0 ∧ a ≠ 0 := by
    by_contra hn
    apply h'
    rw [injective_iff_map_eq_zero]
    intro a ha
    by_contra h0
    exact hn ⟨a, ha, h0⟩
  have ht : Transcendental (Algebra.adjoin k (Set.range fun i : s => l i)) a := by
    intro w789970
    obtain ⟨r, hr, c, hc'⟩ := w789970.exists_nonzero_dvd (mem_nonZeroDivisors_of_ne_zero ha0)
    obtain ⟨r, hm⟩ := r
    have hm' := hm
    rw [Algebra.adjoin_range_eq_range_aeval] at hm'
    obtain ⟨p, hp⟩ := hm'
    have hp : MvPolynomial.aeval (fun i : s => l i) p = r := hp
    have hc' : r = a * c := hc'
    have h1 : φ r = 0 := by rw [hc', map_mul, ha, zero_mul]
    have h2 : MvPolynomial.aeval ((↑) : s → S) p = 0 := by
      rw [← h1, ← hp, ← AlgHom.comp_apply, MvPolynomial.comp_aeval]
      simp only [hl]
    have h3 : p = 0 := (injective_iff_map_eq_zero _).1
      (algebraicIndependent_iff_injective_aeval.1 hs.1) p h2
    apply hr
    apply Subtype.ext
    show r = 0
    rw [← hp, h3, map_zero]
  have h4 := ((hx.option_iff_transcendental a).2 ht).cardinalMk_le_trdeg
  rwa [Cardinal.mk_option, hs.cardinalMk_eq_trdeg] at h4

theorem w726996 {R : Type} [CommRing R] [Algebra k R] {p q : Ideal R}
    [p.IsPrime] [q.IsPrime]
    (h : p < q) : Algebra.trdeg k (R ⧸ q) + 1 ≤ Algebra.trdeg k (R ⧸ p) := by
  refine w420871 (Ideal.Quotient.factorₐ k h.le) ?_ ?_
  · intro x
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
    exact ⟨Ideal.Quotient.mk _ x, rfl⟩
  · intro hi
    obtain ⟨x, hq, hp⟩ := SetLike.exists_of_lt h
    apply hp
    rw [← Ideal.Quotient.eq_zero_iff_mem]
    apply (injective_iff_map_eq_zero _).1 hi
    exact Ideal.Quotient.eq_zero_iff_mem.2 hq

theorem w575077 {σ : Type} [Fintype σ] {g : MvPolynomial σ k}
    (hg : Prime g) :
    Algebra.trdeg k (MvPolynomial σ k ⧸ Ideal.span {g}) + 1 = Fintype.card σ := by
  classical
  have : (Ideal.span {g}).IsPrime := (Ideal.span_singleton_prime hg.ne_zero).2 hg
  apply le_antisymm
  · have h := w420871 (Ideal.Quotient.mkₐ k
      (Ideal.span {g})) (Ideal.Quotient.mkₐ_surjective k _) (by
      intro hi
      apply hg.ne_zero
      apply (injective_iff_map_eq_zero _).1 hi
      exact Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton_self g))
    simpa using h
  · obtain ⟨i, hi⟩ : g.vars.Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro h
      rw [MvPolynomial.vars_eq_empty_iff_eq_C] at h
      apply hg.not_isUnit
      rw [h]
      refine IsUnit.map _ (Ne.isUnit fun h0 => hg.ne_zero ?_)
      rw [h, h0, map_zero]
    have hx : AlgebraicIndependent k (fun j : {j // j ≠ i} =>
        Ideal.Quotient.mkₐ k (Ideal.span {g}) (MvPolynomial.X j.1)) := by
      rw [algebraicIndependent_iff]
      intro p hp
      have h1 : Ideal.Quotient.mkₐ k (Ideal.span {g}) (MvPolynomial.rename Subtype.val p) = 0 := by
        rw [← hp, ← AlgHom.comp_apply]
        congr 1
        ext j
        simp
      obtain ⟨c, hc⟩ := Ideal.mem_span_singleton.1 (Ideal.Quotient.eq_zero_iff_mem.1 h1)
      by_contra h0
      have h2 : MvPolynomial.rename (Subtype.val : {j // j ≠ i} → σ) p ≠ 0 := fun h =>
        h0 ((injective_iff_map_eq_zero _).1
          (MvPolynomial.rename_injective _ Subtype.val_injective) p h)
      have h3 : i ∈ (MvPolynomial.rename (Subtype.val : {j // j ≠ i} → σ) p).vars := by
        rw [MvPolynomial.mem_vars_iff_degreeOf_ne_zero] at hi ⊢
        rw [hc] at h2 ⊢
        rw [MvPolynomial.degreeOf_mul_eq (left_ne_zero_of_mul h2) (right_ne_zero_of_mul h2)]
        omega
      obtain ⟨j, -, hj⟩ := MvPolynomial.mem_vars_rename _ _ h3
      exact j.2 hj
    have h4 := hx.cardinalMk_le_trdeg
    have h5 : (Fintype.card σ : Cardinal) = Cardinal.mk {j // j ≠ i} + 1 := by
      rw [← Cardinal.mk_option, ← Cardinal.mk_fintype]
      exact (Equiv.optionSubtypeNe i).symm.cardinal_eq
    rw [h5]
    gcongr

theorem w302703 {σ : Type} [Fintype σ]
    (p : Ideal (MvPolynomial σ k)) [p.IsPrime]
    (h0 : p ≠ ⊥) (h : (Fintype.card σ : Cardinal) ≤ Algebra.trdeg k (MvPolynomial σ k ⧸ p) + 1) :
    ∃ g, Prime g ∧ p = Ideal.span {g} := by
  obtain ⟨g, hgp, hg⟩ := Ideal.IsPrime.exists_mem_prime_of_ne_bot (inferInstance : p.IsPrime) h0
  refine ⟨g, hg, ?_⟩
  have : (Ideal.span {g}).IsPrime := (Ideal.span_singleton_prime hg.ne_zero).2 hg
  have hle : Ideal.span {g} ≤ p := (Ideal.span_singleton_le_iff_mem _).2 hgp
  by_contra w713276
  have h1 := w726996 (k := k) (lt_of_le_of_ne hle (Ne.symm w713276))
  have h2 := w575077 hg
  have h3 : Algebra.trdeg k (MvPolynomial σ k ⧸ Ideal.span {g}) < Cardinal.aleph0 :=
    trdeg_lt_aleph0_of_finiteType
  obtain ⟨m, hm⟩ := Cardinal.lt_aleph0.1 h3
  rw [← h2, hm] at h
  rw [hm] at h1
  have h4 := h.trans h1
  norm_cast at h4
  omega

end w403962.v310521

end

end

namespace w403962.v310521

open MvPolynomial Matrix
section
variable {K Ω ι : Type} [Field K] [Field Ω] [Algebra K Ω]

theorem w545399 {I : Ideal (MvPolynomial ι K)} (p : I.IsPrime) :
    ∃ (Ω : Type) (_ : Field Ω) (_ : Algebra K Ω)
    (a : ι → Ω), (∀ Q, aeval a Q = 0 ↔ Q ∈ I) ∧
      Algebra.IsAlgebraic (Algebra.adjoin K (Set.range a)) Ω := by
  let A := MvPolynomial ι K ⧸ I
  let φ : MvPolynomial ι K →ₐ[K] FractionRing A :=
    (IsScalarTower.toAlgHom K A (FractionRing A)).comp (Ideal.Quotient.mkₐ K I)
  have e : aeval (fun i => φ (X i)) = φ := (aeval_unique φ).symm
  refine ⟨FractionRing A, inferInstance, inferInstance, fun i => φ (X i), fun Q => ?_,
    ⟨fun z => ?_⟩⟩
  · rw [e]
    exact (map_eq_zero_iff _ (IsFractionRing.injective A (FractionRing A))).trans
      Ideal.Quotient.eq_zero_iff_mem
  · obtain ⟨u, v, -, rfl⟩ := IsFractionRing.div_surjective A z
    have m : ∀ u : A, IsAlgebraic (Algebra.adjoin K (Set.range fun i => φ (X i)))
        (algebraMap A (FractionRing A) u) := fun u => by
      obtain ⟨u, rfl⟩ := Ideal.Quotient.mk_surjective u
      refine isAlgebraic_algebraMap (R := Algebra.adjoin K (Set.range fun i => φ (X i))) ⟨_, ?_⟩
      rw [Algebra.adjoin_range_eq_range_aeval, e]
      exact ⟨u, rfl⟩
    rw [div_eq_mul_inv]
    exact (m u).mul (m v).inv

theorem w306142 [Fintype ι] (a : ι →
    Ω) [Algebra.IsAlgebraic (Algebra.adjoin K (Set.range a)) Ω] :
    ∃ (s : ℕ) (y : Fin s → ι), s ≤ Fintype.card ι ∧ AlgebraicIndependent K (a ∘ y) ∧
      Algebra.trdeg K Ω = s := by
  obtain ⟨t, ht, b⟩ := exists_isTranscendenceBasis_subset (R := K) (Set.range a)
  have : Fintype t := ((Set.finite_range a).subset ht).fintype
  choose c hc using fun u : t => ht u.2
  let e := (Fintype.equivFin t).symm
  have i : AlgebraicIndependent K (a ∘ c ∘ e) := by
    convert b.1.comp e e.injective using 1
    exact funext fun j => hc _
  refine ⟨_, c ∘ e, ?_, i, by rw [← b.cardinalMk_eq_trdeg, Cardinal.mk_fintype]⟩
  simpa using Fintype.card_le_of_injective _ i.injective.of_comp

theorem w573465 {s N : ℕ} (h : Algebra.trdeg K Ω = s) (l : s < N) (z : Fin N →
    Ω) :
    ∃ Q : MvPolynomial (Fin N) K, Q ≠ 0 ∧ aeval z Q = 0 := by
  by_contra! c
  have := (algebraicIndependent_iff.2 fun Q e => by_contra fun d => c Q d e).cardinalMk_le_trdeg
  rw [h, Cardinal.mk_fin, Nat.cast_le] at this
  omega

theorem w371726 {O : ValuationSubring Ω} (o : ∀ c,
    algebraMap K Ω c ∈ O) {u : ι → Ω} {t : ι → K}
    (h : ∀ j, O.valuation (u j - algebraMap K Ω (t j)) < 1) {g : MvPolynomial ι K}
      (e : aeval u g = 0) :
    eval t g = 0 := by
  have c : ∀ c, O.valuation (algebraMap K Ω c) ≤ 1 := fun c => (O.valuation_le_one_iff _).2 (o c)
  have k : ∀ g : MvPolynomial ι K, O.valuation (aeval u g - algebraMap K Ω (eval t g)) < 1 :=
    fun g => by
    induction g using MvPolynomial.induction_on with
    | C a => simp
    | add p q hp hq =>
      rw [map_add, map_add, map_add, add_sub_add_comm]
      exact O.valuation.map_add_lt hp hq
    | mul_X p j hp =>
      have u1 : O.valuation (u j) ≤ 1 := by simpa using O.valuation.map_add_le (h j).le (c (t j))
      rw [map_mul, map_mul, map_mul, aeval_X, eval_X,
        show ∀ a b a' b' : Ω, a * b - a' * b' = b * (a - a') + a' * (b - b') from fun _ _ _ _ => by
          ring]
      refine O.valuation.map_add_lt ?_ ?_ <;> rw [map_mul]
      · exact (mul_le_of_le_one_left' u1).trans_lt hp
      · exact (mul_le_of_le_one_left' (c _)).trans_lt (h j)
  by_contra z
  have w456038 := k g
  rw [e, zero_sub, Valuation.map_neg] at w456038
  have := (mul_le_of_le_one_left' (c (eval t g)⁻¹)).trans_lt w456038
  rw [← map_mul, ← map_mul, inv_mul_cancel₀ z, map_one, map_one] at this
  exact this.false

theorem w906635 {b : ι → Ω} {c : ι → K} (h : ∀ Q, aeval b Q = 0 →
    eval c Q = 0) :
    ∃ O : ValuationSubring Ω, (∀ c, algebraMap K Ω c ∈ O) ∧
      ∀ j, O.valuation (b j - algebraMap K Ω (c j)) < 1 := by
  let φ : MvPolynomial ι K →+* Ω := (aeval b).toRingHom
  obtain ⟨O, h1, h2⟩ :=
    ((RingHom.ker (eval c)).map φ.rangeRestrict).image_subset_nonunits_valuationSubring (by
    intro e
    obtain ⟨Q, q, e⟩ := (Ideal.mem_map_iff_of_surjective _ φ.rangeRestrict_surjective).1
      ((Ideal.eq_top_iff_one _).1 e)
    have := h (Q - 1) (by rw [map_sub, map_one, sub_eq_zero]; exact congrArg Subtype.val e)
    rw [map_sub, RingHom.mem_ker.1 q] at this
    simp at this)
  refine ⟨O, fun a => h1 ⟨C a, aeval_C b a⟩, fun j => O.mem_nonunits_iff.1 (h2
    ⟨_, Ideal.mem_map_of_mem _ (x := X j - C (c j)) (by simp [RingHom.mem_ker]), by
      change aeval b (X j - C (c j)) = _
      simp⟩)⟩

theorem w185801 [Infinite K] {s N : ℕ} (h : Algebra.trdeg K Ω = s) (l : s < N)
    (e : Fin (N + 1) → Ω) :
    ∃ t : Fin N → K, ∀ O : ValuationSubring Ω, (∀ c, algebraMap K Ω c ∈ O) → e 0 ≠ 0 →
      ¬ ∀ j, O.valuation (e j.succ - t j • e 0) < O.valuation (e 0) := by
  obtain ⟨g, w586492, hg⟩ := w573465 h l fun j => e j.succ / e 0
  obtain ⟨t, ht⟩ : ∃ t, eval t g ≠ 0 := by
    by_contra! c
    exact w586492 (MvPolynomial.funext fun t => by simpa using c t)
  refine ⟨t, fun O o z k => ht (w371726 o (fun j => ?_) hg)⟩
  rw [show e j.succ / e 0 - algebraMap K Ω (t j) = (e j.succ - t j • e 0) / e 0 by
    rw [Algebra.smul_def]; field_simp, map_div₀]
  exact (div_lt_one₀ (zero_lt_iff.2 ((map_ne_zero _).2 z))).2 (k j)

theorem w096424 [Infinite K] {V : Type}
    [AddCommGroup V] [Module K V] (b : V →ₗ[K] Ω) (c : V →ₗ[K] K) {s : ℕ}
    (h : Algebra.trdeg K Ω = s) (r : ∀ L : Fin (s + 1) → V,
      Algebra.IsAlgebraic (Algebra.adjoin K (Set.range (b ∘ L))) Ω → ∀ Q, aeval (b ∘ L) Q = 0 →
        eval (c ∘ L) Q = 0)
    (m : ℕ) (L : Fin (s + 1 + m) →
      V) (a : Algebra.IsAlgebraic (Algebra.adjoin K (Set.range (b ∘ L))) Ω) :
    ∃ O : ValuationSubring Ω, (∀ c, algebraMap K Ω c ∈ O) ∧
      ∀ j, O.valuation (b (L j) - algebraMap K Ω (c (L j))) < 1 := by
  induction m with
  | zero => exact w906635 (r L a)
  | succ m ih =>
    let e : V →ₗ[K] Ω := b - Algebra.linearMap K Ω ∘ₗ c
    have he : ∀ v, e v = b v - algebraMap K Ω (c v) := fun _ => rfl
    obtain ⟨t, ht⟩ := w185801 (N := s + 1 + m) h (by omega) fun j => e (L j)
    let L' : Fin (s + 1 + m) → V := fun j => L (Fin.succ j) - t j • L 0
    have hL : ∀ j, e (L' j) = e (L (Fin.succ j)) - t j • e (L 0) :=
      fun j => by rw [map_sub, map_smul]
    let R := Algebra.adjoin K (Set.range (b ∘ L'))
    have m1 : ∀ j, b (L' j) ∈ R := fun j => Algebra.subset_adjoin ⟨j, rfl⟩
    have i0 : IsAlgebraic R (e (L 0)) := by
      have h1 : e (L 0) ∈ (integralClosure (Subring.closure (R : Set Ω)) Ω).toSubring := by
        rw [← iInf_valuationSubring_superset, Subring.mem_iInf]
        rintro ⟨O, hO⟩
        by_contra d
        refine ht O (fun c => hO (R.algebraMap_mem c)) (fun z => d (z ▸ zero_mem _)) fun j => ?_
        rw [← hL]
        exact ((O.valuation_le_one_iff _).2 (hO (sub_mem (m1 j) (R.algebraMap_mem _)))).trans_lt
          (not_le.1 fun q => d ((O.valuation_le_one_iff _).1 q))
      rw [show Subring.closure (R : Set Ω) = R.toSubring from Subring.closure_eq R.toSubring] at h1
      exact (show IsIntegral R _ from h1).isAlgebraic
    have k : ∀ z ∈ R, IsAlgebraic R z := fun z hz => isAlgebraic_algebraMap (R := R) ⟨z, hz⟩
    have w674330 : IsAlgebraic R (b (L 0)) := by
      simpa [he] using i0.add (k _ (R.algebraMap_mem (c (L 0))))
    obtain ⟨O, o, hO⟩ :=
      ih L' ⟨fun z => IsAlgebraic.adjoin_of_forall_isAlgebraic (s := Set.range (b ∘ L)) (by
      rintro _ ⟨⟨j, rfl⟩, -⟩
      refine Fin.cases (n := s + 1 + m) w674330 (fun j => ?_) j
      simpa [L', ← Algebra.smul_def] using (k _ (m1 j)).add ((k _ (R.algebraMap_mem (t j))).mul w674330))
      (a.isAlgebraic z)⟩
    have v0 : O.valuation (e (L 0)) < 1 := by
      by_contra! d
      refine ht O o (fun z => ?_) fun j => ?_
      · simp [z] at d
      · rw [← hL]; exact (hO j).trans_le d
    refine ⟨O, o, fun j => Fin.cases (n := s + 1 + m) v0 (fun j => ?_) j⟩
    rw [← he, ← sub_add_cancel (e _) (t j • e (L 0)), ← hL]
    refine O.valuation.map_add_lt (hO j) ?_
    rw [Algebra.smul_def, map_mul]
    exact (mul_le_of_le_one_left' ((O.valuation_le_one_iff _).2 (o _))).trans_lt v0

theorem w361118 {s : ℕ} (h : Algebra.trdeg K Ω = s) {b : Fin (s + 1) →
    Ω}
    (a : Algebra.IsAlgebraic (Algebra.adjoin K (Set.range b)) Ω) :
    ∃ g : MvPolynomial (Fin (s + 1)) K, ∀ Q, aeval b Q = 0 ↔ g ∣ Q := by
  obtain ⟨s', y, -, i, e⟩ := w306142 (K := K) b
  obtain rfl : s = s' := Nat.cast_injective (h.symm.trans e)
  obtain ⟨Q, q0, q⟩ := w573465 h s.lt_succ_self b
  have := RingHom.ker_isPrime (aeval (R := K) b)
  have i' : AlgebraicIndependent K fun j => Ideal.Quotient.mk (RingHom.ker (aeval (R := K) b))
    (X (y j)) := by
    refine AlgebraicIndependent.of_comp (Ideal.kerLiftAlg (aeval (R := K) b)) ?_
    convert i using 1
    funext j
    simp
  obtain ⟨g, -, hg⟩ :=
    w302703 (RingHom.ker (aeval (R := K) b))
    (fun z => q0 (by simpa [z] using (RingHom.mem_ker.2 q))) (by
      have := i'.cardinalMk_le_trdeg
      rw [Cardinal.mk_fin] at this
      rw [Fintype.card_fin, Nat.cast_succ]
      exact add_le_add this le_rfl)
  exact ⟨g, fun Q => by rw [← Ideal.mem_span_singleton, ← hg, RingHom.mem_ker]⟩

theorem w692635 {σ : Type} {z : σ → MvPolynomial ι K} (h : ∀ j,
    (z j).totalDegree ≤ 1) (g : MvPolynomial σ K) :
    (aeval z g).totalDegree ≤ g.totalDegree := by
  rw [aeval_def, eval₂_eq]
  refine totalDegree_finsetSum_le fun d hd => (totalDegree_mul _ _).trans ?_
  rw [algebraMap_eq, totalDegree_C, zero_add]
  refine (totalDegree_finsetProd _ _).trans (le_trans ?_ (le_totalDegree hd))
  exact Finset.sum_le_sum fun j _ => (totalDegree_pow _ _).trans (by
    simpa using Nat.mul_le_mul_left _ (h j))

end

theorem w118980 {K ι : Type} [Field K] [Infinite K] [Fintype ι]
    {I : Ideal (MvPolynomial ι K)} (p : I.IsPrime)
    {s n : ℕ} (w811293 : 1 ≤ n) (y : Fin s → MvPolynomial ι K) (i : ∀ Q : MvPolynomial (Fin s) K,
      aeval y Q ∈ I → Q = 0)
    (r : ∀ L : Fin (s + 1) → ι → K, ∃ Q : MvPolynomial (Fin (s + 1)) K, Q ≠ 0 ∧ Q.totalDegree ≤ n ∧
      aeval (fun j => ∑ i, C (L j i) * X i : _ → MvPolynomial ι K) Q ∈ I) {x : ι → K}
    (h : ∀ Q ∈ I, Q.totalDegree ≤ n → eval x Q = 0) : ∀ Q ∈ I, eval x Q = 0 := by
  classical
  obtain ⟨Ω, _, _, a, ha, al⟩ := w545399 p
  obtain ⟨s', y', -, i', e⟩ := w306142 (K := K) a
  have cmp : ∀ {σ : Type} (z : σ → MvPolynomial ι K) (Q : MvPolynomial σ K),
      aeval a (aeval z Q) = aeval (fun j => aeval a (z j)) Q := fun z Q => by
    rw [← comp_aeval]; rfl
  have lin : ∀ l : ι → K, aeval a (∑ i, C (l i) * X i) = Fintype.linearCombination K a l :=
    fun l => by
    simp [Fintype.linearCombination_apply, Algebra.smul_def]
  have one : ∀ i, Fintype.linearCombination K a (Pi.single i 1) = a i := fun i => by
    simp [Fintype.linearCombination_apply_single]
  obtain rfl : s = s' := by
    refine le_antisymm ?_ (not_lt.1 fun l => ?_)
    · have := (algebraicIndependent_iff.2 fun Q q =>
        i Q ((ha _).1 ((cmp y Q).trans q))).cardinalMk_le_trdeg
      rwa [e, Cardinal.mk_fin, Nat.cast_le] at this
    · obtain ⟨Q, q0, -, q⟩ := r fun j => Pi.single (y' (j.castLE l)) 1
      rw [← ha, cmp] at q
      simp only [lin, one] at q
      exact q0 (algebraicIndependent_iff.1 (i'.comp _ (Fin.castLE_injective l)) Q q)
  let u := (Fintype.equivFin ι).symm
  obtain ⟨O, o, hO⟩ :=
    w096424 (Fintype.linearCombination K a)
    (Fintype.linearCombination K x) e (fun L al Q q => by
    obtain ⟨g, hg⟩ := w361118 e al
    obtain ⟨Q₀, q0, d, w087246⟩ := r L
    rw [← ha, cmp] at w087246
    simp only [lin] at w087246
    have h1 := h (aeval (fun j => ∑ i, C (L j i) * X i) g) (by
      rw [← ha, cmp]
      simp only [lin]
      exact (hg g).2 dvd_rfl) ((w692635 (fun j =>
        totalDegree_finsetSum_le fun i _ =>
        (totalDegree_mul _ _).trans (by simp)) g).trans
          ((totalDegree_le_of_dvd_of_isDomain ((hg _).1 w087246) q0).trans d))
    obtain ⟨w, rfl⟩ := (hg Q).1 q
    rw [map_mul, mul_eq_zero]
    left
    rw [← h1, ← coe_aeval_eq_eval, ← coe_aeval_eq_eval]
    change aeval _ g = (aeval x).comp (aeval _) g
    rw [comp_aeval]
    refine congrArg (fun z => aeval z g) (funext fun j => ?_)
    simp [Fintype.linearCombination_apply]) (Fintype.card ι)
    (Fin.append 0 fun j => Pi.single (u j) 1) ⟨fun z =>
      IsAlgebraic.adjoin_of_forall_isAlgebraic (s := Set.range a) (by
      rintro _ ⟨⟨j, rfl⟩, n⟩
      exact (n ⟨Fin.natAdd _ (u.symm j), by simp [one]⟩).elim) (al.isAlgebraic z)⟩
  refine fun Q q => w371726 o (fun j => ?_) ((ha Q).2 q)
  simpa [Fintype.linearCombination_apply_single] using hO (Fin.natAdd _ (u.symm j))

theorem w539851 {K ι : Type} [Field K] [Fintype ι]
    {I : Ideal (MvPolynomial ι K)} (p : I.IsPrime) :
    ∃ (s : ℕ) (y : Fin s → ι), s ≤ Fintype.card ι ∧ (∀ Q, rename y Q ∈ I → Q = 0) ∧
      ∀ z : Fin (s + 1) → MvPolynomial ι K, ∃ Q : MvPolynomial (Fin (s + 1)) K, Q ≠ 0 ∧
        aeval z Q ∈ I := by
  obtain ⟨Ω, _, _, a, ha, al⟩ := w545399 p
  obtain ⟨s, y, l, i, e⟩ := w306142 (K := K) a
  refine ⟨s, y, l, fun Q q => algebraicIndependent_iff.1 i Q (by rw [← aeval_rename, ha]; exact q),
    fun z => ?_⟩
  obtain ⟨Q, q0, q⟩ := w573465 e s.lt_succ_self fun j => aeval a (z j)
  refine ⟨Q, q0, (ha _).1 ?_⟩
  rw [← comp_aeval] at q
  exact q

variable {κ E : Type} [Fintype κ] [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]

theorem w096302 {S : (κ → ℂ) → Prop} {x : κ → ℂ} (h : ∀ᶠ y in nhds x,
    S y) {Q : MvPolynomial κ ℂ}
    (k : ∀ y, S y → eval y Q = 0) : Q = 0 := by
  have := (AnalyticOnNhd.eval_continuousLinearMap (ContinuousLinearMap.id ℂ (κ → ℂ))
    Q).eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ (Set.mem_univ x)
      (h.mono k)
  exact MvPolynomial.funext fun y => this (Set.mem_univ y)

theorem w139693 {U : Set E} (o : IsOpen U) (c : IsPreconnected U)
    (n : U.Nonempty) {f : E → κ → ℂ}
    (a : AnalyticOnNhd ℂ f U) : ∃ I : Ideal (MvPolynomial κ ℂ), I.IsPrime ∧
      ∀ Q, Q ∈ I ↔ ∀ u ∈ U, eval (f u) Q = 0 := by
  have w464246 : ∀ Q : MvPolynomial κ ℂ, AnalyticOnNhd ℂ (fun u => eval (f u) Q) U := fun Q =>
    .aeval_mvPolynomial (fun i => analyticOnNhd_pi_iff.1 a i) Q
  refine ⟨⨅ u ∈ U, RingHom.ker (eval (f u)), ⟨fun t => ?_, fun {P Q} m => ?_⟩, fun Q => by simp⟩
  · obtain ⟨u, hu⟩ := n
    simpa using (by simpa using (Ideal.eq_top_iff_one _).1 t : ∀ u ∈ U, False) u hu
  · simp only [Submodule.mem_iInf, RingHom.mem_ker, map_mul, mul_eq_zero] at m ⊢
    refine or_iff_not_imp_left.2 fun t => ?_
    push Not at t
    obtain ⟨u, hu, t⟩ := t
    refine (w464246 Q).eqOn_zero_of_preconnected_of_eventuallyEq_zero c hu ?_
    filter_upwards [o.mem_nhds hu, (w464246 P u hu).continuousAt.eventually_ne t] with w h1 h2
    exact (m w h1).resolve_left h2

theorem w181414 {f : E → κ →
    ℂ} {u : E} (a : AnalyticAt ℂ f u) (i : Function.Injective (fderiv ℂ f u)) :
    ∃ y : Fin (Module.finrank ℂ E) → κ, ∀ Q, (∀ᶠ w in nhds u, eval (f w) (rename y Q) = 0) →
      Q = 0 := by
  let φ : κ → Module.Dual ℂ E := fun k => LinearMap.proj k ∘ₗ (fderiv ℂ f u : E →ₗ[ℂ] κ → ℂ)
  obtain ⟨τ, y, hy, sp, li⟩ := exists_linearIndependent' ℂ φ
  have : Fintype τ := .ofInjective y hy
  have inj : ∀ w, (∀ t, φ (y t) w = 0) → w = 0 :=
    fun w h => (injective_iff_map_eq_zero _).1 i w (funext fun k => by
    have : Submodule.span ℂ (Set.range (φ ∘ y)) ≤ LinearMap.ker (Module.Dual.eval ℂ E w) :=
      Submodule.span_le.2 (by rintro _ ⟨t, rfl⟩; exact h t)
    exact this (sp.ge (Submodule.subset_span ⟨k, rfl⟩)))
  have cd : Fintype.card τ = Module.finrank ℂ E := le_antisymm
    (li.fintype_card_le_finrank.trans_eq Subspace.dual_finrank_eq) (by
      simpa using LinearMap.finrank_le_finrank_of_injective (f := LinearMap.pi fun t => φ (y t))
        ((injective_iff_map_eq_zero _).2 fun w h => inj w (congrFun h)))
  let e := (Fintype.equivFinOfCardEq cd).symm
  let T : (κ → ℂ) →L[ℂ] Fin (Module.finrank ℂ E) → ℂ :=
    ContinuousLinearMap.pi fun j => ContinuousLinearMap.proj (y (e j))
  have : CompleteSpace E := FiniteDimensional.complete ℂ E
  have mp := (T.hasStrictFDerivAt.comp u a.hasStrictFDerivAt).map_nhds_eq_of_surj
    (LinearMap.range_eq_top.2
    ((LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by simp)).1
      ((injective_iff_map_eq_zero _).2 fun w h => inj w fun t => by
        obtain ⟨j, rfl⟩ := e.surjective t
        exact congrFun h j)))
  refine ⟨y ∘ e, fun Q q => w096302 (S := fun z =>
    eval z Q = 0) (x := T (f u)) ?_ fun _ h => h⟩
  rw [← mp, Filter.eventually_map]
  exact q.mono fun w h => by rwa [eval_rename] at h

end w403962.v310521
