module
public import P.M62682
public import P.M62933
public import P.M97562
public import P.M61779
public import P.M88567
public import P.M51492

@[expose] public section

noncomputable section

namespace w439130.w611278

open MvPolynomial

section Dimension

private theorem w148934 (R A : Type*) [CommRing R] [CommRing A] [Algebra R A]
    [Algebra.IsIntegral R A] : ringKrullDim A ≤ ringKrullDim R :=
  Order.krullDim_le_of_strictMono (fun P : PrimeSpectrum A => (⟨P.asIdeal.under R, inferInstance⟩ : PrimeSpectrum R))
    fun _ _ hPQ => Ideal.IsIntegral.under_lt_under (R := R) hPQ

private theorem w301030 (R A : Type*) [CommRing R] [CommRing A]
    [Algebra R A] [Algebra.IsIntegral R A] (h : Function.Injective (algebraMap R A)) :
    ringKrullDim R ≤ ringKrullDim A := by
  refine iSup_le fun l => ?_
  obtain ⟨Q, -, hQ, hQl⟩ := Ideal.exists_ideal_over_prime_of_isIntegral (S := A) l.head.asIdeal ⊥
    (Ideal.comap_bot_le_of_injective _ h)
  have : Q.LiesOver l.head.asIdeal := ⟨hQl.symm⟩
  obtain ⟨L, hlen, -, -⟩ := Ideal.exists_ltSeries_of_hasGoingUp l Q
  rw [← hlen]
  exact Order.LTSeries.length_le_krullDim L

private theorem w017535 (k A : Type) [Field k] [CommRing A] [Nontrivial A] [Algebra k A]
    [Algebra.FiniteType k A] {m : ℕ} (h : Algebra.trdeg k A ≤ m) : ringKrullDim A ≤ m := by
  obtain ⟨s, φ, hinj, hint⟩ := exists_integral_inj_algHom_of_fg k A
  let : Algebra (MvPolynomial (Fin s) k) A := φ.toRingHom.toAlgebra
  have : Algebra.IsIntegral (MvPolynomial (Fin s) k) A := ⟨hint⟩
  have hs : s ≤ m := by
    have hx := (MvPolynomial.algebraicIndependent_X (Fin s) k).map' hinj
    have := hx.cardinalMk_le_trdeg.trans h
    simpa using this
  calc ringKrullDim A ≤ ringKrullDim (MvPolynomial (Fin s) k) := w148934 _ _
    _ = s := by
      rw [MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite, ringKrullDim_eq_zero_of_field]
      simp
    _ ≤ m := by exact_mod_cast hs

private theorem w657854 (k A : Type) [Field k] [CommRing A] [IsDomain A] [Algebra k A]
    [Algebra.FiniteType k A] {m : ℕ} (h : (m : Cardinal) ≤ Algebra.trdeg k A) :
    (m : WithBot ℕ∞) ≤ ringKrullDim A := by
  obtain ⟨s, φ, hinj, hint⟩ := exists_integral_inj_algHom_of_fg k A
  let : Algebra (MvPolynomial (Fin s) k) A := φ.toRingHom.toAlgebra
  have : Algebra.IsIntegral (MvPolynomial (Fin s) k) A := ⟨hint⟩
  have : IsScalarTower k (MvPolynomial (Fin s) k) A :=
    IsScalarTower.of_algebraMap_eq fun r => (φ.commutes r).symm
  have : FaithfulSMul (MvPolynomial (Fin s) k) A := (faithfulSMul_iff_algebraMap_injective _ _).mpr hinj
  have w592256 := trdeg_add_eq (R := k) (S := MvPolynomial (Fin s) k) (A := A)
  rw [trdeg_eq_zero (R := MvPolynomial (Fin s) k) (A := A), add_zero, MvPolynomial.trdeg_of_isDomain] at w592256
  have hs : m ≤ s := by
    have := h.trans w592256.ge
    simpa using this
  calc (m : WithBot ℕ∞) ≤ s := by exact_mod_cast hs
    _ = ringKrullDim (MvPolynomial (Fin s) k) := by
      rw [MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite, ringKrullDim_eq_zero_of_field]
      simp
    _ ≤ ringKrullDim A := w301030  _ _ hinj

end Dimension

section Jacobian

variable {k L H ι : Type*} [Field k] [CommRing L] [CommRing H] [Algebra k L] [Algebra L H]
  [Algebra k H] [IsScalarTower k L H]

private theorem w936188 [Fintype ι] (D : Derivation L H H) (x : ι → H) (p : MvPolynomial ι k) :
    D (aeval x p) = ∑ i, aeval x (pderiv i p) * D (x i) := by
  classical
  induction p using MvPolynomial.induction_on with
  | C a =>
    rw [aeval_C, IsScalarTower.algebraMap_apply k L H, Derivation.map_algebraMap]
    simp
  | add p q hp hq => simp only [map_add, hp, hq, add_mul, Finset.sum_add_distrib]
  | mul_X p j hp =>
    rw [map_mul, Derivation.leibniz, hp, aeval_X]
    simp only [Derivation.leibniz, map_mul, map_add, pderiv_X, aeval_X, smul_eq_mul, add_mul,
      Finset.sum_add_distrib, Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.mul_sum]
    simp only [apply_ite (aeval x), map_zero, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    ring_nf

private theorem w953705 [CharZero k] [IsDomain H] [Fintype ι] [DecidableEq ι]
    (x : ι → H) (d : ι → Derivation L H H) (w557112 : (Matrix.of fun s t => d t (x s)).det ≠ 0) :
    AlgebraicIndependent k x := by
  rw [algebraicIndependent_iff_injective_aeval]
  refine (RingHom.injective_iff_ker_eq_bot (aeval (R := k) x).toRingHom).mpr ?_
  by_contra w713276
  have hstab : ∀ i, ∀ p ∈ RingHom.ker (aeval (R := k) x).toRingHom,
      pderiv i p ∈ RingHom.ker (aeval (R := k) x).toRingHom := by
    intro i p hp
    rw [RingHom.mem_ker] at hp ⊢
    change aeval x p = 0 at hp
    change aeval x (pderiv i p) = 0
    set J : Matrix ι ι H := Matrix.of fun s t => d t (x s) with w513829
    set v : ι → H := fun s => aeval x (pderiv s p) with w573381
    have w087302 : Matrix.vecMul v J = 0 := by
      funext t
      have h := w936188 (d t) x p
      rw [hp, map_zero] at h
      simp only [Matrix.vecMul, dotProduct, w513829, Matrix.of_apply, Pi.zero_apply, w573381]
      exact h.symm
    have h2 : J.det • v = 0 := by
      have h3 := congrArg (fun w => Matrix.vecMul w J.adjugate) w087302
      simp only [Matrix.vecMul_vecMul, Matrix.mul_adjugate, Matrix.zero_vecMul] at h3
      rwa [Matrix.vecMul_smul, Matrix.vecMul_one] at h3
    have h4 := congrFun h2 i
    simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply, mul_eq_zero] at h4
    exact h4.resolve_left w557112
  have h1 := (Ideal.eq_top_iff_one _).mp (w729997.w627929 _ hstab w713276)
  rw [RingHom.mem_ker, map_one] at h1
  exact one_ne_zero h1

end Jacobian

section w738162

variable {g : ℕ}

private theorem w738059 (d : ℕ) : w912376 d (0 : w034115 g) :=
  ⟨0, fun x => by simp⟩

private theorem w673418 : w912376 0 (1 : w034115 g) := by
  simpa using w817499 (g := g) 1

private theorem w611958 {d : ℕ} {F : w034115 g} (hF : w912376 d F) (n : ℕ) :
    w912376 (n * d) (F ^ n) := by
  induction n with
  | zero => simpa using w673418 (g := g)
  | succ n ih => rw [pow_succ, add_mul, one_mul]; exact ih.mul hF

private theorem w294989 {σ : Type*} {w : σ → ℕ} {v : σ → w034115 g}
    (w573381 : ∀ s, w912376 (w s) (v s)) (u : σ →₀ ℕ) (c : ℚ) :
    w912376 (Finsupp.weight w u) (aeval v (monomial u c)) := by
  classical
  rw [aeval_monomial, Finsupp.weight_apply, Finsupp.prod, Finsupp.sum]
  have h : w912376 (∑ i ∈ u.support, u i • w i) (∏ i ∈ u.support, v i ^ u i) := by
    induction u.support using Finset.induction_on with
    | empty => simpa using w673418 (g := g)
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.prod_insert ha]
      exact (w611958 (w573381 a) (u a)).mul ih
  have hc : w912376 0 (algebraMap ℚ (w034115 g) c) := by
    rw [IsScalarTower.algebraMap_apply ℚ ℂ (w034115 g)]
    exact w817499 _
  simpa using hc.mul h

private theorem w643272 {σ : Type*} {w : σ → ℕ} {v : σ → w034115 g}
    (w573381 : ∀ s, w912376 (w s) (v s)) {p : MvPolynomial σ ℚ} {m : ℕ}
    (hp : p.IsWeightedHomogeneous w m) : w912376 m (aeval v p) := by
  classical
  rw [p.as_sum, map_sum]
  refine Finset.sum_induction _ (w912376 m) (fun _ _ h₁ h₂ => h₁.add h₂)
    (w738059 m) ?_
  intro u hu
  rw [← hp (mem_support_iff.mp hu)]
  exact w294989 w573381 u _

private theorem w514213 {σ : Type*} (w : σ → ℕ) (p : MvPolynomial σ ℚ) :
    ∑ m ∈ p.support.image (Finsupp.weight w), weightedHomogeneousComponent w m p = p := by
  classical
  have hsub : (Function.support fun m => weightedHomogeneousComponent w m p) ⊆
      ((p.support.image (Finsupp.weight w) : Finset ℕ) : Set ℕ) := by
    intro m hm
    by_contra hmt
    exact hm (weightedHomogeneousComponent_eq_zero' m p fun d hd hdm =>
      hmt (Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨d, hd, hdm⟩)))
  rw [← finsum_eq_sum_of_support_subset _ hsub, finsum_weightedHomogeneousComponent]

private theorem w277166 {σ : Type*} {w : σ → ℕ}
    {v : σ → w034115 g} (w573381 : ∀ s, w912376 (w s) (v s)) {p : MvPolynomial σ ℚ}
    (hp : aeval v p = 0) (m : ℕ) : aeval v (weightedHomogeneousComponent w m p) = 0 := by
  classical
  set s := p.support.image (Finsupp.weight w)
  by_cases hm : m ∈ s
  · have h0 : ∑ k ∈ s, aeval v (weightedHomogeneousComponent w k p) = 0 := by
      rw [← map_sum, w514213, hp]
    exact w912376.v450144
      (fun k _ => w643272 w573381 (weightedHomogeneousComponent_isWeightedHomogeneous k p))
      h0 m hm
  · rw [weightedHomogeneousComponent_eq_zero' m p fun d hd hdm =>
      hm (Finset.mem_image.mpr ⟨d, hd, hdm⟩), map_zero]

end w738162

section Degenerate

variable {g' M : ℕ}

private theorem w042956 (s : w280324 (g' + 1) M) (j : Fin (g' + 1))
    (o : Option (w935068 (g' + 1) M)) :
    w912376 (w047570 (g' + 1) M o) (w655594 M j (w905293 s (X o))) := by
  cases o with
  | none =>
    simpa [w905293, w655594, w047570] using w817499 (g := g') (w794249 M)
  | some a =>
    have h1 : w912376 0 (algebraMap ℂ (w034115 g') (w794249 M) ^ (s.2 a : ℕ)) := by
      rw [← map_pow]
      exact w817499 _
    have h2 : w912376 1 (if ((s.1 a).1 j : ℕ) = 0 then w252331 M ((s.1 a).erase j) else 0) := by
      split_ifs
      · exact w246717 M _
      · exact w738059 1
    simpa [w905293, w655594, w047570] using h1.mul h2

private theorem w969474 (s : w280324 (g' + 1) M) (j : Fin (g' + 1))
    {r : w813787 (g' + 1) M} (hr : w655594 M j (w905293 s r) = 0) (m : ℕ) :
    w655594 M j (w905293 s (weightedHomogeneousComponent (w047570 (g' + 1) M) m r)) = 0 := by
  have hφ := MvPolynomial.aeval_unique ((w655594 M j).comp (w905293 s))
  have hr' : ((w655594 M j).comp (w905293 s)) r = 0 := hr
  rw [hφ] at hr'
  have := w277166
    (fun o => w042956 s j o) hr' m
  change ((w655594 M j).comp (w905293 s)) _ = 0
  rw [hφ]
  exact this

private theorem w571275 (j : Fin (g' + 1)) :
    w655594 M j = (w711769 g' M).comp (aeval fun o : Option (w935068 (g' + 1) M) =>
      o.elim (X none) fun a => if (a.1 j : ℕ) = 0 then X (some (a.erase j)) else 0) := by
  refine MvPolynomial.algHom_ext fun o => ?_
  cases o with
  | none => simp [w655594, w711769]
  | some a =>
    by_cases h : (a.1 j : ℕ) = 0 <;> simp [w655594, w711769, h]

private theorem w180453 (j : Fin (g' + 1)) (r : w813787 (g' + 1) M) :
    w655594 M j r ∈ w666587 g' M := by
  rw [w571275]
  exact w074733 M _

end Degenerate

private theorem w438465 (g : ℕ) : Fintype.card (w574215 g) = g * (g + 1) / 2 := by
  rw [← Fintype.card_congr (Sym2.sortEquiv (α := Fin g)), Sym2.card, Fintype.card_fin, Nat.choose_two_right,
    Nat.add_sub_cancel, mul_comm]

private theorem w415539 (g' : ℕ) :
    Fintype.card (w594081 (g' + 1)) = Fintype.card (w594081 g') + (g' + 1) := by
  simp only [Fintype.card_option, w438465]
  have h : (g' + 1) * (g' + 1 + 1) = g' * (g' + 1) + (g' + 1) * 2 := by ring
  rw [h, Nat.add_mul_div_right _ _ two_pos]
  ring

private theorem w119434 {g M : ℕ} {c : ℝ} (hL : w045875 g c M) :
    ∃ f : Frame g M, w725268 M f ≠ 0 := by
  obtain ⟨K, -, w513829⟩ := w682951 g hL.w219980
  obtain ⟨C, hC, w413845⟩ := w513829 M hL.v585129 hL.w054646
  obtain ⟨t, ht⟩ := w208607 (g := g)
  obtain ⟨Γ, hΓ⟩ := hL.w592122 le_rfl (w708874 t) ht
  have hpos := (mul_pos hC (Real.exp_pos _)).trans_le (w413845 _ hΓ)
  obtain ⟨f, hf⟩ : ∃ f, w593078 M (Γ.act (w708874 t)) f ≠ 0 := by
    by_contra! h0
    have w918091 : w593078 M (Γ.act (w708874 t)) = 0 := funext h0
    rw [w918091, norm_zero] at hpos
    exact lt_irrefl _ hpos
  obtain ⟨x, hx, hx1⟩ := w959643 hΓ.1 1
  refine ⟨f, fun h0 => hf ?_⟩
  have h := w629404 M f x
  rw [h0, hx, hx1, one_pow, one_mul] at h
  exact h.symm

private theorem w929183 {g M : ℕ} (f : Frame g M) (hf : w725268 M f ≠ 0) :
    AlgebraicIndependent ℚ fun t => w252331 M (f t) := by
  classical
  refine w953705 (L := ℂ) _
    (fun t => w056416.w999892.w459871 (w144373 g) (Pi.single t 1)) fun h0 => hf ?_
  have h1 : w056416.w999892.v882934 (fun t => w252331 M (f t)) = 0 := by
    rw [w056416.w999892.v882934]
    convert h0
  simp [w725268, w637918, h1]

private theorem w798432 (hB : v276569.w551742) {g' M : ℕ} (hg' : 1 ≤ g')
    (w062432 : ∀ r : w280324 (g' + 1) M → Fin (g' + 1) → w813787 (g' + 1) M,
        (∀ s j, ∃ d, (r s j).IsWeightedHomogeneous (w047570 (g' + 1) M) d) →
        (∀ s j, w655594 M j (w905293 s (r s j)) = 0) →
        (⟨w711769 (g' + 1) M (∏ s, ∏ j, r s j), w074733 M _⟩ : w666587 (g' + 1) M) ∈
          (Ideal.span (Set.range fun σ : {σ : w935068 (g' + 1) 2 → w935068 (g' + 1) M //
            w908040 σ} => w890875 M σ.1)).radical)
    (w592256 : w555918 (g' + 1) M) (w046262 : w555918 g' M)
    (f : Frame (g' + 1) M) (hf : w725268 M f ≠ 0) (P : w466598 (g' + 1) M)
    (Q : Ideal P.ring) (hQ : Q.IsPrime)
    (w004607 : ∀ σ, w908040 σ → ∀ x : P.ring,
      (x : w951984 (g' + 1)) = algebraMap (w034115 (g' + 1)) (w951984 (g' + 1)) (w890875 M σ).1 →
        x ∈ Q) :
    2 ≤ Q.height := by
  classical
  set ι := IsScalarTower.toAlgHom ℚ (w034115 (g' + 1)) (w951984 (g' + 1)) with hι
  have w245098 : ∀ F ∈ w666587 (g' + 1) M, ι F ∈ P.ring := fun F hF =>
    P.w362094 (Subalgebra.mem_map.mpr ⟨F, hF, rfl⟩)
  let Θ : w813787 (g' + 1) M →ₐ[ℚ] P.ring :=
    (ι.comp (w711769 (g' + 1) M)).codRestrict P.ring fun r => w245098 _ (w074733 M r)
  let S : Subalgebra ℚ P.ring := Θ.range
  let w772727 : w813787 (g' + 1) M →ₐ[ℚ] S := Θ.rangeRestrict
  have w876940 : Function.Surjective w772727 := Θ.rangeRestrict_surjective
  have w254123 : ∀ a : w935068 (g' + 1) M, w131093 M a ∈ P.ring := fun a =>
    Algebra.subset_adjoin ⟨Sum.inl a, rfl⟩
  let θ' : w935068 (g' + 1) M → P.ring := fun a => ⟨w131093 M a, w254123 a⟩
  have w601357 : ∀ a, θ' a ∈ S := fun a =>
    ⟨X (some a), Subtype.ext (by simp [Θ, θ', w711769, w131093, ι])⟩
  have : Algebra.FiniteType ℚ P.ring := Algebra.FiniteType.adjoin_of_finite (Set.finite_range P.w763552)
  have : Algebra.FiniteType ℚ S := Algebra.FiniteType.of_surjective w772727 w876940
  have w930876 : ∀ p : MvPolynomial (w935068 (g' + 1) M) ℤ,
      eval₂Hom (Int.castRingHom P.ring) θ' p ∈ S := by
    intro p
    induction p using MvPolynomial.induction_on with
    | C n => simp
    | add p q hp hq => simpa using add_mem hp hq
    | mul_X p a hp => simpa using mul_mem hp (w601357 a)
  let φ : MvPolynomial (w935068 (g' + 1) M) ℤ →+* S :=
    (eval₂Hom (Int.castRingHom P.ring) θ').codRestrict S w930876
  have hφ : P.ring.val.toRingHom.comp ((algebraMap S P.ring).comp φ) =
      eval₂Hom (Int.castRingHom (w951984 (g' + 1))) (w131093 M) :=
    MvPolynomial.ringHom_ext (fun n => by simp [φ]) (fun a => by simp [φ, θ'])
  have : Algebra.IsIntegral S P.ring := by
    refine ⟨fun x => ?_⟩
    obtain ⟨y, hy⟩ := x
    change y ∈ Algebra.adjoin ℚ (Set.range P.w763552) at hy
    induction hy using Algebra.adjoin_induction with
    | mem y hy =>
      obtain ⟨i, rfl⟩ := hy
      cases i with
      | inl a => exact isIntegral_algebraMap (x := (⟨θ' a, w601357 a⟩ : S))
      | inr e =>
        obtain ⟨q, hq, w190203⟩ := P.integral e
        refine ⟨q.map φ, hq.map φ, ?_⟩
        rw [Polynomial.eval₂_map]
        apply Subtype.val_injective
        have h := Polynomial.hom_eval₂ q ((algebraMap S P.ring).comp φ) P.ring.val.toRingHom
          ⟨P.w763552 (Sum.inr e), Algebra.subset_adjoin ⟨Sum.inr e, rfl⟩⟩
        rw [hφ] at h
        exact h.trans w190203
    | algebraMap q => exact isIntegral_algebraMap (x := algebraMap ℚ S q)
    | add a b ha hb iha ihb => exact iha.add ihb
    | mul a b ha hb iha ihb => exact iha.mul ihb
  have hind : AlgebraicIndependent ℚ fun t => w772727 (X (some (f t))) := by
    have h := (w929183 f hf).map' (f := ι) (IsFractionRing.injective _ _)
    refine AlgebraicIndependent.of_comp (P.ring.val.comp S.val) ?_
    convert h using 1
    funext t
    change ι (w711769 (g' + 1) M (X (some (f t)))) = ι (w252331 M (f t))
    simp [w711769]
  have w800715 : (Fintype.card (w594081 (g' + 1)) : WithBot ℕ∞) ≤ ringKrullDim S := by
    refine w657854 ℚ S ?_
    simpa using hind.cardinalMk_le_trdeg
  have w974735 : ringKrullDim S ≤ Fintype.card (w594081 (g' + 1)) :=
    w017535 ℚ S
      ((trdeg_le_of_injective S.val Subtype.val_injective).trans (P.w014025 w592256))
  have := hQ
  have key : ∃ (s : w280324 (g' + 1) M) (j : Fin (g' + 1)),
      ∀ r, w655594 M j (w905293 s r) = 0 → Θ r ∈ Q := by
    by_contra hcon
    push Not at hcon
    have hhom : ∀ s j, ∃ r : w813787 (g' + 1) M, (∃ d, r.IsWeightedHomogeneous (w047570 (g' + 1) M) d) ∧
        w655594 M j (w905293 s r) = 0 ∧ Θ r ∉ Q := by
      intro s j
      obtain ⟨r, hr0, w655215⟩ := hcon s j
      by_contra! w264725
      apply w655215
      rw [← w514213 (w047570 (g' + 1) M) r, map_sum]
      exact Ideal.sum_mem _ fun m _ =>
        w264725 _ ⟨m, weightedHomogeneousComponent_isWeightedHomogeneous m r⟩
          (w969474 s j hr0 m)
    choose r w062830 hr0 w655215 using hhom
    obtain ⟨n, hn⟩ := w062432 r w062830 hr0
    let ψ : w666587 (g' + 1) M →ₐ[ℚ] P.ring :=
      (ι.comp (w666587 (g' + 1) M).val).codRestrict P.ring fun F => w245098 _ F.2
    have w477261 : Ideal.span (Set.range fun σ : {σ : w935068 (g' + 1) 2 → w935068 (g' + 1) M //
        w908040 σ} => w890875 M σ.1) ≤ Q.comap ψ := by
      rw [Ideal.span_le]
      rintro _ ⟨σ, rfl⟩
      exact w004607 σ.1 σ.2 _ rfl
    have w462571 := w477261 hn
    rw [Ideal.mem_comap, map_pow] at w462571
    have w728137 := hQ.mem_of_pow_mem n w462571
    have heq : ψ ⟨w711769 (g' + 1) M (∏ s, ∏ j, r s j), w074733 M _⟩ =
        ∏ s, ∏ j, Θ (r s j) := by
      change Θ (∏ s, ∏ j, r s j) = _
      simp only [map_prod]
    rw [heq] at w728137
    obtain ⟨s, -, hs⟩ := Ideal.IsPrime.prod_mem_iff.mp w728137
    obtain ⟨j, -, hj⟩ := Ideal.IsPrime.prod_mem_iff.mp hs
    exact w655215 s j hj
  obtain ⟨s, j, hsj⟩ := key
  let Ψ := (w655594 M j).comp (w905293 s)
  let I : Ideal S := (RingHom.ker Ψ).map w772727
  have hIQ : I.map (algebraMap S P.ring) ≤ Q := by
    change ((RingHom.ker Ψ).map w772727).map (algebraMap S P.ring) ≤ Q
    rw [Ideal.map_le_iff_le_comap, Ideal.map_le_iff_le_comap]
    intro r hr
    exact hsj r hr
  have hquot : ringKrullDim (S ⧸ I) ≤ ringKrullDim (w813787 (g' + 1) M ⧸ RingHom.ker Ψ) :=
    ringKrullDim_le_of_surjective
      (Ideal.Quotient.lift (RingHom.ker Ψ) ((Ideal.Quotient.mk I).comp w772727.toRingHom)
        fun r hr => Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_map_of_mem _ hr))
      (Ideal.Quotient.lift_surjective_of_surjective (I := RingHom.ker Ψ) _
        (Ideal.Quotient.mk_surjective.comp w876940))
  have w343187 : ∀ q : w813787 (g' + 1) M ⧸ RingHom.ker Ψ, Ideal.kerLiftAlg Ψ q ∈ w666587 g' M := by
    intro q
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective q
    exact w180453 j _
  let w306442 := (Ideal.kerLiftAlg Ψ).codRestrict (w666587 g' M) w343187
  have w795795 : Function.Injective w306442 := fun a b h =>
    Ideal.kerLiftAlg_injective Ψ (congrArg Subtype.val h)
  have : Nontrivial (w813787 (g' + 1) M ⧸ RingHom.ker Ψ) := RingHom.domain_nontrivial w306442.toRingHom
  have w980150 : ringKrullDim (w813787 (g' + 1) M ⧸ RingHom.ker Ψ) ≤ Fintype.card (w594081 g') :=
    w017535 ℚ _ ((trdeg_le_of_injective w306442 w795795).trans w046262)
  have hcard := w415539 g'
  have hdim : ringKrullDim (S ⧸ I) + 2 ≤ ringKrullDim S := by
    calc ringKrullDim (S ⧸ I) + 2 ≤ (Fintype.card (w594081 g') : WithBot ℕ∞) + 2 := by
          gcongr
          exact hquot.trans w980150
      _ ≤ Fintype.card (w594081 (g' + 1)) := by
          rw [hcard]
          norm_cast
          omega
      _ ≤ ringKrullDim S := w800715
  have hI : I ≠ ⊥ := by
    intro hI0
    have h1 : ringKrullDim (S ⧸ I) = ringKrullDim S := by
      rw [hI0]
      exact ringKrullDim_eq_of_ringEquiv (RingEquiv.quotientBot S)
    have h2 : ringKrullDim S = Fintype.card (w594081 (g' + 1)) := le_antisymm w974735 w800715
    rw [h1, h2] at hdim
    norm_cast at hdim
    omega
  exact hB ℚ S P.ring I Subtype.val_injective hI hdim Q hQ hIQ

theorem w466598.w131303 (hB : v276569.w551742) {g M : ℕ} {c : ℝ}
    (hg : 2 ≤ g) (hL : w045875 g c M) (hF : ∀ g' ≤ g, w096935 g' M) :
    ∀ (P : w466598 g M) (Q : Ideal P.ring), Q.IsPrime →
      (∀ σ, w908040 σ → ∀ x : P.ring,
        (x : w951984 g) = algebraMap (w034115 g) (w951984 g) (w890875 M σ).1 → x ∈ Q) →
      2 ≤ Q.height := by
  obtain ⟨g', rfl⟩ : ∃ g', g = g' + 1 := ⟨g - 1, by omega⟩
  intro P Q hQ w004607
  obtain ⟨f, w029106⟩ := w119434 hL
  exact w798432 hB (by omega) (w447363 (by omega) hL hF)
    (hF (g' + 1) le_rfl).2.1 (hF g' (by omega)).2.1 f w029106 P Q hQ w004607

theorem w466598.w734739 (hB : v276569.w551742) (hr : w005582) (hf : w577392)
    {g : ℕ} (hg : 2 ≤ g) : ∃ M₀ : ℕ, ∀ M : ℕ, 0 < M → M₀ ≤ M → 4 ∣ M → ∀ (P : w466598 g M)
      (Q : Ideal P.ring), Q.IsPrime →
        (∀ σ, w908040 σ → ∀ x : P.ring,
          (x : w951984 g) = algebraMap (w034115 g) (w951984 g) (w890875 M σ).1 → x ∈ Q) →
        2 ≤ Q.height := by
  obtain ⟨c, M₁, hM₁⟩ := w254651 hr g
  choose N hN using hf
  refine ⟨max M₁ ((Finset.range (g + 1)).sup N), fun M hM w140021 h4 => ?_⟩
  refine w466598.w131303 hB hg (hM₁ M (le_of_max_le_left w140021) hM h4)
    fun g' hg' => hN g' M hM ?_ h4
  exact (Finset.le_sup (Finset.mem_range.mpr (by omega))).trans (le_of_max_le_right w140021)

end w439130.w611278
