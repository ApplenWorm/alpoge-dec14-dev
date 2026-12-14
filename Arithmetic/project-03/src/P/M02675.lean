module
public import P.M50026
public import P.M05803

@[expose] public section

noncomputable section

namespace w439130.w611278

open MvPolynomial

variable {g : ℕ}

abbrev w131093 (M : ℕ) (a : w935068 g M) : w951984 g :=
  algebraMap (w034115 g) (w951984 g) (w252331 M a)

structure w466598 (g M : ℕ) where
  η : Type
  [w330885 : Fintype η]
  [w958949 : DecidableEq η]
  wt : η → ℕ
  gen : η → w951984 g
  root : η
  w139191 : gen root = algebraMap ℂ (w951984 g) (w794249 M)
  w847378 : wt root = 0
  w857739 : ∀ y, w677134 (wt y) (gen y)
  w859859 : ∀ y, gen y ∈ w165526 g M
  integral : ∀ y, ∃ q : Polynomial (MvPolynomial (w935068 g M) ℤ), q.Monic ∧
    q.eval₂ (eval₂Hom (Int.castRingHom (w951984 g)) (w131093 M)) (gen y) = 0
  w362094 : w407475 g M ≤ Algebra.adjoin ℚ (Set.range (Sum.elim (w131093 M) gen))
  normal : IsIntegrallyClosed (Algebra.adjoin ℚ (Set.range (Sum.elim (w131093 M) gen)))

attribute [instance] w466598.w330885 w466598.w958949

namespace w466598

variable {M : ℕ} (P : w466598 g M)

abbrev v185394 : Type := w935068 g M ⊕ P.η

def w763552 : P.v185394 → w951984 g := Sum.elim (w131093 M) P.gen

def v668546 : P.v185394 → ℕ := Sum.elim (fun _ => 1) P.wt

def v714870 : Ideal (MvPolynomial P.v185394 ℤ) :=
  RingHom.ker (aeval P.w763552 : MvPolynomial P.v185394 ℤ →ₐ[ℤ] w951984 g)

def ring : Subalgebra ℚ (w951984 g) := Algebra.adjoin ℚ (Set.range P.w763552)

end w466598



private theorem w797858 : w912376 0 (1 : w034115 g) := by
  simpa using w817499 (g := g) 1

private theorem w031067 {d : ℕ} {F : w034115 g} (hF : w912376 d F) (n : ℕ) :
    w912376 (n * d) (F ^ n) := by
  induction n with
  | zero => simpa using w797858 (g := g)
  | succ n ih => rw [pow_succ, add_mul, one_mul]; exact ih.mul hF

private theorem w594269 {σ : Type*} {w : σ → ℕ} {v : σ → w034115 g}
    (w573381 : ∀ s, w912376 (w s) (v s)) (u : σ →₀ ℕ) (c : ℚ) :
    w912376 (Finsupp.weight w u) (aeval v (monomial u c)) := by
  classical
  rw [aeval_monomial, Finsupp.weight_apply, Finsupp.prod, Finsupp.sum]
  have h : w912376 (∑ i ∈ u.support, u i • w i) (∏ i ∈ u.support, v i ^ u i) := by
    induction u.support using Finset.induction_on with
    | empty => simpa using w797858 (g := g)
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.prod_insert ha]
      exact (w031067 (w573381 a) (u a)).mul ih
  have h' := (w817499 (g := g) (algebraMap ℚ ℂ c)).mul h
  rwa [zero_add, ← IsScalarTower.algebraMap_apply ℚ ℂ (w034115 g)] at h'

private theorem w441033 {σ : Type*} {w : σ → ℕ} {v : σ → w034115 g}
    (w573381 : ∀ s, w912376 (w s) (v s)) {P : MvPolynomial σ ℚ} {m : ℕ}
    (hP : P.IsWeightedHomogeneous w m) : w912376 m (aeval v P) := by
  classical
  rw [P.as_sum, map_sum]
  refine Finset.sum_induction _ (w912376 m) (fun _ _ h₁ h₂ => h₁.add h₂)
    ⟨0, fun x => by simp⟩ ?_
  intro u hu
  rw [← hP (mem_support_iff.mp hu)]
  exact w594269 w573381 u _

private theorem w514213 {τ : Type*} (w : τ → ℕ) (P : MvPolynomial τ ℚ) :
    ∑ k ∈ P.support.image (Finsupp.weight w), weightedHomogeneousComponent w k P = P := by
  classical
  have hsub : Function.support (fun k => weightedHomogeneousComponent w k P) ⊆
      (P.support.image (Finsupp.weight w) : Set ℕ) := fun k hk => by
    by_contra w099518
    refine hk (weightedHomogeneousComponent_eq_zero' k P fun d hd hdk => w099518 ?_)
    exact Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨d, hd, hdk⟩)
  rw [← finsum_eq_sum_of_support_subset _ hsub, finsum_weightedHomogeneousComponent]

private theorem w250383 {σ : Type*} {w : σ → ℕ}
    {v : σ → w034115 g} (w573381 : ∀ s, w912376 (w s) (v s)) {P : MvPolynomial σ ℚ}
    (hP : aeval v P = 0) (m : ℕ) : aeval v (weightedHomogeneousComponent w m P) = 0 := by
  classical
  set s := P.support.image (Finsupp.weight w) with hs
  by_cases hm : m ∈ s
  · have h0 : ∑ k ∈ s, aeval v (weightedHomogeneousComponent w k P) = 0 := by
      rw [← map_sum, hs, w514213, hP]
    exact w912376.v450144
      (fun k _ => w441033 w573381 (weightedHomogeneousComponent_isWeightedHomogeneous k P))
      h0 m hm
  · rw [weightedHomogeneousComponent_eq_zero' m P fun d hd hdm =>
      hm (Finset.mem_image.mpr ⟨d, hd, hdm⟩), map_zero]

private theorem w126167 {τ : Type*} (w : τ → ℕ) (i : τ) (n : ℕ)
    (p : MvPolynomial τ ℚ) :
    weightedHomogeneousComponent w (w i + n) (X i * p) = X i * weightedHomogeneousComponent w n p := by
  classical
  ext m
  simp only [coeff_weightedHomogeneousComponent, coeff_X_mul']
  by_cases hi : i ∈ m.support
  · have hw := Finsupp.weight_sub_single_add (w := w) (Finsupp.mem_support_iff.mp hi)
    simp only [hi, ite_true]
    have h : (Finsupp.weight w m = w i + n) ↔ (Finsupp.weight w (m - Finsupp.single i 1) = n) := by
      omega
    simp only [h]
  · simp only [hi, ite_false, ite_self]

private theorem w776661 {τ κ : Type*} (w : τ → ℕ) (w' : κ → ℕ)
    (n : ℕ) (p : MvPolynomial τ ℚ) :
    weightedHomogeneousComponent (Sum.elim w w') n (rename Sum.inl p) =
      rename Sum.inl (weightedHomogeneousComponent w n p) := by
  classical
  induction p using MvPolynomial.induction_on' with
  | monomial u c =>
    have w696798 : Finsupp.weight (Sum.elim w w') (Finsupp.mapDomain Sum.inl u) =
        Finsupp.weight w u := by
      rw [Finsupp.weight_apply, Finsupp.weight_apply,
        Finsupp.sum_mapDomain_index_inj Sum.inl_injective]
      rfl
    rw [rename_monomial,
      weightedHomogeneousComponent_of_mem (m := n) (n := Finsupp.weight w u)
        (isWeightedHomogeneous_monomial _ _ _ rfl),
      weightedHomogeneousComponent_of_mem (m := n)
        (isWeightedHomogeneous_monomial (Sum.elim w w') (Finsupp.mapDomain Sum.inl u) c w696798)]
    split_ifs <;> simp [rename_monomial]
  | add p q hp hq => simp only [map_add, hp, hq]

private theorem w820064 {τ : Type*} (r : MvPolynomial τ ℚ) :
    ∃ N : ℕ, 0 < N ∧ ∃ z : MvPolynomial τ ℤ,
      map (Int.castRingHom ℚ) z = (N : MvPolynomial τ ℚ) * r := by
  induction r using MvPolynomial.induction_on' with
  | monomial u c =>
    refine ⟨c.den, c.den_pos, monomial u c.num, ?_⟩
    rw [map_monomial, show ((c.den : ℕ) : MvPolynomial τ ℚ) = C (c.den : ℚ) from
      (map_natCast (C : ℚ →+* MvPolynomial τ ℚ) c.den).symm, C_mul_monomial]
    congr 1
    simp [Rat.den_mul_eq_num]
  | add p q hp hq =>
    obtain ⟨N₁, h₁, z₁, e₁⟩ := hp
    obtain ⟨N₂, h₂, z₂, e₂⟩ := hq
    refine ⟨N₁ * N₂, mul_pos h₁ h₂, (N₂ : MvPolynomial τ ℤ) * z₁ + (N₁ : MvPolynomial τ ℤ) * z₂, ?_⟩
    rw [map_add, map_mul, map_mul, map_natCast, map_natCast, e₁, e₂]
    push_cast
    ring

private theorem w026870 {M : ℕ} {x : w951984 g}
    (hx : IsIntegral (Algebra.adjoin ℚ (Set.range (w131093 (g := g) M))) x) :
    ∃ n : ℕ, 0 < n ∧ ∃ q : Polynomial (MvPolynomial (w935068 g M) ℤ), q.Monic ∧
      q.eval₂ (eval₂Hom (Int.castRingHom (w951984 g)) (w131093 M)) ((n : w951984 g) * x) = 0 := by
  classical
  set w466090 := Algebra.adjoin ℚ (Set.range (w131093 (g := g) M))
  set φ := eval₂Hom (Int.castRingHom (w951984 g)) (w131093 (g := g) M)
  have hφ : ∀ w : MvPolynomial (w935068 g M) ℤ,
      φ w = aeval (w131093 M) (map (Int.castRingHom ℚ) w) := fun w => by
    rw [aeval_def, MvPolynomial.eval₂_map, RingHom.ext_int ((algebraMap ℚ _).comp _) (Int.castRingHom _)]
    rfl
  obtain ⟨p, w527694, hp⟩ := hx
  have w639332 : ∀ i, ∃ r : MvPolynomial (w935068 g M) ℚ,
      aeval (w131093 M) r = ((p.coeff i : w466090) : w951984 g) := fun i => by
    simpa [w466090, Algebra.adjoin_range_eq_range_aeval] using (p.coeff i).2
  choose r hr using w639332
  choose w539071 w451192 w174531 hzi using fun i => w820064 (r i)
  set N := ∏ i ∈ Finset.range p.natDegree, w539071 i
  have hN : 0 < N := Finset.prod_pos fun i _ => w451192 i
  set pB := p.map (algebraMap w466090 (w951984 g))
  have w386718 : pB.Monic := w527694.map _
  have w410709 : pB.natDegree = p.natDegree := w527694.natDegree_map _
  have w432456 : pB.eval₂ (RingHom.id _) x = 0 := by
    rw [Polynomial.eval₂_map]
    simpa using hp
  set q' := pB.scaleRoots (N : w951984 g)
  have w778020 : q'.eval₂ (RingHom.id _) ((N : w951984 g) * x) = 0 := by
    simpa using Polynomial.scaleRoots_eval₂_eq_zero (RingHom.id _) (s := (N : w951984 g)) w432456
  have w102487 : q'.Monic := (Polynomial.monic_scaleRoots_iff _).mpr w386718
  have hlift : q' ∈ Polynomial.lifts φ := by
    rw [Polynomial.lifts_iff_coeff_lifts]
    intro i
    rw [Polynomial.coeff_scaleRoots, w410709]
    rcases lt_trichotomy i p.natDegree with hi | rfl | hi
    · obtain ⟨K, hK⟩ : w539071 i ∣ N := Finset.dvd_prod_of_mem w539071 (Finset.mem_range.mpr hi)
      obtain ⟨k, hk⟩ : ∃ k, p.natDegree - i = k + 1 := ⟨p.natDegree - i - 1, by omega⟩
      refine ⟨(N : MvPolynomial (w935068 g M) ℤ) ^ k * ((K : MvPolynomial _ ℤ) * w174531 i), ?_⟩
      have hc : pB.coeff i = ((p.coeff i : w466090) : w951984 g) := (Polynomial.coeff_map _ _).trans rfl
      simp only [hk, map_mul, map_pow, map_natCast, hφ, hzi, hr, pow_succ, hc, hK, Nat.cast_mul]
      ring
    · refine ⟨1, ?_⟩
      rw [map_one, Nat.sub_self, pow_zero, mul_one, ← w410709]
      exact w386718.coeff_natDegree.symm
    · refine ⟨0, ?_⟩
      rw [map_zero, Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), zero_mul]
  obtain ⟨q, w157193, -, hqm⟩ := Polynomial.lifts_and_natDegree_eq_and_monic hlift w102487
  refine ⟨N, hN, q, hqm, ?_⟩
  rw [← w778020, ← w157193, Polynomial.eval₂_map, RingHom.id_comp]

private theorem w789257 {M : ℕ} :
    Algebra.adjoin ℚ (Set.range (w131093 (g := g) M)) ≤ w407475 g M :=
  Algebra.adjoin_le (by
    rintro _ ⟨a, rfl⟩
    exact Subalgebra.mem_map.mpr ⟨w252331 M a, w343485 M a, rfl⟩)

private theorem w729976 {M : ℕ} {r : w034115 g}
    (hr : r ∈ Algebra.adjoin ℚ (Set.range (w252331 (g := g) M))) :
    algebraMap (w034115 g) (w951984 g) r ∈ Algebra.adjoin ℚ (Set.range (w131093 (g := g) M)) := by
  set f := IsScalarTower.toAlgHom ℚ (w034115 g) (w951984 g)
  have h : f r ∈ (Algebra.adjoin ℚ (Set.range (w252331 (g := g) M))).map f :=
    Subalgebra.mem_map.mpr ⟨r, hr, rfl⟩
  rw [AlgHom.map_adjoin] at h
  refine Algebra.adjoin_mono ?_ h
  rintro _ ⟨_, ⟨a, rfl⟩, rfl⟩
  exact ⟨a, rfl⟩

private theorem w680281 {M : ℕ} {s : Finset (w034115 g)}
    (hs : (w666587 g M : Set (w034115 g)) =
      Submodule.span (Algebra.adjoin ℚ (Set.range (w252331 (g := g) M))) (s : Set (w034115 g)))
    (N : Submodule (Algebra.adjoin ℚ (Set.range (w131093 (g := g) M))) (w951984 g))
    (hN : ∀ F ∈ s, algebraMap (w034115 g) (w951984 g) F ∈ N) {y : w951984 g}
    (hy : y ∈ w407475 g M) : y ∈ N := by
  obtain ⟨F, hF, rfl⟩ := Subalgebra.mem_map.mp hy
  have hF' : F ∈ Submodule.span (Algebra.adjoin ℚ (Set.range (w252331 (g := g) M))) (s : Set _) := by
    rw [← SetLike.mem_coe, ← hs]; exact hF
  clear hF hy
  induction hF' using Submodule.span_induction with
  | mem x hx => exact hN x hx
  | zero => simp
  | add x y _ _ hx hy => rw [map_add]; exact N.add_mem hx hy
  | smul a x _ hx =>
    rw [Subalgebra.smul_def, smul_eq_mul, map_mul]
    exact N.smul_mem (⟨_, w729976 a.2⟩ : Algebra.adjoin ℚ _) hx

private theorem w163714 {M : ℕ} (hfin : w399623 g M) {x : w951984 g}
    (hx : x ∈ w407475 g M) : IsIntegral (Algebra.adjoin ℚ (Set.range (w131093 (g := g) M))) x := by
  classical
  obtain ⟨s, hs⟩ := hfin
  set w466090 := Algebra.adjoin ℚ (Set.range (w131093 (g := g) M))
  set f := IsScalarTower.toAlgHom ℚ (w034115 g) (w951984 g)
  set N : Submodule w466090 (w951984 g) := Submodule.span w466090 (f '' (s : Set (w034115 g)))
  have hsub₁ : ∀ y ∈ w407475 g M, y ∈ N := fun y hy =>
    w680281 hs N (fun F hF => Submodule.subset_span ⟨F, hF, rfl⟩) hy
  have w831474 : ∀ y ∈ N, y ∈ w407475 g M := by
    intro y hy
    induction hy using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨F, hFs, rfl⟩ := hx
      exact Subalgebra.mem_map.mpr ⟨F, by rw [← SetLike.mem_coe, hs]; exact Submodule.subset_span hFs, rfl⟩
    | zero => exact zero_mem _
    | add x y _ _ hx hy => exact add_mem hx hy
    | smul a x _ hx =>
      rw [Subalgebra.smul_def]
      exact mul_mem (w789257 a.2) hx
  refine isIntegral_of_smul_mem_submodule N ?_ ⟨s.image f, by rw [Finset.coe_image]⟩ x
    fun n hn => hsub₁ _ (mul_mem hx (w831474 n hn))
  exact fun h => one_ne_zero ((Submodule.mem_bot _).mp (h ▸ hsub₁ 1 (one_mem _)))

private theorem w710374 {M : ℕ} (hfin : w399623 g M) {R : Type*}
    [CommRing R] (f : R →+* w951984 g) (hf : ∀ r, f r ∈ w407475 g M) {x : w951984 g}
    (hx : f.IsIntegralElem x) :
    IsIntegral (Algebra.adjoin ℚ (Set.range (w131093 (g := g) M))) x := by
  set w466090 := Algebra.adjoin ℚ (Set.range (w131093 (g := g) M))
  set C := integralClosure w466090 (w951984 g)
  have hC : ∀ r, f r ∈ C := fun r => w163714 hfin (hf r)
  let f' : R →+* C := f.codRestrict C hC
  obtain ⟨p, w527694, hp⟩ := hx
  exact isIntegral_trans x ⟨p.map f', w527694.map _, by rwa [Polynomial.eval₂_map]⟩

private theorem w076711 {τ K : Type*} [Semiring K] (f₁ f₂ : MvPolynomial τ ℚ →+* K) (r : ℚ) :
    f₁ (C r) = f₂ (C r) :=
  RingHom.congr_fun (RingHom.ext_rat (f₁.comp C) (f₂.comp C)) r

private theorem w536987 (hN : v276569.w785336) {σ : Type} [Fintype σ]
    {w : σ → ℕ} {v : σ → w034115 g} (w573381 : ∀ s, w912376 (w s) (v s)) :
    ∃ (η : Type) (_ : Fintype η) (wt : η → ℕ) (Y : η → w951984 g),
      IsIntegrallyClosed (Algebra.adjoin ℚ (Set.range
        (Sum.elim (fun s => algebraMap (w034115 g) (w951984 g) (v s)) Y))) ∧
      (∀ y, w677134 (wt y) (Y y)) ∧
      (∀ y, ∃ P Q : MvPolynomial σ ℚ, aeval v Q ≠ 0 ∧
        Y y = algebraMap (w034115 g) (w951984 g) (aeval v P) /
          algebraMap (w034115 g) (w951984 g) (aeval v Q)) ∧
      (∀ y, ((algebraMap (w034115 g) (w951984 g)).comp (aeval (R := ℚ) v).toRingHom).IsIntegralElem (Y y)) := by
  classical
  set π : MvPolynomial σ ℚ →ₐ[ℚ] w034115 g := aeval v with w340954
  set 𝔭 : Ideal (MvPolynomial σ ℚ) := RingHom.ker π with w242154
  have w233979 : 𝔭.IsPrime := RingHom.ker_isPrime π
  have hhom : ∀ P ∈ 𝔭, ∀ m, weightedHomogeneousComponent w m P ∈ 𝔭 := fun P hP m =>
    RingHom.mem_ker.mpr (w250383 w573381 (RingHom.mem_ker.mp hP) m)
  obtain ⟨η, hη, wt, J, w513829, hcomap, w974546, hint, w762077, hclosed⟩ := hN σ w 𝔭 w233979 hhom
  choose P Q hQ hPQ using w762077
  let ιR : w034115 g →+* w951984 g := algebraMap (w034115 g) (w951984 g)
  have w210955 : Function.Injective ιR := IsFractionRing.injective (w034115 g) (w951984 g)
  let w406582 : MvPolynomial σ ℚ ⧸ 𝔭 →+* w951984 g :=
    Ideal.Quotient.lift 𝔭 (ιR.comp π.toRingHom) fun a ha => by
      simp [RingHom.mem_ker.mp ha]
  have w429795 : Function.Injective w406582 := RingHom.lift_injective_of_ker_le_ideal 𝔭 _ fun a ha =>
    RingHom.mem_ker.mpr ((map_eq_zero_iff ιR w210955).mp (RingHom.mem_ker.mp ha))
  let w976467 := FractionRing (MvPolynomial σ ℚ ⧸ 𝔭)
  let w784683 := FractionRing (MvPolynomial (σ ⊕ η) ℚ ⧸ J)
  let w690386 : w976467 →+* w951984 g := IsFractionRing.lift w429795
  have hle : 𝔭 ≤ J.comap (rename (R := ℚ) (Sum.inl : σ → σ ⊕ η)).toRingHom := hcomap.ge
  let w211639 : MvPolynomial σ ℚ ⧸ 𝔭 →+* MvPolynomial (σ ⊕ η) ℚ ⧸ J :=
    Ideal.quotientMap J (rename (R := ℚ) (Sum.inl : σ → σ ⊕ η)).toRingHom hle
  have w635326 : Function.Injective w211639 := Ideal.quotientMap_injective' hcomap.le
  let w721339 : MvPolynomial (σ ⊕ η) ℚ ⧸ J →+* w784683 := algebraMap _ w784683
  have w257781 : Function.Injective w721339 := IsFractionRing.injective _ _
  let w492497 : w976467 →+* w784683 := IsFractionRing.lift (g := w721339.comp w211639) (w257781.comp w635326)
  let w481528 : MvPolynomial σ ℚ ⧸ 𝔭 →+* w976467 := algebraMap _ w976467
  let W : σ ⊕ η → w976467 := Sum.elim (fun s => w481528 (Ideal.Quotient.mk 𝔭 (X s)))
    (fun y => w481528 (Ideal.Quotient.mk 𝔭 (P y)) / w481528 (Ideal.Quotient.mk 𝔭 (Q y)))
  let ψ : MvPolynomial (σ ⊕ η) ℚ →+* w976467 := eval₂Hom (w481528.comp (algebraMap ℚ _)) W
  have w759951 : ∀ y, w721339 (Ideal.Quotient.mk J (rename Sum.inl (Q y))) ≠ 0 := fun y h => hQ y (by
    rw [← hcomap, Ideal.mem_comap]
    exact Ideal.Quotient.eq_zero_iff_mem.mp ((map_eq_zero_iff w721339 w257781).mp h))
  have w776005 : w492497.comp ψ = w721339.comp (Ideal.Quotient.mk J) := by
    refine MvPolynomial.ringHom_ext (fun r => w076711 _ _ r) (fun i => ?_)
    rcases i with s | y
    · simp [ψ, W, w492497, w481528, IsFractionRing.lift_algebraMap, w211639, Ideal.quotientMap_mk]
    · simp only [RingHom.comp_apply, ψ, coe_eval₂Hom, eval₂_X, W, Sum.elim_inr, map_div₀, w492497, w481528,
        IsFractionRing.lift_algebraMap, w211639, Ideal.quotientMap_mk, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
      rw [div_eq_iff (w759951 y), ← map_mul, ← map_mul]
      congr 1
      refine Ideal.Quotient.eq.mpr ?_
      rw [← neg_sub]
      exact J.neg_mem (hPQ y)
  have w181546 : ∀ G ∈ J, ψ G = 0 := fun G hG => w492497.injective (by
    rw [map_zero, ← RingHom.comp_apply, w776005, RingHom.comp_apply,
      Ideal.Quotient.eq_zero_iff_mem.mpr hG, map_zero])
  let ψ' : MvPolynomial (σ ⊕ η) ℚ ⧸ J →+* w976467 := Ideal.Quotient.lift J ψ w181546
  have w782400 : Function.Injective ψ' := by
    have h : w492497.comp ψ' = w721339 := Ideal.Quotient.ringHom_ext (RingHom.ext fun G => by
      simpa [ψ'] using RingHom.congr_fun w776005 G)
    exact Function.Injective.of_comp (f := w492497) (by rw [← RingHom.coe_comp, h]; exact w257781)
  let Φ : MvPolynomial (σ ⊕ η) ℚ ⧸ J →+* w951984 g := w690386.comp ψ'
  have w734572 : Function.Injective Φ := w690386.injective.comp w782400
  let V : σ ⊕ η → w951984 g := fun i => w690386 (W i)
  have w875570 : ∀ G, Φ (Ideal.Quotient.mk J G) = aeval V G := by
    intro G
    have h : w690386.comp ψ = (aeval V).toRingHom :=
      MvPolynomial.ringHom_ext (fun r => w076711 _ _ r) (fun i => by simp [ψ, V])
    simpa [Φ, ψ'] using RingHom.congr_fun h G
  have w295866 : ∀ G ∈ J, aeval V G = 0 := fun G hG => by
    rw [← w875570, Ideal.Quotient.eq_zero_iff_mem.mpr hG, map_zero]
  have hVl : ∀ s, V (Sum.inl s) = ιR (v s) := fun s => by
    simp [V, W, w690386, w481528, IsFractionRing.lift_algebraMap, w406582, π, ιR]
  have hVr : ∀ y, V (Sum.inr y) = ιR (π (P y)) / ιR (π (Q y)) := fun y => by
    simp [V, W, w690386, w481528, map_div₀, IsFractionRing.lift_algebraMap, w406582, ιR]
  have w746756 : ∀ R : MvPolynomial σ ℚ, aeval V (rename Sum.inl R) = ιR (π R) := fun R => by
    rw [aeval_rename, show V ∘ Sum.inl = fun s => (IsScalarTower.toAlgHom ℚ (w034115 g) (w951984 g))
      (v s) from funext hVl, ← comp_aeval, AlgHom.comp_apply]
    rfl
  refine ⟨η, hη, wt, fun y => V (Sum.inr y), ?_, ?_, ?_, ?_⟩
  ·
    have hV : Sum.elim (fun s => ιR (v s)) (fun y => V (Sum.inr y)) = V :=
      funext fun i => i.casesOn (fun s => (hVl s).symm) fun _ => rfl
    have hrange : Algebra.adjoin ℚ (Set.range V) = Φ.toRatAlgHom.range := by
      rw [Algebra.adjoin_range_eq_range_aeval]
      ext z
      refine ⟨fun ⟨G, hG⟩ => ⟨Ideal.Quotient.mk J G, (w875570 G).trans hG⟩, fun ⟨a, ha⟩ => ?_⟩
      obtain ⟨G, rfl⟩ := Ideal.Quotient.mk_surjective a
      exact ⟨G, (w875570 G).symm.trans ha⟩
    rw [hV, hrange]
    exact IsIntegrallyClosed.of_equiv (AlgEquiv.ofInjective Φ.toRatAlgHom w734572).toRingEquiv
  ·
    intro y
    obtain ⟨e, he⟩ : ∃ e, π (weightedHomogeneousComponent w e (Q y)) ≠ 0 := by
      by_contra! h
      apply hQ y
      rw [RingHom.mem_ker, ← w514213 w (Q y), map_sum]
      exact Finset.sum_eq_zero fun k _ => h k
    have hcomp := w974546 _ (hPQ y) (wt y + e)
    rw [map_sub, show wt y + e = Sum.elim w wt (Sum.inr y) + e from rfl,
      w126167, w776661,
      w776661] at hcomp
    have h0 := w295866 _ hcomp
    rw [map_sub, map_mul, aeval_X, w746756, w746756, sub_eq_zero] at h0
    exact ⟨e, π (weightedHomogeneousComponent w (wt y + e) (P y)),
      π (weightedHomogeneousComponent w e (Q y)), he,
      w441033 w573381 (weightedHomogeneousComponent_isWeightedHomogeneous _ _),
      w441033 w573381 (weightedHomogeneousComponent_isWeightedHomogeneous _ _), h0⟩
  ·
    intro y
    exact ⟨P y, Q y, fun h => hQ y (RingHom.mem_ker.mpr h), hVr y⟩
  ·
    intro y
    obtain ⟨q, hqm, hq⟩ := hint y
    refine ⟨q, hqm, ?_⟩
    have h := w295866 _ hq
    rw [← AlgHom.coe_toRingHom, Polynomial.hom_eval₂] at h
    have hcomp : ((aeval (R := ℚ) V : MvPolynomial (σ ⊕ η) ℚ →ₐ[ℚ] w951984 g) :
        MvPolynomial (σ ⊕ η) ℚ →+* w951984 g).comp
        (rename (R := ℚ) (Sum.inl : σ → σ ⊕ η)).toRingHom = ιR.comp π.toRingHom :=
      RingHom.ext fun R => by simpa using w746756 R
    rw [hcomp, RingHom.coe_coe, aeval_X] at h
    exact h

private theorem w818564 {S : Subalgebra ℚ (w951984 g)} {x : w951984 g} {n : ℕ}
    (hn : 0 < n) (h : (n : w951984 g) * x ∈ S) : x ∈ S := by
  have hn' : (n : w951984 g) ≠ 0 := by
    rw [← map_natCast (algebraMap ℚ (w951984 g))]
    exact (map_ne_zero _).mpr (Nat.cast_ne_zero.mpr hn.ne')
  have h' := S.smul_mem h ((n : ℚ)⁻¹)
  rwa [Algebra.smul_def, map_inv₀, map_natCast, inv_mul_cancel_left₀ hn'] at h'

private theorem w194129 (M : ℕ) :
    ∃ q : Polynomial (MvPolynomial (w935068 g M) ℤ), q.Monic ∧
      q.eval₂ (eval₂Hom (Int.castRingHom (w951984 g)) (w131093 M))
        (algebraMap ℂ (w951984 g) (w794249 M)) = 0 := by
  rcases Nat.eq_zero_or_pos M with rfl | hM
  · refine ⟨Polynomial.X - Polynomial.C 1, Polynomial.monic_X_sub_C 1, ?_⟩
    simp [w794249]
  · have hk : 8 * M ^ 2 ≠ 0 := by positivity
    refine ⟨Polynomial.X ^ (8 * M ^ 2) - Polynomial.C 1, Polynomial.monic_X_pow_sub_C 1 hk, ?_⟩
    have h := (Complex.isPrimitiveRoot_exp (8 * M ^ 2) hk).pow_eq_one
    push_cast at h
    simp [w794249, ← map_pow, h]

theorem w811426 (hN : v276569.w785336) {M : ℕ} (hfin : w399623 g M)
    (hgr : w921191 g M) : Nonempty (w466598 g M) := by
  classical
  obtain ⟨s, hs⟩ := id hfin
  have w258903 : ∀ f : s, ∃ (D : ℕ) (G : ℕ → w034115 g),
      (∀ d, G d ∈ w666587 g M ∧ w912376 d (G d)) ∧ (f : w034115 g) = ∑ d ∈ Finset.range D, G d :=
    fun f => hgr f (by rw [← SetLike.mem_coe, hs]; exact Submodule.subset_span f.2)
  choose D G hG hfG using w258903
  set ιR : w034115 g →+* w951984 g := algebraMap (w034115 g) (w951984 g)
  let v : w935068 g M ⊕ ((Σ f : s, Fin (D f)) ⊕ Unit) → w034115 g :=
    Sum.elim (w252331 M) (Sum.elim (fun p => G p.1 p.2) fun _ => algebraMap ℂ (w034115 g) (w794249 M))
  let w : w935068 g M ⊕ ((Σ f : s, Fin (D f)) ⊕ Unit) → ℕ :=
    Sum.elim (fun _ => 1) (Sum.elim (fun p => (p.2 : ℕ)) fun _ => 0)
  have w573381 : ∀ i, w912376 (w i) (v i) := by
    rintro (a | p | _)
    exacts [w246717 M a, (hG p.1 p.2).2, w817499 _]
  have w910205 : ∀ i, v i ∈ w666587 g M := by
    rintro (a | p | _)
    exacts [w343485 M a, (hG p.1 p.2).1, w536690 M]
  have w048167 : ∀ r : MvPolynomial _ ℚ, aeval v r ∈ w666587 g M := fun r =>
    Algebra.adjoin_le (Set.range_subset_iff.mpr w910205)
      (by rw [Algebra.adjoin_range_eq_range_aeval]; exact ⟨r, rfl⟩)
  have hsub : ∀ F ∈ w666587 g M, ιR F ∈ w407475 g M := fun F hF =>
    Subalgebra.mem_map.mpr ⟨F, hF, rfl⟩
  obtain ⟨η', w018422, w895879, Y, hclosed, w525305, w733915, w980250⟩ := w536987 hN w573381
  choose w652317 w252226 w458940 using fun p : Σ f : s, Fin (D f) =>
    w026870 (w163714 hfin (hsub _ (hG p.1 p.2).1))
  choose w370372 w005949 w970954 using fun y => w026870
    (w710374 hfin (ιR.comp (aeval (R := ℚ) v).toRingHom)
      (fun r => hsub _ (w048167 r)) (w980250 y))
  let gen : ((Σ f : s, Fin (D f)) ⊕ Unit) ⊕ η' → w951984 g :=
    Sum.elim (Sum.elim (fun p => (w652317 p : w951984 g) * ιR (G p.1 p.2))
      fun _ => algebraMap ℂ (w951984 g) (w794249 M)) fun y => (w370372 y : w951984 g) * Y y
  have w432456 : algebraMap ℂ (w951984 g) (w794249 M) = ιR (algebraMap ℂ (w034115 g) (w794249 M)) :=
    IsScalarTower.algebraMap_apply ℂ (w034115 g) (w951984 g) _
  have w480402 : Algebra.adjoin ℚ (Set.range (Sum.elim (w131093 M) gen)) =
      Algebra.adjoin ℚ (Set.range (Sum.elim (fun i => ιR (v i)) Y)) := by
    apply le_antisymm
    · refine Algebra.adjoin_le (Set.range_subset_iff.mpr ?_)
      rintro (a | (p | _) | y)
      · exact Algebra.subset_adjoin ⟨Sum.inl (Sum.inl a), rfl⟩
      · exact mul_mem (natCast_mem _ _) (Algebra.subset_adjoin ⟨Sum.inl (Sum.inr (Sum.inl p)), rfl⟩)
      · exact Algebra.subset_adjoin ⟨Sum.inl (Sum.inr (Sum.inr ())), w432456.symm⟩
      · exact mul_mem (natCast_mem _ _) (Algebra.subset_adjoin ⟨Sum.inr y, rfl⟩)
    · refine Algebra.adjoin_le (Set.range_subset_iff.mpr ?_)
      rintro ((a | p | _) | y)
      · exact Algebra.subset_adjoin ⟨Sum.inl a, rfl⟩
      · exact w818564 (w252226 p)
          (Algebra.subset_adjoin ⟨Sum.inr (Sum.inl (Sum.inl p)), rfl⟩)
      · exact Algebra.subset_adjoin ⟨Sum.inr (Sum.inl (Sum.inr ())), w432456⟩
      · exact w818564 (w005949 y) (Algebra.subset_adjoin ⟨Sum.inr (Sum.inr y), rfl⟩)
  refine ⟨{
    η := ((Σ f : s, Fin (D f)) ⊕ Unit) ⊕ η'
    w330885 := inferInstance
    w958949 := inferInstance
    wt := Sum.elim (Sum.elim (fun p => (p.2 : ℕ)) fun _ => 0) w895879
    gen := gen
    root := Sum.inl (Sum.inr ())
    w139191 := rfl
    w847378 := rfl
    w857739 := ?_
    w859859 := ?_
    integral := ?_
    w362094 := ?_
    normal := ?_ }⟩
  · rintro ((p | _) | y)
    · have h := (w016911 (hG p.1 p.2).2).v172046 (w652317 p : ℤ)
      rwa [Int.cast_natCast] at h
    · show w677134 0 (algebraMap ℂ (w951984 g) (w794249 M))
      rw [w432456]
      exact w016911 (w817499 _)
    · have h := (w525305 y).v172046 (w370372 y : ℤ)
      rwa [Int.cast_natCast] at h
  · rintro ((p | _) | y)
    · exact mul_mem (natCast_mem _ _) (w860980 g M (hsub _ (hG p.1 p.2).1))
    · show algebraMap ℂ (w951984 g) (w794249 M) ∈ w165526 g M
      rw [w432456]
      exact w860980 g M (hsub _ (w536690 M))
    · obtain ⟨P, Q, -, hPQ⟩ := w733915 y
      refine mul_mem (natCast_mem _ _) ?_
      rw [hPQ]
      exact div_mem (w860980 g M (hsub _ (w048167 P)))
        (w860980 g M (hsub _ (w048167 Q)))
  · rintro ((p | _) | y)
    exacts [w458940 p, w194129 M, w970954 y]
  · intro y hy
    have hRT : Algebra.adjoin ℚ (Set.range (w131093 (g := g) M)) ≤
        Algebra.adjoin ℚ (Set.range (Sum.elim (w131093 M) gen)) :=
      Algebra.adjoin_mono (by rintro _ ⟨b, rfl⟩; exact ⟨Sum.inl b, rfl⟩)
    let N : Submodule (Algebra.adjoin ℚ (Set.range (w131093 (g := g) M))) (w951984 g) :=
      { carrier := Algebra.adjoin ℚ (Set.range (Sum.elim (w131093 M) gen))
        add_mem' := add_mem
        zero_mem' := zero_mem _
        smul_mem' := fun c _ hx => mul_mem (hRT c.2) hx }
    refine w680281 hs N (fun f hf => ?_) hy
    show ιR f ∈ Algebra.adjoin ℚ _
    rw [show f = ((⟨f, hf⟩ : s) : w034115 g) from rfl, hfG, map_sum, Finset.sum_range]
    exact sum_mem fun d _ => w818564 (w252226 ⟨⟨f, hf⟩, d⟩)
      (Algebra.subset_adjoin ⟨Sum.inr (Sum.inl (Sum.inl ⟨⟨f, hf⟩, d⟩)), rfl⟩)
  · rw [w480402]
    exact hclosed

end w439130.w611278
