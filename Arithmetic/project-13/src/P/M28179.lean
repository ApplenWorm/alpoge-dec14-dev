import P.M25788
import P.M23031
import P.M18600
import P.M01435

section

noncomputable section

namespace w439130.V.v817492

open MvPolynomial w357961.w560388.w846893
open w439130.w966260.v542217 (w007973)

section Weight

variable {σ τ S : Type} [CommRing S] (wt : σ → ℕ)

private def w800301 (n : ℕ) (P : MvPolynomial σ S) : Prop :=
  ∀ a ∈ P.support, n ≤ Finsupp.weight wt a

private lemma w508107 (n : ℕ) : w800301 wt n (0 : MvPolynomial σ S) := by
  simp [w800301]

private lemma w494896 {n : ℕ} {P Q : MvPolynomial σ S} (hP : w800301 wt n P)
    (hQ : w800301 wt n Q) : w800301 wt n (P + Q) := by
  classical
  intro a ha
  rcases Finset.mem_union.1 (support_add ha) with h | h
  exacts [hP a h, hQ a h]

private lemma w802575 {n n' : ℕ} (h : n ≤ n') {P : MvPolynomial σ S}
    (hP : w800301 wt n' P) : w800301 wt n P :=
  fun a ha => h.trans (hP a ha)

private lemma w969148 {n n' : ℕ} {P Q : MvPolynomial σ S} (hP : w800301 wt n P)
    (hQ : w800301 wt n' Q) : w800301 wt (n + n') (P * Q) := by
  classical
  intro a ha
  obtain ⟨b, hb, c, hc, rfl⟩ := Finset.mem_add.1 (support_mul P Q ha)
  rw [map_add]
  exact Nat.add_le_add (hP b hb) (hQ c hc)

private lemma w944608 {ι : Type} (s : Finset ι) (f : ι → MvPolynomial σ S) {n : ℕ}
    (h : ∀ i ∈ s, w800301 wt n (f i)) : w800301 wt n (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using w508107 wt n
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact w494896 wt (h i (by simp)) (ih fun j hj => h j (by simp [hj]))

private lemma w758569 {n : ℕ} {P : MvPolynomial σ S}
    (h : IsWeightedHomogeneous wt P n) : w800301 wt n P :=
  fun _ ha => (h (mem_support_iff.1 ha)).ge

private lemma w300340 {n : ℕ} {P : MvPolynomial σ S} (h : w800301 wt (n + 1) P) :
    weightedHomogeneousComponent wt n P = 0 := by
  classical
  ext d
  by_cases hd : Finsupp.weight wt d = n
  · have hP : P.coeff d = 0 := by
      by_contra w713276
      have := h d (mem_support_iff.2 w713276)
      omega
    simp [coeff_weightedHomogeneousComponent, hd, hP]
  · simp [coeff_weightedHomogeneousComponent, hd]

private def w728443 (n : ℕ) (P Q : MvPolynomial σ S) : Prop :=
  IsWeightedHomogeneous wt Q n ∧ w800301 wt (n + 1) (P - Q)

private lemma w728443.v834982 {n : ℕ} {P Q : MvPolynomial σ S} (h : w728443 wt n P Q) :
    w800301 wt n P := by
  have := w494896 wt (w758569 wt h.1) (w802575 wt n.le_succ h.2)
  simpa using this

private lemma w728443.mul {n n' : ℕ} {P Q P' Q' : MvPolynomial σ S} (h : w728443 wt n P Q)
    (h' : w728443 wt n' P' Q') : w728443 wt (n + n') (P * P') (Q * Q') := by
  refine ⟨h.1.mul h'.1, ?_⟩
  have e : P * P' - Q * Q' = (P - Q) * P' + Q * (P' - Q') := by ring
  rw [e]
  refine w494896 wt ?_ ?_
  · exact w802575 wt (by omega) (w969148 wt h.2 (h'.v834982 wt))
  · exact w802575 wt (by omega) (w969148 wt (w758569 wt h.1) h'.2)

private lemma w728443.pow {n : ℕ} {P Q : MvPolynomial σ S} (h : w728443 wt n P Q) (k : ℕ) :
    w728443 wt (k * n) (P ^ k) (Q ^ k) := by
  induction k with
  | zero =>
    simp only [pow_zero, zero_mul]
    exact ⟨isWeightedHomogeneous_one S wt, by rw [sub_self]; exact w508107 wt _⟩
  | succ k ih =>
    rw [pow_succ, pow_succ, Nat.succ_mul]
    exact ih.mul wt h

variable (w895879 : τ → ℕ)

private lemma w399065 (f g : MvPolynomial σ S →ₐ[S] MvPolynomial τ S)
    (hX : ∀ v, w728443 w895879 (wt v) (f (X v)) (g (X v))) (a : σ →₀ ℕ) (c : S) :
    w728443 w895879 (Finsupp.weight wt a) (f (monomial a c)) (g (monomial a c)) := by
  induction a using Finsupp.induction with
  | zero =>
    simp only [map_zero, monomial_zero', algHom_C, algebraMap_eq]
    exact ⟨isWeightedHomogeneous_C w895879 c, by rw [sub_self]; exact w508107 w895879 _⟩
  | single_add v k a _ _ ih =>
    rw [monomial_single_add, map_mul, map_mul, map_pow, map_pow, map_add, Finsupp.weight_single,
      smul_eq_mul]
    exact ((hX v).pow w895879 k).mul w895879 ih

private lemma w623855 (f g : MvPolynomial σ S →ₐ[S] MvPolynomial τ S)
    (hX : ∀ v, w728443 w895879 (wt v) (f (X v)) (g (X v))) {n : ℕ} (a : σ →₀ ℕ) (c : S)
    (ha : n ≤ Finsupp.weight wt a) :
    w800301 w895879 n (f (monomial a c)) ∧ weightedHomogeneousComponent w895879 n (f (monomial a c)) =
      g (weightedHomogeneousComponent wt n (monomial a c)) := by
  classical
  have hc := w399065 wt w895879 f g hX a c
  refine ⟨w802575 w895879 ha (hc.v834982 w895879), ?_⟩
  rcases ha.eq_or_lt with h | h
  · rw [weightedHomogeneousComponent_eq_self (isWeightedHomogeneous_monomial wt a c h.symm)]
    rw [← h] at hc
    have e : f (monomial a c) = g (monomial a c) + (f (monomial a c) - g (monomial a c)) := by
      ring
    rw [e, map_add, weightedHomogeneousComponent_eq_self hc.1, w300340 w895879 hc.2,
      add_zero]
  · rw [weightedHomogeneousComponent_of_mem
      ((mem_weightedHomogeneousSubmodule _ _ _ _).2 (isWeightedHomogeneous_monomial wt a c rfl)),
]
    simp only [h.ne, ↓reduceIte, map_zero]
    exact w300340 w895879 (w802575 w895879 h (hc.v834982 w895879))

private lemma w356932 (f g : MvPolynomial σ S →ₐ[S] MvPolynomial τ S)
    (hX : ∀ v, w728443 w895879 (wt v) (f (X v)) (g (X v))) {n : ℕ} {P : MvPolynomial σ S}
    (hP : w800301 wt n P) :
    w800301 w895879 n (f P) ∧
      weightedHomogeneousComponent w895879 n (f P) = g (weightedHomogeneousComponent wt n P) := by
  classical
  rw [P.as_sum]
  simp only [map_sum]
  exact ⟨w944608 w895879 _ _ fun a ha => (w623855 wt w895879 f g hX a _ (hP a ha)).1,
    Finset.sum_congr rfl fun a ha => (w623855 wt w895879 f g hX a _ (hP a ha)).2⟩

end Weight

private lemma w452463 {p : ℕ} [Fact p.Prime] {R : Type} [CommRing R] (n : ℕ)
    (A B B' : WittVector p R) (h : ∀ i < n, B.coeff i = B'.coeff i) (j : ℕ) (hj : j < n) :
    (A + B).coeff j = (A + B').coeff j := by
  have hB : WittVector.truncate n B = WittVector.truncate n B' := by
    ext i
    simp only [WittVector.coeff_truncate]
    exact h i i.2
  have e : WittVector.truncate n (A + B) = WittVector.truncate n (A + B') := by
    rw [map_add, map_add, hB]
  have := congrArg (TruncatedWittVector.coeff ⟨j, hj⟩) e
  rwa [WittVector.coeff_truncate, WittVector.coeff_truncate] at this

private lemma w345285 {p : ℕ} [Fact p.Prime] {m : ℕ} {S ι κ : Type} [CommRing S]
    (x : w300491 p ι S) (x' : w300491 p ι (v129527 S fun _ : κ => m + 1))
    (φ : v129527 S (fun _ : ι => m + 1) →+* v129527 S fun _ : κ => m + 1) (hC : ∀ s, φ (C s) = C s)
    (w221785 : ∀ v : v973332 (fun _ : ι => m + 1),
      φ (X v) = (x' v.1.1 - WittVector.map C (x v.1.1)).coeff v.1.2)
    (l : ι) (j : ℕ) (hj : j < m + 1) :
    (WittVector.map φ (WittVector.map C (x l) + w317477 p (fun _ : ι => m + 1) S l)).coeff j =
      (x' l).coeff j := by
  have hA : WittVector.map φ (WittVector.map C (x l)) = WittVector.map C (x l) :=
    WittVector.ext fun n => by simp [WittVector.map_coeff, hC]
  have e : x' l = WittVector.map C (x l) + (x' l - WittVector.map C (x l)) := by ring
  rw [map_add, hA, e]
  refine w452463 (m + 1) _ _ _ (fun i hi => ?_) j hj
  simp only [WittVector.map_coeff, w317477, WittVector.coeff_mk, hi, ↓reduceDIte]
  exact w221785 ⟨(l, i), hi⟩

theorem w385495 : w684324 := by
  intro p _ m K S ι κ _ _ _ _ Q x J x' w hQ w745081
  let φ : v129527 S (fun _ : ι => m + 1) →ₐ[S] v129527 S fun _ : κ => m + 1 :=
    aeval fun v => (x' v.1.1 - WittVector.map C (x v.1.1)).coeff v.1.2
  have w000881 : ev K _ x' Q = φ (shift p m x Q) := by
    have h1 : φ (shift p m x Q) = (φ.restrictScalars K) (shift p m x Q) := rfl
    rw [h1, shift, w968919]
    unfold ev
    congr 2
    funext v
    exact (w345285 x x' φ (fun s => by simp [φ]) (fun v => by simp [φ]) v.1.1 v.1.2
      v.2).symm
  have hX : ∀ v : v973332 (fun _ : ι => m + 1),
      w728443 (fun v : v973332 (fun _ : κ => m + 1) => w724118 p m v.1.2) (w724118 p m v.1.2)
        (φ (X v)) (v957874 p m J (X v)) := by
    intro v
    refine ⟨?_, ?_⟩
    · simp only [v957874, aeval_X]
      exact IsWeightedHomogeneous.sum _ _ _ fun k _ =>
        (isWeightedHomogeneous_X S (fun v : v973332 (fun _ : κ => m + 1) => w724118 p m v.1.2)
          _).C_mul _
    · change w652623 p m (w724118 p m v.1.2 + 1) (φ (X v) - v957874 p m J (X v))
      simpa [φ, aeval_X] using w745081 v
  rw [w000881]
  exact w356932 (fun v : v973332 (fun _ : ι => m + 1) => w724118 p m v.1.2) _ φ (v957874 p m J)
    hX hQ

end w439130.V.v817492

end

end

section

noncomputable section
namespace w439130.V.v817492
open MvPolynomial w357961.w560388.w846893

section w806029
variable {F Ω V : Type}

private def w742464 [CommRing F] [CommRing Ω] [Algebra F Ω] (l : Ω →ₗ[F] F) :
    MvPolynomial V Ω →+ MvPolynomial V F where
  toFun := AddMonoidAlgebra.map l.toAddMonoidHom
  map_zero' := AddMonoidAlgebra.map_zero _
  map_add' := AddMonoidAlgebra.map_add _

private theorem w866148 [CommRing F] [CommRing Ω] [Algebra F Ω] (l : Ω →ₗ[F] F)
    (q : MvPolynomial V Ω) (n : V →₀ ℕ) : (w742464 l q).coeff n = l (q.coeff n) :=
  rfl

private theorem w626422 [CommRing F] [CommRing Ω] [Algebra F Ω] (l : Ω →ₗ[F] F)
    (c : MvPolynomial V Ω) (g : MvPolynomial V F) :
    w742464 l (c * map (algebraMap F Ω) g) = w742464 l c * g := by
  classical
  ext n
  rw [w866148, coeff_mul, coeff_mul, map_sum]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [coeff_map, w866148, mul_comm, ← Algebra.smul_def, map_smul, smul_eq_mul,
    mul_comm]

open Classical in
private theorem w769452 [Field F] [Field Ω] [Algebra F Ω] (q : MvPolynomial V Ω) :
    let b := Module.Basis.ofVectorSpace F Ω
    q = ∑ k ∈ q.support.biUnion fun n => (b.repr (q.coeff n)).support,
      C (b k) * map (algebraMap F Ω) (w742464 (b.coord k) q) := by
  intro b
  ext n
  rw [coeff_sum]
  simp only [coeff_C_mul, coeff_map, w866148, Module.Basis.coord_apply]
  have hsub : (b.repr (q.coeff n)).support ⊆
      q.support.biUnion fun n => (b.repr (q.coeff n)).support := by
    by_cases hn : n ∈ q.support
    · exact Finset.subset_biUnion_of_mem (fun n => (b.repr (q.coeff n)).support) hn
    · rw [notMem_support_iff.mp hn, map_zero, Finsupp.support_zero]
      exact Finset.empty_subset _
  conv_lhs => rw [← b.linearCombination_repr (q.coeff n), Finsupp.linearCombination_apply]
  rw [Finsupp.sum_of_support_subset _ hsub (fun i a => a • b i) fun i _ => zero_smul F (b i)]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Algebra.smul_def, mul_comm]

open Classical in
private theorem w292754 [Field F] [Field Ω] [Algebra F Ω]
    (S : Set (MvPolynomial V F)) (f₀ : MvPolynomial V F) (s : MvPolynomial V Ω) (a : V → Ω)
    (hs : eval a s ≠ 0)
    (hmem : s * map (algebraMap F Ω) f₀ ∈ Ideal.span (map (algebraMap F Ω) '' S)) :
    ∃ q : MvPolynomial V F, eval a (map (algebraMap F Ω) q) ≠ 0 ∧ q * f₀ ∈ Ideal.span S := by
  set b := Module.Basis.ofVectorSpace F Ω
  have hk : ∃ k, eval a (map (algebraMap F Ω) (w742464 (b.coord k) s)) ≠ 0 := by
    by_contra h
    simp only [not_exists, not_not] at h
    apply hs
    rw [w769452 (F := F) s, map_sum]
    exact Finset.sum_eq_zero fun k _ => by rw [map_mul, h k, mul_zero]
  obtain ⟨k, hk⟩ := hk
  refine ⟨w742464 (b.coord k) s, hk, ?_⟩
  rw [← Ideal.submodule_span_eq] at hmem
  obtain ⟨t, ht, c, hc⟩ := (Submodule.mem_span_image_iff_exists_fun _).1 hmem
  rw [← w626422, ← hc, map_sum]
  refine Ideal.sum_mem _ fun i _ => ?_
  rw [smul_eq_mul, w626422]
  exact Ideal.mul_mem_left _ _ (Ideal.subset_span (ht i.2))

end w806029

section w610532
variable {R F Ω V : Type} [CommRing R] [IsDomain R] [Field F] [Algebra R F] [IsFractionRing R F]
  [Field Ω] [Algebra F Ω]

omit [IsDomain R] [IsFractionRing R F] in
private theorem w153739 (b : R) (q : MvPolynomial V F)
    (hq : ∀ y ∈ q.coeffs, IsLocalization.IsInteger R (b • y)) :
    ∃ q' : MvPolynomial V R, map (algebraMap R F) q' = C (algebraMap R F b) * q := by
  have hr : C (algebraMap R F b) * q ∈ Set.range (map (algebraMap R F)) := by
    rw [mem_range_map_iff_coeffs_subset]
    intro y hy
    obtain ⟨n, hn, rfl⟩ := mem_coeffs_iff.mp hy
    rw [mem_support_iff, coeff_C_mul] at hn
    rw [coeff_C_mul]
    have w516914 : q.coeff n ∈ q.coeffs :=
      coeff_mem_coeffs n (right_ne_zero_of_mul hn)
    obtain ⟨r, hr⟩ := hq _ w516914
    exact ⟨r, by rw [hr, Algebra.smul_def]⟩
  exact hr

open Classical in
private theorem w121887 (S : Set (MvPolynomial V R)) (f₀ : MvPolynomial V R)
    (q : MvPolynomial V F) (a : V → Ω) (hq : eval a (map (algebraMap F Ω) q) ≠ 0)
    (hmem : q * map (algebraMap R F) f₀ ∈ Ideal.span (map (algebraMap R F) '' S)) :
    ∃ t : MvPolynomial V R, eval a (map ((algebraMap F Ω).comp (algebraMap R F)) t) ≠ 0 ∧
      t * f₀ ∈ Ideal.span S := by
  rw [← Ideal.submodule_span_eq] at hmem
  obtain ⟨u, hu, c, hc⟩ := (Submodule.mem_span_image_iff_exists_fun _).1 hmem
  obtain ⟨b, hb⟩ := IsLocalization.exist_integer_multiples_of_finset (nonZeroDivisors R)
    ((insert q (Finset.univ.image c)).biUnion fun y => y.coeffs)
  have hint : ∀ y ∈ insert q (Finset.univ.image c), ∃ y' : MvPolynomial V R,
      map (algebraMap R F) y' = C (algebraMap R F b) * y := fun y hy =>
    w153739 (b : R) y fun z hz => hb z (Finset.mem_biUnion.mpr ⟨y, hy, hz⟩)
  obtain ⟨t, ht⟩ := hint q (Finset.mem_insert_self _ _)
  choose c' hc' using fun i => hint (c i)
    (Finset.mem_insert_of_mem (Finset.mem_image_of_mem c (Finset.mem_univ i)))
  have w055743 : algebraMap R F b ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective R F)).mpr (nonZeroDivisors.coe_ne_zero b)
  refine ⟨t, ?_, ?_⟩
  · rw [← map_map, ht, map_mul, map_C, map_mul, eval_C]
    exact mul_ne_zero ((map_ne_zero_iff _ (algebraMap F Ω).injective).mpr w055743) hq
  · have heq : t * f₀ = ∑ i, c' i * (i : MvPolynomial V R) := by
      apply map_injective _ (IsFractionRing.injective R F)
      rw [map_mul, ht, map_sum, mul_assoc, ← hc, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_mul, hc' i, smul_eq_mul, mul_assoc]
    rw [heq]
    exact Ideal.sum_mem _ fun i _ => Ideal.mul_mem_left _ _ (Ideal.subset_span (hu i.2))

end w610532

open Classical in
private theorem w433805 {R Ω V : Type} [CommRing R] [IsDomain R] [Field Ω]
    (e : R →+* Ω) (he : Function.Injective e) (S : Set (MvPolynomial V R)) (f₀ : MvPolynomial V R)
    (s : MvPolynomial V Ω) (a : V → Ω) (hs : eval a s ≠ 0)
    (hmem : s * map e f₀ ∈ Ideal.span (map e '' S)) :
    ∃ t : MvPolynomial V R, eval a (map e t) ≠ 0 ∧ t * f₀ ∈ Ideal.span S := by
  let _ : Algebra (FractionRing R) Ω := (IsFractionRing.lift he).toAlgebra
  have hcomp : (algebraMap (FractionRing R) Ω).comp (algebraMap R (FractionRing R)) = e :=
    RingHom.ext fun r => IsFractionRing.lift_algebraMap he r
  have w428092 : ∀ q : MvPolynomial V R, map e q =
      map (algebraMap (FractionRing R) Ω) (map (algebraMap R (FractionRing R)) q) := fun q => by
    rw [map_map, hcomp]
  have w990265 : ⇑(map e : MvPolynomial V R →+* MvPolynomial V Ω) = fun q =>
      map (algebraMap (FractionRing R) Ω) (map (algebraMap R (FractionRing R)) q) := funext w428092
  rw [w428092, w990265] at hmem
  obtain ⟨q, hq, w669221⟩ := w292754
    (map (algebraMap R (FractionRing R)) '' S) _ s a hs (by simpa only [Set.image_image] using hmem)
  obtain ⟨t, ht, w351931⟩ := w121887 S f₀ q a hq w669221
  exact ⟨t, by rwa [hcomp] at ht, w351931⟩

section Variables
variable {m : ℕ} {K ι : Type} [Field K] (T : Finset ι)

private def w859401 (v : v973332 fun _ : ι => m + 1) (h : v.1.1 ∈ T) : v973332 fun _ : T => m + 1 :=
  ⟨(⟨v.1.1, h⟩, v.1.2), v.2⟩

private def w448939 (w : v973332 fun _ : T => m + 1) : v973332 fun _ : ι => m + 1 :=
  ⟨(w.1.1.1, w.1.2), w.2⟩

private def w799342 [DecidableEq ι] :
    MvPolynomial (v973332 fun _ : ι => m + 1) K →ₐ[K]
      MvPolynomial (v973332 fun _ : ι => m + 1) (MvPolynomial (v973332 fun _ : T => m + 1) K) :=
  aeval fun v => if h : v.1.1 ∈ T then C (X (w859401 T v h)) else X v

private def w904717 :
    MvPolynomial (v973332 fun _ : ι => m + 1) (MvPolynomial (v973332 fun _ : T => m + 1) K) →+*
      MvPolynomial (v973332 fun _ : ι => m + 1) K :=
  eval₂Hom (rename (w448939 T)).toRingHom X

private theorem w939886 [DecidableEq ι] (q : MvPolynomial (v973332 fun _ : ι => m + 1) K) :
    w904717 T (w799342 T q) = q := by
  induction q using MvPolynomial.induction_on with
  | C r => simp [w799342, w904717, MvPolynomial.algebraMap_apply]
  | add p q hp hq => rw [map_add, map_add, hp, hq]
  | mul_X p v hp =>
    rw [map_mul, map_mul, hp]
    congr 1
    by_cases h : v.1.1 ∈ T
    · simp only [w799342, w904717, aeval_X, h, dite_true, coe_eval₂Hom, eval₂_C]
      rw [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, rename_X]
      rfl
    · simp [w799342, w904717, h]

end Variables

private theorem w695311 {p : ℕ} {ι : Type} (K : Type) [Field K] (d : ι → ℕ) {S : Type} [CommRing S]
    [Algebra K S] (z : w300491 p ι S) (v : v973332 d) : ev K d z (X v) = (z v.1.1).coeff v.1.2 :=
  aeval_X _ _

private theorem w666570 {p : ℕ} {m : ℕ} {K Ω ι : Type} [Field K] [Field Ω]
    [Algebra K Ω] [DecidableEq ι] (T : Finset ι) (x : w300491 p ι Ω)
    (q : MvPolynomial (v973332 fun _ : ι => m + 1) K) :
    w881610 T x q =
      map (ev K (fun _ : T => m + 1) fun l => x l).toRingHom (w799342 T q) := by
  induction q using MvPolynomial.induction_on with
  | C r => simp [w881610, w799342, MvPolynomial.algebraMap_apply]
  | add p q hp hq => rw [map_add, map_add, map_add, hp, hq]
  | mul_X p v hp =>
    rw [map_mul, map_mul, map_mul, hp]
    congr 1
    by_cases h : v.1.1 ∈ T
    · simp only [w881610, w573376, aeval_X, h, ↓reduceIte, AlgHom.toRingHom_eq_coe,
        w799342, w859401, ↓reduceDIte, map_C, RingHom.coe_coe, C_inj]
      exact (w695311 K (fun _ : T => m + 1) (fun l => x l) ⟨(⟨v.1.1, h⟩, v.1.2), v.2⟩).symm
    · simp [w881610, w799342, h]

private theorem w593904 {p : ℕ} {m : ℕ} {K Ω ι : Type} [Field K] [Field Ω] [Algebra K Ω]
    (T : Finset ι) (x : w300491 p ι Ω)
    (u : MvPolynomial (v973332 fun _ : ι => m + 1) (MvPolynomial (v973332 fun _ : T => m + 1) K)) :
    ev K (fun _ : ι => m + 1) x (w904717 T u) =
      eval (w573376 x) (map (ev K (fun _ : T => m + 1) fun l => x l).toRingHom u) := by
  induction u using MvPolynomial.induction_on with
  | C r =>
    have hr : (ev K (fun _ : ι => m + 1) x).comp (rename (w448939 T)) =
        ev K (fun _ : T => m + 1) fun l => x l := by
      apply MvPolynomial.algHom_ext
      intro w
      simp only [AlgHom.comp_apply, rename_X, w695311]
      rfl
    simp only [w904717, coe_eval₂Hom, eval₂_C, map_C, eval_C]
    exact DFunLike.congr_fun hr r
  | add p q hp hq => rw [map_add, map_add, map_add, map_add, hp, hq]
  | mul_X p v hp =>
    rw [map_mul, map_mul, map_mul, map_mul, hp]
    simp [w904717, ev, w573376]

theorem w570502 : w331910 := by
  intro p _ m K Ω ι _ _ _ _ T x hInj G f s hs hmem
  obtain ⟨t, ht, w351931⟩ := w433805
    (ev K (fun _ : T => m + 1) fun l => x l).toRingHom hInj (w799342 T '' G) (w799342 T f) s
    (w573376 x) hs (by
      have w990265 : ⇑(w881610 T x) = fun q =>
          map (ev K (fun _ : T => m + 1) fun l => x l).toRingHom (w799342 T q) :=
        funext (w666570 T x)
      rw [w990265] at hmem
      simpa only [Set.image_image] using hmem)
  refine ⟨w904717 T t, ?_, ?_⟩
  · rw [w593904]
    exact ht
  · have h := Ideal.mem_map_of_mem (w904717 T) w351931
    rw [Ideal.map_span, Set.image_image] at h
    simp only [w939886, Set.image_id'] at h
    rwa [map_mul, w939886] at h

end w439130.V.v817492

end

end

section

namespace w439130.V.v817492

theorem w646722 : w503573 :=
  w498650 w136804 w570502

end w439130.V.v817492

end
