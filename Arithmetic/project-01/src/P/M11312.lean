import P.M23467
import P.M39277
import P.M29726
import P.M41823
set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace w955610
open MvPolynomial IntermediateField Filter E291425 ENNReal
noncomputable section

theorem w074496 {K : Type} [Field K] (V : ValuationSubring K) (a : K) : V.valuation a < 1 ↔ a = 0 ∨ a⁻¹ ∉ V :=
  V.mem_nonunits_iff.symm.trans V.mem_nonunits_iff_or
theorem w957377 {K L : Type} [Field K] [Field L] (V : ValuationSubring L) (f : K →+* L) (a : K) :
    (V.comap f).valuation a < 1 ↔ V.valuation (f a) < 1 := by
  simp [w074496]
theorem w031651 {I K : Type} [Field K] (U : Ultrafilter I) (V : ValuationSubring K) :
    ∃ V' : ValuationSubring (Germ (U : Filter I) K), ∀ a : I → K, ((a : Germ (U : Filter I) K) ∈ V' ↔ ∀ᶠ k in U, a k ∈ V) ∧
      (V'.valuation (a : Germ (U : Filter I) K) < 1 ↔ ∀ᶠ k in U, V.valuation (a k) < 1) := by
  let V' : ValuationSubring (Germ (U : Filter I) K) :=
    { carrier := {a | Germ.LiftPred (· ∈ V) a}
      mul_mem' := fun {a b} => Germ.inductionOn₂ a b fun f g hf hg => (Eventually.and hf hg).mono fun k h => V.mul_mem _ _ h.1 h.2
      add_mem' := fun {a b} => Germ.inductionOn₂ a b fun f g hf hg => (Eventually.and hf hg).mono fun k h => V.add_mem _ _ h.1 h.2
      one_mem' := Eventually.of_forall fun _ => V.one_mem
      zero_mem' := Eventually.of_forall fun _ => V.zero_mem
      neg_mem' := fun {a} => Germ.inductionOn a fun f hf => Eventually.mono hf fun k h => V.neg_mem _ h
      mem_or_inv_mem' := fun a => Germ.inductionOn a fun f =>
        Ultrafilter.eventually_or.1 (Eventually.of_forall fun k => V.mem_or_inv_mem (f k)) }
  refine ⟨V', fun a => ⟨Iff.rfl, ?_⟩⟩
  simp only [w074496, Ultrafilter.eventually_or, Ultrafilter.eventually_not]
  exact or_congr Germ.coe_eq Iff.rfl

theorem w446903 {ι R K : Type} [CommSemiring R] [CommSemiring K] [Algebra R K] {P : MvPolynomial ι R} {m : ℕ}
    (hP : P.IsHomogeneous m) (c : K) (y : ι → K) : aeval (fun i => c * y i) P = c ^ m * aeval y P := by
  conv_lhs => rw [P.as_sum]
  conv_rhs => rw [P.as_sum]
  simp only [map_sum, Finset.mul_sum, aeval_monomial]
  refine Finset.sum_congr rfl fun d hd => ?_
  have hw := hP (mem_support_iff.mp hd)
  simp only [Finsupp.weight_apply, smul_eq_mul, Pi.one_apply, mul_one, Finsupp.sum] at hw
  simp only [Finsupp.prod, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, hw]
  ring
theorem w318807 {ι k : Type} [Field k] {I : Ideal (MvPolynomial ι k)} {P : MvPolynomial ι k}
    (h : ∀ m, homogeneousComponent m P ∈ I) : P ∈ I := by
  rw [← sum_homogeneousComponent P]
  exact I.sum_mem fun m _ => h m
theorem w748033 {ι k A B : Type} [CommSemiring k] [CommSemiring A] [CommSemiring B] [Algebra k A] [Algebra k B] [Algebra A B]
    [IsScalarTower k A B] (z : ι → A) (P : MvPolynomial ι k) :
    aeval (fun i => algebraMap A B (z i)) P = algebraMap A B (aeval z P) := aeval_algebraMap_apply B z P
theorem w127938 {ι k F Ω : Type} [Field k] [Field F] [Field Ω] [Algebra k F] [Algebra k Ω] [Algebra F Ω]
    [IsScalarTower k F Ω] {c : Ω} (hc : Transcendental F c) (z : ι → F) {P : MvPolynomial ι k}
    (h : aeval (fun i => c * algebraMap F Ω (z i)) P = 0) (m : ℕ) : aeval z (homogeneousComponent m P) = 0 := by
  have : ∑ i ∈ Finset.range (P.totalDegree + 1), Polynomial.monomial i (aeval z (homogeneousComponent i P)) = 0 := by
    refine transcendental_iff.1 hc _ ?_
    rw [← h]
    conv_rhs => rw [← sum_homogeneousComponent P]
    simp only [map_sum, Polynomial.aeval_monomial, w446903 (homogeneousComponent_isHomogeneous _ _),
      w748033, mul_comm]
  by_cases hm : m ∈ Finset.range (P.totalDegree + 1)
  · simpa [Polynomial.coeff_monomial, hm] using congrArg (Polynomial.coeff · m) this
  · rw [homogeneousComponent_eq_zero _ _ (by simpa using hm), map_zero]
theorem w221077 {ι k Ω : Type} [CommRing k] [CommRing Ω] [Algebra k Ω] (A : Subring Ω) {y : ι → Ω} (hy : ∀ i, y i ∈ A)
    {P : MvPolynomial ι k} (hP : ∀ α, algebraMap k Ω (P.coeff α) ∈ A) : aeval y P ∈ A := by
  rw [aeval_def, eval₂_eq]
  exact sum_mem fun α _ => mul_mem (hP α) (prod_mem fun i _ => pow_mem (hy i) _)
theorem w397785 {ι k A B : Type} [CommRing k] [CommRing A] [CommRing B] [Algebra k A] [Algebra k B] (ρ : A →+* B)
    (y : ι → A) {P : MvPolynomial ι k} (hP : ∀ α, ρ (algebraMap k A (P.coeff α)) = algebraMap k B (P.coeff α)) :
    ρ (aeval y P) = aeval (ρ ∘ y) P := by
  simp only [aeval_def, eval₂_eq, map_sum, map_mul, map_prod, map_pow, hP, Function.comp_apply]
theorem w807359 {ι k K L : Type} [Field k] [Field K] [Field L] [Algebra k K] [Algebra k L] (φ : K →ₐ[k] L) (y : ι → K) :
    w001567 k (φ ∘ y) = w001567 k y := by
  ext P
  exact (Eq.congr_left (comp_aeval_apply y φ P).symm).trans (map_eq_zero φ)
theorem w241103 {ι k Ω : Type} [Field k] [Field Ω] [Algebra k Ω] (E : IntermediateField k Ω) (x : ι → Ω)
    (hx : AlgebraicIndependent k x) (h : ∀ i, IsAlgebraic E (x i)) : Cardinal.mk ι ≤ Algebra.trdeg k E := by
  have := C.w096742 k E (algebraicClosure E Ω)
  rw [trdeg_eq_zero (R := E), add_zero] at this
  rw [this]
  exact AlgebraicIndependent.cardinalMk_le_trdeg (x := fun i => (⟨x i, mem_algebraicClosure_iff.2 (h i)⟩ : algebraicClosure E Ω))
    (AlgebraicIndependent.of_comp ((algebraicClosure E Ω).val.restrictScalars k) hx)
theorem w723886 {k Ω : Type} [Field k] [Field Ω] [Algebra k Ω] (s : Set Ω) : v159054 k s ≤ Cardinal.mk s := by
  obtain ⟨b, hb⟩ := exists_isTranscendenceBasis k (adjoin k s)
  have h := (AlgebraicIndependent.matroid k Ω).cRk_le_cardinalMk s
  rw [← Matroid.cRk_closure] at h
  have h1 := hb.1.map' (f := (adjoin k s).val) Subtype.val_injective
  rw [v159054, ← hb.cardinalMk_eq_trdeg, ← Cardinal.mk_range_eq _ h1.injective]
  refine le_trans (Matroid.Indep.cardinalMk_le_cRk_of_subset (AlgebraicIndependent.matroid_indep_iff.2 h1.to_subtype_range) ?_) h
  rintro _ ⟨i, rfl⟩
  rw [AlgebraicIndependent.matroid_closure_eq]
  exact isAlgebraic_adjoin_iff.1 (isAlgebraic_algebraMap (i : adjoin k s))
theorem w923270 {k Ω : Type} [Field k] [Field Ω] [Algebra k Ω] {E Φ : IntermediateField k Ω} (h : E ≤ Φ) {t : ℕ}
    (h1 : Algebra.trdeg k E = t) (h2 : Algebra.trdeg k Φ = t) : ∀ a ∈ Φ, IsAlgebraic E a := C.w540108 h (by
  have := C.w150186 h
  rw [h1, h2, add_comm] at this
  exact nonpos_iff_eq_zero.1 ((Cardinal.add_nat_le_add_nat_iff t).1 (by rw [zero_add, this])))
theorem w534159 {k Ω : Type} [Field k] [Field Ω] [Algebra k Ω] {E Φ : IntermediateField k Ω}
    (h : ∀ a ∈ Φ, IsAlgebraic E a) {a : Ω} (ha : IsAlgebraic Φ a) : IsAlgebraic E a := by
  have : IsAlgebraic (algebraicClosure E Ω) a := IsAlgebraic.tower_top_of_subalgebra_le (A := Φ.toSubalgebra)
    (B := ((algebraicClosure E Ω).restrictScalars k).toSubalgebra) (fun a h' => mem_algebraicClosure_iff.2 (h a h')) ha
  exact this.restrictScalars E
theorem w794989 {s : Set ℕ} (h : w418408 s) (b : ℤ) : w418408 {k : ℕ | ((k : ℤ) + b).toNat ∈ s} := by
  obtain ⟨c, rfl | rfl⟩ := b.eq_nat_or_neg
  · exact (w667994 s c).2 h
  · refine (w667994 _ c).1 (h.mono fun k hk => ?_)
    simpa using hk
theorem w742478 {W : Ultrafilter ℕ} (hW : ∀ s, w418408 s → s ∉ W) (c : ℕ) : ∀ᶠ k in W, c ≤ k :=
  (Ultrafilter.eventually_not.2 (hW _ (w418408.v910795 (Set.finite_lt_nat c)))).mono fun _ h => not_lt.1 h

section
variable {k : Type} [Field k] (S : w593071 k) {K L : Type} [Field K] [Field L] [Algebra k K] [Algebra k L]
theorem w241273 (ρ : K →+* L) (h : ∀ i α, ρ (algebraMap k K ((S.F i).coeff α)) = algebraMap k L ((S.F i).coeff α))
    (J : ℕ) (y : S.ι → K) : S.v987712^[J] (ρ ∘ y) = ρ ∘ S.v987712^[J] y := by
  induction J with
  | zero => rfl
  | succ J ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
    exact funext fun i => (w397785 ρ _ (h i)).symm
theorem w478154 (φ : K →ₐ[k] L) (J : ℕ) (y : S.ι → K) : S.v987712^[J] (φ ∘ y) = φ ∘ S.v987712^[J] y :=
  w241273 S φ.toRingHom (fun _ _ => φ.commutes _) J y
theorem w642119 (w : ℕ → S.ι → K) (h : ∀ u, S.v987712 (w (u + 1)) = w u) (u J : ℕ) : S.v987712^[J] (w (u + J)) = w u := by
  induction J with
  | zero => rfl
  | succ J ih => rw [Function.iterate_succ_apply, ← add_assoc, h, ih]
theorem w993386 (A : Subring K) (h : ∀ i α, algebraMap k K ((S.F i).coeff α) ∈ A) (J : ℕ) {y : S.ι → K}
    (hy : ∀ i, y i ∈ A) : ∀ i, S.v987712^[J] y i ∈ A := by
  induction J with
  | zero => exact hy
  | succ J ih => rw [Function.iterate_succ_apply']; exact fun i => w221077 A ih (h i)
variable [IsAlgClosed k]
theorem w927956 {y : S.ι → K} (h : S.w662836 y) (J : ℕ) : S.w662836 (S.v987712^[J] y) :=
  Function.Iterate.rec S.w662836 h (fun _ h => h.v987712) J
theorem w704288 : Algebra.trdeg k (S.R ⧸ S.I) = S.n := by
  obtain ⟨Ω, _, _, y, hy, -⟩ := S.w211147
  rw [← (S.w023851 hy.ge).1 hy, D.w911380, show w001567 k y = S.I from hy]
theorem w396450 (O : ValuationSubring K) (hO : Over k O) (J : ℕ) {y : S.ι → K} (h : S.w662836 y)
    (hy : ∀ i, S.v987712^[J] y i ∈ O) : ∀ i, y i ∈ O := by
  induction J generalizing y with
  | zero => exact hy
  | succ J ih =>
    refine fun i => (D.w466619 _ _).1 (S.w757424 h i) O fun a ha => ?_
    rw [Algebra.adjoin_range_eq_range_aeval] at ha
    obtain ⟨P, rfl⟩ := ha
    exact w221077 O.toSubring (ih h.v987712 hy) fun _ => hO _
end

section
variable {σ : w816080} {Ω : Type} [Field Ω] [Algebra w687479 Ω]
theorem w942121 {τ : Type} (y : τ → σ.Q) (P : MvPolynomial τ w687479) :
    aeval y P = 0 ↔ ∀ᶠ i in σ.U, aeval (fun j => σ.rep (y j) i) P = 0 := by
  rw [← eventually_const (f := (σ.U : Filter σ.I)) (p := aeval y P = 0)]
  exact eventually_congr (((σ.w081756 (aeval y P) 0 0 0).and (σ.w529034 y P)).mono fun i h => by
    rw [← h.2, h.1.2.2.2.2.2])
theorem w166475 (S : w911996 w687479) (x) (n : σ.I → ℕ) : ∀ᶠ i in σ.U, (fun j => σ.rep (σ.w059429 S x n j) i) = S.v987712^[n i] x :=
  (eventually_all.2 fun j => σ.w992459 fun i => S.v987712^[n i] x j).mono fun _ h => funext h
theorem w005592 (S : w911996 w687479) (x) (n : σ.I → ℕ) (P : S.R) :
    aeval (σ.w059429 S x n) P = 0 ↔ ∀ᶠ i in σ.U, eval (S.v987712^[n i] x) P = 0 :=
  (w942121 _ P).trans (eventually_congr ((w166475 S x n).mono fun i h => by rw [h]; rfl))
theorem w936303 (S : w911996 w687479) (x) {n n' : σ.I → ℕ} (h : ∀ᶠ i in σ.U, n i = n' i) : σ.w059429 S x n = σ.w059429 S x n' :=
  funext fun _ => Germ.coe_eq.2 (h.mono fun i h => by simp only [h])
theorem w189593 (S : w911996 w687479) {x} (hx : S.v527894 x) (n : σ.I → ℕ) : σ.w059429 S x n ≠ 0 := fun h => by
  obtain ⟨i, hi⟩ := (eventually_all.2 fun j => (w005592 S x n (X j)).1 (by simp [h])).exists
  exact S.w308310 hx (n i) (funext fun j => by simpa using hi j)
theorem w373731 {τ : Type} [Finite τ] {D : Ideal (MvPolynomial τ w687479)} {y : τ → σ.Q} (h : D ≤ w001567 w687479 y) :
    ∀ᶠ i in σ.U, D ≤ w001567 w687479 fun j => σ.rep (y j) i := by
  obtain ⟨s, rfl⟩ := IsNoetherian.noetherian D
  exact ((eventually_all_finset s).2 fun P hP => (w942121 y P).1 (h (Submodule.subset_span hP))).mono fun i hi =>
    Submodule.span_le.2 hi
theorem w513620 (e : σ.w300491 Ω) : e.val 0 = 0 := (e.v013988 0).trans (map_zero _)
theorem w057162 (e : σ.w300491 Ω) : e.val 1 = 1 := (e.v013988 1).trans (map_one _)
theorem w864276 (e : σ.w300491 Ω) {τ : Type} {y : τ → Ω} (hy : ∀ i, y i ∈ e.O) : w001567 w687479 y ≤ w001567 w687479 (e.val ∘ y) :=
  fun P (h : aeval y P = 0) => ((e.w921950 hy P).2.symm.trans (by rw [h, w513620]) :)
theorem w712991 (e : σ.w300491 Ω) (S : w911996 w687479) {y : S.ι → Ω} (hy : ∀ i, y i ∈ e.O) (J : ℕ) :
    S.v987712^[J] (e.val ∘ y) = e.val ∘ S.v987712^[J] y := by
  induction J with
  | zero => rfl
  | succ J ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
    exact funext fun i => (e.w921950 (w993386 S.tow593071 e.O.toSubring (fun _ _ => e.w700363 _) J hy) _).2.symm
end

end
end w955610
