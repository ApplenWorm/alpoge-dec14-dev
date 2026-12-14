module
public import P.M33301

@[expose] public section

noncomputable section
namespace w439130.w843312
open Module Polynomial IntermediateField w387988.w897473 w439130.V

namespace w317801

section Point
variable {R S : Type} [Field R] [Field S] (w : v294081 R S)

theorem w557432 {x : R} (hx : x ∈ w.A) : w.val x = w.φ ⟨x, hx⟩ := by
  simp [v294081.val, hx]

theorem v854966 {x y : R} (hx : x ∈ w.A) (hy : y ∈ w.A) : w.val (x + y) = w.val x + w.val y := by
  rw [w557432 w hx, w557432 w hy, w557432 w (w.A.add_mem hx hy), ← map_add]; rfl

theorem v939105 {x y : R} (hx : x ∈ w.A) (hy : y ∈ w.A) : w.val (x * y) = w.val x * w.val y := by
  rw [w557432 w hx, w557432 w hy, w557432 w (w.A.mul_mem hx hy), ← map_mul]; rfl

theorem v511997 : w.val 1 = 1 := by
  rw [w557432 w w.A.one_mem]; exact map_one w.φ

theorem v767216 : w.val 0 = 0 := by
  rw [w557432 w w.A.zero_mem]; exact map_zero w.φ

theorem v855644 {x : R} (hx : x ∈ w.A) (n : ℕ) : w.val (x ^ n) = w.val x ^ n := by
  induction n with
  | zero => simp [v511997]
  | succ n ih => rw [pow_succ, v939105 w (w.A.pow_mem hx n) hx, ih, pow_succ]

theorem w118473 {ι : Type} (s : Finset ι) (f : ι → R) (h : ∀ i ∈ s, f i ∈ w.A) :
    ∑ i ∈ s, f i ∈ w.A ∧ w.val (∑ i ∈ s, f i) = ∑ i ∈ s, w.val (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [v767216, w.A.zero_mem]
  | insert a s ha ih =>
    have ih := ih fun i hi => h i (Finset.mem_insert_of_mem hi)
    have w741467 := h a (Finset.mem_insert_self a s)
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact ⟨w.A.add_mem w741467 ih.1, by rw [v854966 w w741467 ih.1, ih.2]⟩

theorem v122144 {x : R} (hx : x ∈ w.A) (hx' : x⁻¹ ∈ w.A) (h0 : x ≠ 0) : w.val x⁻¹ = (w.val x)⁻¹ := by
  have h := v939105 w hx hx'
  rw [mul_inv_cancel₀ h0, v511997] at h
  exact eq_inv_of_mul_eq_one_right h.symm

theorem v422543 {x : R} (hx : x ∈ w.A) (hx' : x⁻¹ ∈ w.A) (h0 : x ≠ 0) : w.val x ≠ 0 := by
  intro h
  have h1 := v939105 w hx hx'
  rw [mul_inv_cancel₀ h0, v511997, h, zero_mul] at h1
  exact one_ne_zero h1

end Point

section Spec
variable {k F : Type} [Field k] [Field F] (z : v294081 k F)

theorem w834195 (B : k[X]) (j : ℕ) : (w972464 z B).coeff j = z.val (B.coeff j) := by
  classical
  simp only [w972464, finsetSum_coeff, coeff_monomial, Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · rw [notMem_support_iff.mp h, v767216]

theorem w417688 (B : k[X]) : (w972464 z B).natDegree ≤ B.natDegree :=
  natDegree_le_iff_coeff_eq_zero.mpr fun j hj => by
    rw [w834195, coeff_eq_zero_of_natDegree_lt hj, v767216]

theorem w743349 : w972464 z 0 = 0 := by simp [w972464]

theorem w913325 {B : k[X]} (h : z.val B.leadingCoeff ≠ 0) : w972464 z B ≠ 0 := fun h0 => h (by
  rw [Polynomial.leadingCoeff, ← w834195, h0, coeff_zero])

theorem w976776 (G : k[X][X]) (i : ℕ) : (spec z G).coeff i = w972464 z (G.coeff i) := by
  classical
  simp only [spec, finsetSum_coeff, coeff_monomial, Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · rw [notMem_support_iff.mp h, w743349]

theorem w125802 (G : k[X][X]) (h : z.val G.leadingCoeff.leadingCoeff ≠ 0) :
    (spec z G).natDegree = G.natDegree :=
  natDegree_eq_of_le_of_coeff_ne_zero
    (natDegree_le_iff_coeff_eq_zero.mpr fun j hj => by
      rw [w976776, coeff_eq_zero_of_natDegree_lt hj, w743349])
    (by rw [w976776]; exact w913325 z h)

variable {K K' : Type} [Field K] [Algebra k K] [Field K'] [Algebra F K'] (w : v294081 K K')

theorem w958761
    (hz : ∀ c ∈ z.A, algebraMap k K c ∈ w.A ∧ w.val (algebraMap k K c) = algebraMap F K' (z.val c))
    {t : K} (ht : t ∈ w.A) {B : k[X]} (hB : ∀ j, B.coeff j ∈ z.A) :
    aeval t B ∈ w.A ∧ w.val (aeval t B) = aeval (w.val t) (w972464 z B) := by
  have w220495 : ∀ j ∈ B.support, algebraMap k K (B.coeff j) * t ^ j ∈ w.A := fun j _ =>
    w.A.mul_mem (hz _ (hB j)).1 (w.A.pow_mem ht j)
  have hs := w118473 w B.support _ w220495
  have heq : aeval t B = ∑ j ∈ B.support, algebraMap k K (B.coeff j) * t ^ j := by
    rw [aeval_def, eval₂_eq_sum, Polynomial.sum_def]
  refine ⟨heq ▸ hs.1, ?_⟩
  rw [heq, hs.2, w972464, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [v939105 w (hz _ (hB j)).1 (w.A.pow_mem ht j), (hz _ (hB j)).2, v855644 w ht, aeval_monomial]

end Spec

section Basis
variable {k K F K' : Type} [Field k] [Field K] [Algebra k K] [Field F] [Field K'] [Algebra F K']

variable (F) in
def w440010 (w : v294081 K K') (t' : K') (x : K) : Prop := x ∈ w.A ∧ w.val x ∈ F⟮t'⟯

variable (F) in
def w081827 {t : K} {ι : Type} (b : Basis ι k⟮t⟯ K) (w : v294081 K K') (t' : K') (x : K) : Prop :=
  ∀ a, w440010 F w t' (b.repr x a : K)

variable {w : v294081 K K'} {t' : K'}

theorem w440010.add {x y : K} (hx : w440010 F w t' x) (hy : w440010 F w t' y) :
    w440010 F w t' (x + y) :=
  ⟨w.A.add_mem hx.1 hy.1, by rw [v854966 w hx.1 hy.1]; exact add_mem hx.2 hy.2⟩

theorem w440010.mul {x y : K} (hx : w440010 F w t' x) (hy : w440010 F w t' y) :
    w440010 F w t' (x * y) :=
  ⟨w.A.mul_mem hx.1 hy.1, by rw [v939105 w hx.1 hy.1]; exact mul_mem hx.2 hy.2⟩

theorem w609811 : w440010 F w t' 0 := ⟨w.A.zero_mem, by rw [v767216]; exact zero_mem _⟩

theorem w656208 : w440010 F w t' 1 := ⟨w.A.one_mem, by rw [v511997]; exact one_mem _⟩

theorem w694559 {ι : Type} (s : Finset ι) (f : ι → K) (h : ∀ i ∈ s, w440010 F w t' (f i)) :
    w440010 F w t' (∑ i ∈ s, f i) := by
  have hs := w118473 w s f fun i hi => (h i hi).1
  exact ⟨hs.1, by rw [hs.2]; exact sum_mem fun i hi => (h i hi).2⟩

variable {t : K} {ι : Type} (b : Basis ι k⟮t⟯ K)

theorem w772498 [Fintype ι] (hb : ∀ a, b a ∈ w.A) {x : K} (hx : w081827 F b w t' x) :
    x ∈ w.A ∧ w.val x = ∑ a, (⟨w.val (b.repr x a), (hx a).2⟩ : F⟮t'⟯) • w.val (b a) := by
  have w220495 : ∀ a ∈ Finset.univ, ((b.repr x a : k⟮t⟯) : K) * b a ∈ w.A := fun a _ =>
    w.A.mul_mem (hx a).1 (hb a)
  have hs := w118473 w Finset.univ _ w220495
  have heq : x = ∑ a, ((b.repr x a : k⟮t⟯) : K) * b a := by
    conv_lhs => rw [← b.sum_repr x]
    rfl
  refine ⟨heq ▸ hs.1, ?_⟩
  calc w.val x = w.val (∑ a, ((b.repr x a : k⟮t⟯) : K) * b a) := congrArg w.val heq
    _ = _ := by
      rw [hs.2]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [v939105 w (hx a).1 (hb a)]
      rfl

theorem w700073 [Fintype ι] (hb : ∀ a, b a ∈ w.A) (b' : Basis ι F⟮t'⟯ K') (hb' : ∀ a, b' a = w.val (b a)) {x : K}
    (hx : w081827 F b w t' x) (a : ι) : (b'.repr (w.val x) a : K') = w.val (b.repr x a) := by
  rw [(w772498 b hb hx).2]
  simp_rw [← hb']
  rw [b'.repr_sum_self]

theorem w630372 [DecidableEq ι] (l : ι) : w081827 F b w t' (b l) := fun a => by
  rw [b.repr_self, Finsupp.single_apply]
  split_ifs
  · exact w656208
  · exact w609811

theorem w081827.add {x y : K} (hx : w081827 F b w t' x) (hy : w081827 F b w t' y) :
    w081827 F b w t' (x + y) := fun a => by
  rw [map_add, Finsupp.add_apply, IntermediateField.coe_add]
  exact (hx a).add (hy a)

theorem w081827.smul {x : K} (hx : w081827 F b w t' x) {s : k⟮t⟯}
    (hs : w440010 F w t' (s : K)) : w081827 F b w t' (s • x) := fun a => by
  rw [map_smul, Finsupp.smul_apply, smul_eq_mul, IntermediateField.coe_mul]
  exact hs.mul (hx a)

theorem w998207 {κ : Type} (s : Finset κ) (f : κ → K) (h : ∀ i ∈ s, w081827 F b w t' (f i)) :
    w081827 F b w t' (∑ i ∈ s, f i) := fun a => by
  rw [map_sum, Finsupp.finsetSum_apply, AddSubmonoidClass.coe_finsetSum]
  exact w694559 s _ fun i hi => h i hi a

theorem w505298 [Fintype ι] (c : ι → K) (hc : ∀ a, c a ∈ k⟮t⟯) (hs : ∀ a, w440010 F w t' (c a)) :
    w081827 F b w t' (∑ a, c a * b a) := by
  classical
  refine w998207 b _ _ fun a _ => ?_
  have h := (w630372 (w := w) (t' := t') (F := F) b a).smul b (s := ⟨c a, hc a⟩) (hs a)
  exact h

theorem w081827.mul [Fintype ι] (w434411 : ∀ l l', w081827 F b w t' (b l * b l')) {x y : K}
    (hx : w081827 F b w t' x) (hy : w081827 F b w t' y) : w081827 F b w t' (x * y) := by
  have hbx : ∀ l, w081827 F b w t' (b l * y) := by
    intro l
    rw [← b.sum_repr y, Finset.mul_sum]
    refine w998207 b _ _ fun l' _ => ?_
    rw [mul_smul_comm]
    exact (w434411 l l').smul b (hy l')
  rw [← b.sum_repr x, Finset.sum_mul]
  refine w998207 b _ _ fun l _ => ?_
  rw [smul_mul_assoc]
  exact (hbx l).smul b (hx l)

end Basis

section Trace
variable {k K F K' : Type} [Field k] [Field K] [Algebra k K] [Field F] [Field K'] [Algebra F K']
  {w : v294081 K K'} {t' : K'} {t : K} {ι : Type} [Fintype ι] (b : Basis ι k⟮t⟯ K)

theorem w277770 [DecidableEq ι] (hb : ∀ a, b a ∈ w.A) (b' : Basis ι F⟮t'⟯ K') (hb' : ∀ a, b' a = w.val (b a))
    (w434411 : ∀ l l', w081827 F b w t' (b l * b l')) {x : K} (hx : w081827 F b w t' x) :
    w.val (Algebra.trace k⟮t⟯ K x : K) = (Algebra.trace F⟮t'⟯ K' (w.val x) : K') := by
  have hxa : ∀ a, w081827 F b w t' (x * b a) := fun a => hx.mul b w434411 (w630372 b a)
  rw [Algebra.trace_eq_matrix_trace b, Algebra.trace_eq_matrix_trace b', Matrix.trace, Matrix.trace]
  simp only [Matrix.diag, Algebra.leftMulMatrix_eq_repr_mul]
  rw [AddSubmonoidClass.coe_finsetSum, AddSubmonoidClass.coe_finsetSum,
    (w118473 w _ _ fun a _ => (hxa a a).1).2]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [hb' a, ← v939105 w (w772498 b hb hx).1 (hb a), w700073 b hb b' hb' (hxa a)]

theorem w733340 (hb : ∀ a, b a ∈ w.A) (w434411 : ∀ l l', w081827 F b w t' (b l * b l'))
    (h1 : w081827 F b w t' 1) {y : K} (hy : w081827 F b w t' y) {y' : K'} (hyv : w.val y = y')
    (hadj : Algebra.adjoin F⟮t'⟯ {y'} = ⊤) :
    ⊤ ≤ Submodule.span F⟮t'⟯ (Set.range fun a => w.val (b a)) := by
  have w462571 : ∀ n : ℕ, w081827 F b w t' (y ^ n) := by
    intro n
    induction n with
    | zero => simpa using h1
    | succ n ih => rw [pow_succ]; exact ih.mul b w434411 hy
  have hmem : ∀ n : ℕ, y' ^ n ∈ Submodule.span F⟮t'⟯ (Set.range fun a => w.val (b a)) := by
    intro n
    rw [← hyv, ← v855644 w (w772498 b hb hy).1, (w772498 b hb (w462571 n)).2]
    exact Submodule.sum_mem _ fun a _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨a, rfl⟩)
  intro v _
  have w573381 : v ∈ Algebra.adjoin F⟮t'⟯ {y'} := hadj ▸ Algebra.mem_top
  rw [Algebra.adjoin_singleton_eq_range_aeval] at w573381
  obtain ⟨p, rfl⟩ := w573381
  rw [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_eq_sum_range]
  exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (hmem i)

end Trace

section Rational
variable {k K F K' : Type} [Field k] [Field K] [Algebra k K] [Field F] [Field K'] [Algebra F K']

theorem w372867 {t : K} (s : k⟮t⟯) :
    ∃ p q : k[X], aeval t q ≠ 0 ∧ (s : K) = aeval t p * (aeval t q)⁻¹ := by
  obtain ⟨p, q, h⟩ := (IntermediateField.mem_adjoin_simple_iff k (s : K)).mp s.2
  by_cases hq : aeval t q = 0
  · exact ⟨0, 1, by simp, by rw [h, hq, div_zero]; simp⟩
  · exact ⟨p, q, hq, by rw [h, div_eq_mul_inv]⟩

theorem w530088 (z : v294081 k F) (w : v294081 K K')
    (hz : ∀ c ∈ z.A, algebraMap k K c ∈ w.A ∧ w.val (algebraMap k K c) = algebraMap F K' (z.val c))
    {t : K} (ht : t ∈ w.A) {t' : K'} (htv : w.val t = t') {p q : k[X]}
    (hp : ∀ j, p.coeff j ∈ z.A) (hq : ∀ j, q.coeff j ∈ z.A) (w190203 : aeval t q ≠ 0) (hinv : (aeval t q)⁻¹ ∈ w.A) :
    w440010 F w t' (aeval t p * (aeval t q)⁻¹) := by
  have hP := w958761 z w hz ht hp
  have hQ := w958761 z w hz ht hq
  refine ⟨w.A.mul_mem hP.1 hinv, ?_⟩
  rw [v939105 w hP.1 hinv, v122144 w hQ.1 hinv w190203, hP.2, hQ.2, htv]
  exact mul_mem (algebra_adjoin_le_adjoin F _ (aeval_mem_adjoin_singleton F _))
    (inv_mem (algebra_adjoin_le_adjoin F _ (aeval_mem_adjoin_singleton F _)))

end Rational

section Derivation
open TrivSqZeroExt

theorem w635454 {F K : Type} [Field F] [CharZero F] [Field K] [Algebra F K] {t : K}
    (ht : Transcendental F t) [FiniteDimensional F⟮t⟯ K] : ∃ D : Derivation F K K, D t = 1 := by
  classical
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap F K).injective
  have hx : AlgebraicIndependent F (fun _ : Unit => t) := algebraicIndependent_unique_type_iff.mpr ht
  let w118748 : MvPolynomial Unit F →ₐ[F] TrivSqZeroExt K K := MvPolynomial.aeval fun _ => inl t + inr 1
  have h0 : (fstHom F K K).comp w118748 = MvPolynomial.aeval fun _ : Unit => t :=
    MvPolynomial.algHom_ext fun i => by simp [w118748]
  have w918091 : ∀ p, (w118748 p).fst = MvPolynomial.aeval (fun _ : Unit => t) p := fun p => by
    rw [← h0]; rfl
  have hunit : ∀ y : nonZeroDivisors (MvPolynomial Unit F), IsUnit (w118748 y) := by
    intro y
    rw [isUnit_iff_isUnit_fst, w918091, isUnit_iff_ne_zero]
    intro h
    exact nonZeroDivisors.coe_ne_zero y (hx (by rw [h, map_zero]))
  let σ1 : FractionRing (MvPolynomial Unit F) →+* TrivSqZeroExt K K :=
    IsLocalization.lift (M := nonZeroDivisors (MvPolynomial Unit F)) (g := w118748.toRingHom) hunit
  have hσ1 : ∀ p, σ1 (algebraMap (MvPolynomial Unit F) (FractionRing (MvPolynomial Unit F)) p) = w118748 p :=
    fun p => IsLocalization.lift_eq _ _
  let : Algebra F (FractionRing (MvPolynomial Unit F)) := OreLocalization.instAlgebra
  let L := IntermediateField.adjoin F (Set.range fun _ : Unit => t)
  let e : FractionRing (MvPolynomial Unit F) ≃+* L := hx.aevalEquivField.toRingEquiv
  have he : ∀ p, (e (algebraMap (MvPolynomial Unit F) (FractionRing (MvPolynomial Unit F)) p) : K) =
      MvPolynomial.aeval (fun _ : Unit => t) p := hx.aevalEquivField_algebraMap_apply_coe
  let w653596 : L →+* TrivSqZeroExt K K := σ1.comp e.symm.toRingHom
  have hfst : ∀ l : L, (w653596 l).fst = l := by
    intro l
    obtain ⟨a, rfl⟩ := e.surjective l
    have key : (fstHom F K K).toRingHom.comp σ1 = L.val.toRingHom.comp e.toRingHom := by
      refine IsLocalization.ringHom_ext (nonZeroDivisors (MvPolynomial Unit F)) (RingHom.ext fun p => ?_)
      show (σ1 (algebraMap _ _ p)).fst = ((e (algebraMap _ _ p) : L) : K)
      rw [hσ1, w918091, he]
    show (σ1 (e.symm (e a))).fst = ((e a : L) : K)
    rw [RingEquiv.symm_apply_apply]
    exact RingHom.congr_fun key a
  have w107972 : ∀ (p : MvPolynomial Unit F) (y : K) (hy : y ∈ L), MvPolynomial.aeval (fun _ : Unit => t) p = y →
      w653596 ⟨y, hy⟩ = w118748 p := by
    intro p y hy hpy
    have : e.symm ⟨y, hy⟩ = algebraMap (MvPolynomial Unit F) (FractionRing (MvPolynomial Unit F)) p := by
      rw [RingEquiv.symm_apply_eq]
      exact Subtype.ext ((he p).trans hpy).symm
    show σ1 (e.symm _) = _
    rw [this, hσ1]
  have hL : L = F⟮t⟯ := by simp only [L, Set.range_const]
  have : FiniteDimensional L K := by rw [hL]; infer_instance
  have : Algebra.IsSeparable L K := Algebra.IsAlgebraic.isSeparable_of_perfectField
  have : Algebra.FormallyEtale L K := Algebra.FormallyEtale.of_isSeparable L K
  let : Algebra L (TrivSqZeroExt K K) := w653596.toAlgebra
  let π : TrivSqZeroExt K K →ₐ[L] K :=
    { (fstHom F K K).toRingHom with commutes' := fun l => hfst l }
  have hπ : Function.Surjective π := fun y => ⟨inl y, rfl⟩
  have w441061 : IsNilpotent (RingHom.ker π) := by
    refine ⟨2, ?_⟩
    rw [pow_two, Ideal.zero_eq_bot, eq_bot_iff, Ideal.mul_le]
    intro a ha c hc
    rw [RingHom.mem_ker] at ha hc
    change a.fst = 0 at ha
    change c.fst = 0 at hc
    rw [Ideal.mem_bot]
    ext <;> simp [ha, hc]
  let σ : K →ₐ[L] TrivSqZeroExt K K := Algebra.FormallySmooth.liftOfSurjective (AlgHom.id L K) π hπ w441061
  have hσ : ∀ y, (σ y).fst = y := fun y => Algebra.FormallySmooth.liftOfSurjective_apply _ π hπ w441061 y
  have w519287 : ∀ (y : K) (hy : y ∈ L), σ y = w653596 ⟨y, hy⟩ := fun y hy => σ.commutes ⟨y, hy⟩
  have hC : ∀ c : F, σ (algebraMap F K c) = inl (algebraMap F K c) := by
    intro c
    have w916902 : algebraMap F K c ∈ L := L.algebraMap_mem c
    rw [w519287 _ w916902, w107972 (MvPolynomial.C c) _ w916902 (MvPolynomial.aeval_C _ _)]
    simp only [w118748, MvPolynomial.aeval_C]
    rfl
  let f : K →ₗ[F] K :=
    { toFun := fun y => (σ y).snd
      map_add' := fun a c => by simp
      map_smul' := fun c y => by
        simp only [Algebra.smul_def, map_mul, hC, snd_mul, fst_inl, snd_inl, smul_zero, add_zero,
          RingHom.id_apply]
        rfl }
  refine ⟨Derivation.mk' f fun a c => ?_, ?_⟩
  · simp only [f, LinearMap.coe_mk, AddHom.coe_mk, map_mul, snd_mul, hσ, smul_eq_mul, op_smul_eq_mul]
    ring
  · have w262778 : t ∈ L := IntermediateField.subset_adjoin _ _ ⟨(), rfl⟩
    show (σ t).snd = 1
    rw [w519287 t w262778, w107972 (MvPolynomial.X ()) t w262778 (MvPolynomial.aeval_X _ _)]
    simp only [w118748, MvPolynomial.aeval_X, snd_add, snd_inl, snd_inr, zero_add]

end Derivation

end w317801

open w317801 in
theorem w215683 : w317801 := by
  intro k K _ _ _ _ G t y 𝓑 hM w136988
  subst w136988
  classical
  let target : Option (Fin (𝓑.m + 1)) → K := fun o => o.elim y 𝓑.dual
  have hquot : ∀ r : Option (Fin (𝓑.m + 1)) × Fin (𝓑.m + 1), ∃ p q : k[X], aeval 𝓑.t q ≠ 0 ∧
      ((𝓑.ω.repr (target r.1) r.2 : k⟮𝓑.t⟯) : K) = aeval 𝓑.t p * (aeval 𝓑.t q)⁻¹ := fun r => w372867 _
  choose num den hden hnd using hquot
  let c₀ := G.leadingCoeff.leadingCoeff
  let w250658 : Finset k := Finset.univ.biUnion fun l => Finset.univ.biUnion fun l' =>
    Finset.univ.biUnion fun a => (𝓑.table l l' a).coeffs
  let w000383 : Finset k := Finset.univ.biUnion fun r => (num r).coeffs ∪ (den r).coeffs
  refine ⟨insert c₀ (insert c₀⁻¹ (w250658 ∪ w000383)),
    insert 𝓑.t (Finset.univ.image 𝓑.ω ∪ Finset.univ.image fun r => (aeval 𝓑.t (den r))⁻¹), ?_⟩
  intro F _ _ z w242274 K' _ _ t' y' hM' w w650047 hz htv hyv
  have w639332 : ∀ B : k[X], B.coeffs ⊆ w250658 ∪ w000383 → ∀ j, B.coeff j ∈ z.A := by
    intro B hB j
    by_cases hj : B.coeff j = 0
    · rw [hj]; exact z.A.zero_mem
    · exact w242274.1 _ (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (hB (coeff_mem_coeffs hj))))
  have w257828 : ∀ l l' a j, (𝓑.table l l' a).coeff j ∈ z.A := fun l l' a =>
    w639332 _ fun x hx => Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨l, Finset.mem_univ _,
      Finset.mem_biUnion.mpr ⟨l', Finset.mem_univ _, Finset.mem_biUnion.mpr ⟨a, Finset.mem_univ _, hx⟩⟩⟩)
  have w395640 : ∀ r j, (num r).coeff j ∈ z.A := fun r => w639332 _ fun x hx =>
    Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨r, Finset.mem_univ _, Finset.mem_union_left _ hx⟩)
  have w350783 : ∀ r j, (den r).coeff j ∈ z.A := fun r => w639332 _ fun x hx =>
    Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨r, Finset.mem_univ _, Finset.mem_union_right _ hx⟩)
  have ht : 𝓑.t ∈ w.A := w650047.1 _ (Finset.mem_insert_self _ _)
  have hb : ∀ a, 𝓑.ω a ∈ w.A := fun a => w650047.1 _ (Finset.mem_insert_of_mem
    (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ a))))
  have hinv : ∀ r, (aeval 𝓑.t (den r))⁻¹ ∈ w.A := fun r => w650047.1 _ (Finset.mem_insert_of_mem
    (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ r))))
  have hspec : ∀ r : Option (Fin (𝓑.m + 1)) × Fin (𝓑.m + 1), w440010 F w t' (𝓑.ω.repr (target r.1) r.2 : K) := fun r => by
    rw [hnd r]
    exact w530088 z w hz ht htv (w395640 r) (w350783 r) (hden r) (hinv r)
  have w110791 : ∀ l l' a, w440010 F w t' (aeval 𝓑.t (𝓑.table l l' a)) := fun l l' a => by
    have h := w958761 z w hz ht (w257828 l l' a)
    exact ⟨h.1, by rw [h.2, htv]; exact algebra_adjoin_le_adjoin F _ (aeval_mem_adjoin_singleton F _)⟩
  have w434411 : ∀ l l', w081827 F 𝓑.ω w t' (𝓑.ω l * 𝓑.ω l') := fun l l' => by
    rw [𝓑.mul_eq]
    exact w505298 _ _ (fun a => algebra_adjoin_le_adjoin k _ (aeval_mem_adjoin_singleton k _))
      (w110791 l l')
  have hy : w081827 F 𝓑.ω w t' y := fun a => hspec (none, a)
  have w637352 : ∀ l, w081827 F 𝓑.ω w t' (𝓑.dual l) := fun l a => hspec (some l, a)
  have h1 : w081827 F 𝓑.ω w t' 1 := 𝓑.w692732 ▸ w630372 _ 0
  have w736210 : G ≠ 0 := ne_zero_of_natDegree_gt hM.natDegree_pos
  have hc₀ : c₀ ≠ 0 := leadingCoeff_ne_zero.mpr (leadingCoeff_ne_zero.mpr w736210)
  have w571385 : z.val c₀ ≠ 0 := v422543 z (w242274.1 _ (Finset.mem_insert_self _ _))
    (w242274.1 _ (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))) hc₀
  have hrank : finrank F⟮t'⟯ K' = 𝓑.m + 1 := by
    rw [← hM'.natDegree_eq, w125802 z G w571385, hM.natDegree_eq, finrank_eq_card_basis 𝓑.ω,
      Fintype.card_fin]
  have : FiniteDimensional F⟮t'⟯ K' := Module.finite_of_finrank_pos (by rw [hrank]; omega)
  have hadj : Algebra.adjoin F⟮t'⟯ {y'} = ⊤ := by
    have htop : IntermediateField.adjoin F⟮t'⟯ {y'} = ⊤ := by
      apply IntermediateField.restrictScalars_injective F
      rw [adjoin_simple_adjoin_simple, restrictScalars_top]
      exact hM'.adjoin_eq
    rw [← adjoin_simple_toSubalgebra_of_isAlgebraic (IsIntegral.of_finite _ _).isAlgebraic, htop,
      IntermediateField.top_toSubalgebra]
  have w217862 := w733340 𝓑.ω hb w434411 h1 hy hyv hadj
  have hli : LinearIndependent F⟮t'⟯ (fun a => w.val (𝓑.ω a)) :=
    linearIndependent_of_top_le_span_of_card_eq_finrank w217862 (by rw [hrank, Fintype.card_fin])
  let b' := Basis.mk hli w217862
  have hb' : ∀ a, b' a = w.val (𝓑.ω a) := fun a => Basis.mk_apply hli w217862 a
  obtain ⟨D, hD⟩ := w635454 hM'.transcendental
  refine ⟨{
      t := t'
      transcendental := hM'.transcendental
      m := 𝓑.m
      ω := b'
      d := 𝓑.d
      w692732 := by rw [hb', 𝓑.w692732, v511997]
      d_zero := 𝓑.d_zero
      d_pos := 𝓑.d_pos
      w412264 := fun l hl => ?_
      table := fun l l' a => w972464 z (𝓑.table l l' a)
      mul_eq := fun l l' => ?_
      w495396 := fun l l' a h => ?_
      dual := fun l => w.val (𝓑.dual l)
      w075722 := fun l l' => ?_
      D := D
      w308399 := hD }, Equiv.refl _, rfl, fun a => ?_⟩
  · apply Subtype.ext
    rw [hb', ← w277770 𝓑.ω hb b' hb' w434411 (w630372 _ l), 𝓑.w412264 l hl]
    simp [v767216]
  · rw [hb', hb', ← v939105 w (hb l) (hb l'), 𝓑.mul_eq,
      (w118473 w _ _ fun a _ => w.A.mul_mem (w110791 l l' a).1 (hb a)).2]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [v939105 w (w110791 l l' a).1 (hb a), (w958761 z w hz ht (w257828 l l' a)).2, htv, hb']
  · have hT : 𝓑.table l l' a ≠ 0 := fun h0 => h (by rw [h0, w743349])
    exact (Nat.add_le_add_right (w417688 z _) _).trans (𝓑.w495396 l l' a hT)
  · apply Subtype.ext
    rw [hb', ← v939105 w (hb l) (w772498 𝓑.ω hb (w637352 l')).1,
      ← w277770 𝓑.ω hb b' hb' w434411 ((w630372 _ l).mul _ w434411 (w637352 l')), 𝓑.w075722]
    split_ifs <;> simp [v511997, v767216]
  · show w.val (𝓑.t ^ (a.2 : ℕ) * 𝓑.dual a.1) = t' ^ (a.2 : ℕ) * w.val (𝓑.dual a.1)
    rw [v939105 w (w.A.pow_mem ht _) (w772498 𝓑.ω hb (w637352 a.1)).1, v855644 w ht, htv]

end w439130.w843312
