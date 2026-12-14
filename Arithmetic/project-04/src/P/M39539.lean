import P.M55803
import Mathlib.FieldTheory.IntermediateField.Adjoin.Algebra
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis

noncomputable section

namespace w439130.w824234

open MvPolynomial w439130.V.w052580 w439130.w772194

namespace w331955

theorem v210382 {N : ℕ} {S S' : Set (v506607 N)} (h : S ⊆ S') {L : ℝ} {p q : v506607 N}
    (hc : v887503 S L p q) : v887503 S' L p q := by
  induction hc with
  | refl p c hc0 => exact .refl p c hc0
  | step L p X a c hX w356625 ha hc0 _ ih =>
    exact .step L p X a c hX (fun z hz => h (w356625 z hz)) ha hc0 ih

theorem w113045 {N : ℕ} {S S' Δ Δ' : Set (v506607 N)} (hS : S' ⊆ S) (hΔ : Δ ⊆ Δ')
    (h : w910908 S Δ) : w910908 S' Δ' := by
  intro p hp q hq hpq
  rcases h p (hS hp) q (hS hq) fun ε hε =>
      (hpq ε hε).imp fun L hL => ⟨hL.1, v210382 hS hL.2⟩ with h | h
  · exact Or.inl h
  · exact Or.inr ⟨hΔ h.1, hΔ h.2⟩

variable (k : IntermediateField ℚ ℂ) {M : ℕ} (y : Fin (M + 1) → ℂ)

def v439092 : MvPolynomial (Fin (M + 1)) k →ₐ[k] Polynomial ℂ :=
  aeval fun i => Polynomial.C (y i) * Polynomial.X

theorem w343233 {q : MvPolynomial (Fin (M + 1)) k} {d : ℕ} (hq : q.IsHomogeneous d) :
    v439092 k y q = Polynomial.C (aeval y q) * Polynomial.X ^ d := by
  conv_lhs => rw [q.as_sum]
  conv_rhs => rw [q.as_sum]
  rw [map_sum, map_sum, map_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun v w573381 => ?_
  have w795580 : ∑ i ∈ v.support, v i = d := by
    simpa [Finsupp.weight_apply, Finsupp.sum] using hq (mem_support_iff.mp w573381)
  simp only [v439092, aeval_monomial, Finsupp.prod, mul_pow, Finset.prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum, w795580, map_mul, map_prod, map_pow, Polynomial.algebraMap_apply]
  ring

theorem w368039 (p : MvPolynomial (Fin (M + 1)) k) (i : ℕ) :
    v439092 k y (homogeneousComponent i p) =
      Polynomial.C (aeval y (homogeneousComponent i p)) * Polynomial.X ^ i :=
  w343233 k y (homogeneousComponent_isHomogeneous i p)

theorem w278945 (p : MvPolynomial (Fin (M + 1)) k) (d : ℕ) :
    (v439092 k y p).coeff d = aeval y (homogeneousComponent d p) := by
  conv_lhs => rw [← sum_homogeneousComponent p]
  rw [map_sum, Polynomial.finsetSum_coeff]
  simp only [w368039, Polynomial.coeff_C_mul_X_pow]
  rw [Finset.sum_ite_eq]
  split_ifs with h
  · rfl
  · rw [homogeneousComponent_eq_zero _ _ (by simp only [Finset.mem_range] at h; omega), map_zero]

theorem w928545 {f : MvPolynomial (Fin (M + 1)) k} {a : ℕ} (hf : f.IsHomogeneous a)
    (hy : aeval y f = 0) : f ∈ RingHom.ker (v439092 k y) := by
  rw [RingHom.mem_ker, w343233 k y hf, hy, map_zero, zero_mul]

theorem w823329 {p : MvPolynomial (Fin (M + 1)) k}
    (hp : p ∈ RingHom.ker (v439092 k y)) (d : ℕ) : homogeneousComponent d p ∈ RingHom.ker (v439092 k y) := by
  refine w928545 k y (homogeneousComponent_isHomogeneous d p) ?_
  rw [← w278945, RingHom.mem_ker.mp hp, Polynomial.coeff_zero]

theorem w134940 {f : MvPolynomial (Fin (M + 1)) k} {a : ℕ} (hf : f.IsHomogeneous a)
    (hy : aeval y f ≠ 0) : f ∉ RingHom.ker (v439092 k y) := by
  rw [RingHom.mem_ker, w343233 k y hf]
  exact mul_ne_zero (Polynomial.C_ne_zero.mpr hy) (pow_ne_zero _ Polynomial.X_ne_zero)

variable {y} {b : Fin (M + 1)}

theorem w070773 (hb : y b = 1) : X b ∉ RingHom.ker (v439092 k y) :=
  w134940 k y (isHomogeneous_X k b) (by simp [hb])

def w023062 (hb : y b = 1) : w475708 k where
  M := M
  ideal := RingHom.ker (v439092 k y)
  isPrime := RingHom.ker_isPrime _
  homogeneous _ hp d := w823329 k y hp d
  relevant := ⟨b, w070773 k hb⟩


abbrev w347992 : Type := FractionRing (Polynomial ℂ)

variable {k}

def w729542 (hb : y b = 1) :
    MvPolynomial (Fin ((w023062 k hb).M + 1)) k ⧸ (w023062 k hb).ideal →ₐ[k] w347992 :=
  (IsScalarTower.toAlgHom k (Polynomial ℂ) w347992).comp (Ideal.kerLiftAlg (v439092 k y))

theorem w605575 (hb : y b = 1) : Function.Injective (w729542 (k := k) hb) :=
  (IsFractionRing.injective (Polynomial ℂ) w347992).comp (Ideal.kerLiftAlg_injective _)

def lift (hb : y b = 1) : (w023062 k hb).w045115 →ₐ[k] w347992 :=
  IsFractionRing.liftAlgHom (w605575 (k := k) hb)

variable (k) in
def w283887 : ℂ →ₐ[k] w347992 :=
  (IsScalarTower.toAlgHom k (Polynomial ℂ) w347992).comp (Polynomial.CAlgHom)

theorem w721292 (z : ℂ) : w283887 k z = algebraMap (Polynomial ℂ) w347992 (Polynomial.C z) := rfl

theorem w891114 (hb : y b = 1) (i : Fin (M + 1)) : lift hb ((w023062 k hb).v724479 i) =
    algebraMap (Polynomial ℂ) w347992 (Polynomial.C (y i) * Polynomial.X) := by
  unfold lift w475708.v724479
  refine (IsFractionRing.lift_algebraMap (g := (w729542 (k := k) hb).toRingHom)
    (w605575 (k := k) hb) _).trans ?_
  change algebraMap (Polynomial ℂ) w347992
    (Ideal.kerLiftAlg (v439092 k y) (Ideal.Quotient.mk (RingHom.ker (v439092 k y)) (X i))) = _
  rw [Ideal.kerLiftAlg_mk]
  simp [v439092]

theorem w692393 (hb : y b = 1) (i j : Fin (M + 1)) :
    lift hb ((w023062 k hb).v724479 i / (w023062 k hb).v724479 j) = w283887 k (y i) / w283887 k (y j) := by
  have hX : algebraMap (Polynomial ℂ) w347992 Polynomial.X ≠ 0 := by
    rw [Ne, map_eq_zero_iff _ (IsFractionRing.injective _ _)]
    exact Polynomial.X_ne_zero
  rw [map_div₀, w891114, w891114, w721292, w721292, map_mul, map_mul,
    mul_div_mul_right _ _ hX]

theorem w104748 (hb : y b = 1) : (w023062 k hb).v777681.map (lift hb) =
    (IntermediateField.adjoin k (Set.range y)).map (w283887 k) := by
  rw [w475708.v777681, IntermediateField.adjoin_map, IntermediateField.adjoin_map]
  apply le_antisymm
  · rw [IntermediateField.adjoin_le_iff]
    rintro _ ⟨_, ⟨i, j, -, rfl⟩, rfl⟩
    erw [w692393]
    exact div_mem (IntermediateField.subset_adjoin _ _ ⟨y i, ⟨i, rfl⟩, rfl⟩)
      (IntermediateField.subset_adjoin _ _ ⟨y j, ⟨j, rfl⟩, rfl⟩)
  · rw [IntermediateField.adjoin_le_iff]
    rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
    refine IntermediateField.subset_adjoin _ _ ⟨_, ⟨i, b, w070773 k hb, rfl⟩, ?_⟩
    erw [w692393]
    rw [hb, map_one, div_one]

def v831783 (hb : y b = 1) : (w023062 k hb).v777681 ≃ₐ[k] IntermediateField.adjoin k (Set.range y) :=
  ((IntermediateField.equivMap _ (lift hb)).trans
    (IntermediateField.equivOfEq (w104748 hb))).trans
    (IntermediateField.equivMap _ (w283887 k)).symm

open scoped IntermediateField.algebraAdjoinAdjoin in
variable (k y) in
theorem w991367 : ∃ n, w502629 k (IntermediateField.adjoin k (Set.range y)) n := by
  have : Algebra.FiniteType k (Algebra.adjoin k (Set.range y)) :=
    (Subalgebra.fg_iff_finiteType _).mp (Subalgebra.fg_def.mpr ⟨_, Set.finite_range y, rfl⟩)
  have : FaithfulSMul k (Algebra.adjoin k (Set.range y)) :=
    (faithfulSMul_iff_algebraMap_injective _ _).mpr (algebraMap k _).injective
  obtain ⟨s, hs⟩ := exists_isTranscendenceBasis k (Algebra.adjoin k (Set.range y))
  have hfin : Finite s := Cardinal.lt_aleph0_iff_finite.mp
    (hs.cardinalMk_eq_trdeg ▸ trdeg_lt_aleph0_of_finiteType)
  exact ⟨Nat.card s, _,
    (hs.algebraMap_comp (A := IntermediateField.adjoin k (Set.range y))).comp_equiv
      (Finite.equivFin s).symm⟩

end w331955

theorem w816430 : w331955 := by
  intro hMod w080602 k _ N S Δ y b e h w048444 hb hS hh hΔ hyh
  obtain ⟨M, rfl⟩ : ∃ M, N = M + 1 := ⟨N - 1, by have := b.pos; omega⟩
  open w331955 in
  obtain ⟨n, s, hs⟩ := w991367 k y
  have hV : w502629 k (w331955.w023062 k hb).v777681 n :=
    ⟨_, (w331955.v831783 hb).symm.isTranscendenceBasis hs⟩
  have : CharZero (w331955.w023062 k hb).v777681 :=
    charZero_of_injective_algebraMap (algebraMap k _).injective
  have hG : 0 < n → w612203 k (w331955.w023062 k hb).v777681 n :=
    fun w143865 => hMod k (w331955.w023062 k hb) n e h w143865 hV hh
      (w331955.w134940 k y hh hyh)
      (w331955.w113045
        (fun x hx => hS x hx.1 fun _ f hf hfy => hx.2 f (w331955.w928545 k y hf hfy))
        (fun x hx => hΔ x hx) w048444)
  exact w080602.2 _ _ (w331955.v831783 hb).toRingEquiv (w080602.1 k _ n hV hG)

end w439130.w824234
