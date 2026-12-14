module
public import P.M03149

@[expose] public section

noncomputable section
namespace w439130.V.w564828.w501200.w249883
open v651840

section Field
variable {K : Type} [Field K] [CharZero K]

def w890036 {R : Type} [CommRing R] [Algebra R K] (A : Subalgebra R K) (d : Derivation ℚ K K)
    (h : ∀ a ∈ A, d a = 0) : Derivation A K K where
  toFun := d
  map_add' := d.map_add
  map_smul' a x := by
    change d ((a : K) * x) = (a : K) * d x
    rw [d.leibniz, h _ a.2, smul_zero, add_zero, smul_eq_mul]
  map_one_eq_zero' := d.map_one_eq_zero
  leibniz' a b := d.leibniz a b

theorem w610310 (κ : IntermediateField ℚ K) (d : Derivation ℚ K K) (hκ : ∀ x ∈ κ, d x = 0)
    (S : Set K) (hS : ∀ x ∈ S, d x = 0) : ∀ x ∈ Algebra.adjoin κ S, d x = 0 := by
  intro x hx
  induction hx using Algebra.adjoin_induction with
  | mem x hx => exact hS x hx
  | algebraMap r => exact hκ _ r.2
  | add x y _ _ hx hy => rw [map_add, hx, hy, add_zero]
  | mul x y _ _ hx hy => rw [d.leibniz, hx, hy, smul_zero, smul_zero, add_zero]

theorem w562978 {ι : Type} (s : Finset ι) (c : ι → K) (d : ι → Derivation ℚ K K) (x : K) :
    (∑ a ∈ s, c a • d a) x = ∑ a ∈ s, c a * d a x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, Derivation.add_apply, Derivation.smul_apply, ih, smul_eq_mul]

theorem w555971 {ι : Type} [DecidableEq ι] (κ : IntermediateField ℚ K)
    {E : ι → Derivation ℚ K K} {ξ : ι → K} (h : w771384 κ E ξ) : AlgebraicIndependent κ ξ := by
  have hξ : ∀ i, ξ i ≠ 0 := fun i hi => by
    have h1 := h.2 i i
    rw [hi, div_zero] at h1
    simp at h1
  have hE : ∀ i j, E i (ξ j) = if i = j then ξ j else 0 := fun i j => by
    have h1 := h.2 i j
    rw [div_eq_iff (hξ j)] at h1
    rw [h1]
    split_ifs <;> simp
  refine algebraicIndependent_of_finite_type' (algebraMap κ K).injective fun t _ _ i hi w789970 => ?_
  have hA : ∀ x ∈ Algebra.adjoin κ (ξ '' t), E i x = 0 :=
    w610310 κ (E i) (h.1 i) _ (by
      rintro _ ⟨j, hj, rfl⟩
      have hij : i ≠ j := fun e => hi (by rw [e]; exact hj)
      simp [hE, hij])
  let d := w890036 (Algebra.adjoin κ (ξ '' t)) (E i) hA
  have hd : d (ξ i) = ξ i := by
    change E i (ξ i) = ξ i
    simp [hE]
  have hex : ∃ n, ∃ p : Polynomial (Algebra.adjoin κ (ξ '' t)), p ≠ 0 ∧ Polynomial.aeval (ξ i) p = 0 ∧
      p.natDegree = n := by
    obtain ⟨p, hp, hp0⟩ := w789970
    exact ⟨_, p, hp, hp0, rfl⟩
  classical
  obtain ⟨p, hp, hp0, w795580⟩ := Nat.find_spec hex
  have w197245 : Polynomial.aeval (ξ i) (Polynomial.derivative p) = 0 := by
    have h1 := congrArg d hp0
    rw [Derivation.map_aeval, map_zero, hd, smul_eq_mul] at h1
    exact (mul_eq_zero.mp h1).resolve_right (hξ i)
  have hn : p.natDegree ≠ 0 := by
    intro h0
    rw [Polynomial.eq_C_of_natDegree_eq_zero h0, Polynomial.aeval_C] at hp0
    have hc : p.coeff 0 = 0 := Subtype.ext hp0
    apply hp
    rw [Polynomial.eq_C_of_natDegree_eq_zero h0, hc, map_zero]
  have w713276 : Polynomial.derivative p ≠ 0 := Polynomial.derivative_ne_zero.mpr hn
  exact Nat.find_min hex ((Polynomial.natDegree_derivative_lt hn).trans_eq w795580) ⟨_, w713276, w197245, rfl⟩

end Field

end w439130.V.w564828.w501200.w249883

namespace w439130.V.w564828.w501200
open v651840 w249883

theorem w766509 : w212915 := by
  intro dual 𝒮 X
  refine ⟨fun ξ hξ => ?_, fun b t ht => ?_⟩
  · set M : Matrix (Fin X.s) (Fin X.s) X.K := Matrix.of fun a i => X.D a (ξ i) / ξ i with hM
    have w557112 : M.det ≠ 0 := hξ
    let E : Fin X.s → Derivation ℚ X.K X.K := fun c => ∑ a, M⁻¹ c a • X.D a
    have hE : w771384 X.κ E ξ := by
      refine ⟨fun c x hx => ?_, fun c j => ?_⟩
      · change (∑ a, M⁻¹ c a • X.D a) x = 0
        rw [w562978]
        exact Finset.sum_eq_zero fun a _ => by rw [X.vertical a x hx, mul_zero]
      · change (∑ a, M⁻¹ c a • X.D a) (ξ j) / ξ j = _
        have h2 := congrFun (congrFun (Matrix.nonsing_inv_mul M (isUnit_iff_ne_zero.mpr w557112)) c) j
        rw [Matrix.mul_apply, Matrix.one_apply] at h2
        rw [w562978, Finset.sum_div]
        simp_rw [mul_div_assoc]
        exact h2
    refine ⟨(w555971 X.κ hE).isTranscendenceBasis_of_trdeg_le_of_finite ?_, E, hE⟩
    rw [← X.basis.cardinalMk_eq_trdeg]
  · classical
    obtain ⟨B, hsub, hB⟩ := exists_isTranscendenceBasis_superset (R := X.κ) (s := Set.range t) ht.to_subtype_range
    obtain ⟨D', hD'⟩ := dual X.K X.κ B Subtype.val hB
    refine ⟨fun k => D' ⟨t k, hsub ⟨k, rfl⟩⟩, fun k => hD'.1 _, fun k l => ?_⟩
    have h := hD'.2 ⟨t k, hsub ⟨k, rfl⟩⟩ ⟨t l, hsub ⟨l, rfl⟩⟩
    by_cases w794563 : k = l
    · subst w794563
      simpa using h
    · have w713276 : (⟨t k, hsub ⟨k, rfl⟩⟩ : B) ≠ ⟨t l, hsub ⟨l, rfl⟩⟩ :=
        fun e => w794563 (ht.injective (congrArg Subtype.val e))
      simpa [w794563, w713276] using h

end w439130.V.w564828.w501200
