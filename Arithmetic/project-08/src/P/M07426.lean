module
public import P.M66245

@[expose] public section

noncomputable section
namespace w439130.V.w618655.Field
open MvPolynomial Module

namespace w826350

theorem w936188 {ι K : Type} [Fintype ι] [DecidableEq ι] [Field K] [CharZero K]
    (D : Derivation ℚ K K) (x : ι → K) (p : MvPolynomial ι ℤ) :
    D (aeval x p) = ∑ l, aeval x (pderiv l p) * D (x l) := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq, add_mul, Finset.sum_add_distrib]
  | mul_X p n hp =>
    simp only [map_mul, aeval_X, Derivation.leibniz, hp, smul_eq_mul, pderiv_X, map_add, add_mul,
      Finset.sum_add_distrib, Finset.mul_sum, Pi.single_apply]
    simp [mul_comm, mul_left_comm]

theorem w795965 {σ ν K : Type} [Fintype σ] [DecidableEq σ] [Fintype ν] [DecidableEq ν] [Field K]
    [CharZero K] {ρ : ν → MvPolynomial (σ ⊕ ν) ℤ} {x : σ ⊕ ν → K} (hρ : ∀ i, aeval x (ρ i) = 0)
    (D : Derivation ℚ K K) (i : ν) : ∑ l, D (x l) * aeval x (pderiv l (ρ i)) = 0 := by
  have h := w936188 D x (ρ i)
  rw [hρ i, map_zero] at h
  simpa only [mul_comm] using h.symm

theorem w782416 {σ ν K : Type} [Fintype σ] [DecidableEq σ] [Fintype ν] [DecidableEq ν] [Field K]
    [CharZero K] {ρ : ν → MvPolynomial (σ ⊕ ν) ℤ} {x : σ ⊕ ν → K} (hρ : ∀ i, aeval x (ρ i) = 0)
    (w557112 : (Matrix.of fun i j => aeval x (pderiv (.inr j) (ρ i))).det ≠ 0) (D : Derivation ℚ K K)
    (hD : ∀ t, D (x (.inl t)) = 0) (j : ν) : D (x (.inr j)) = 0 := by
  have w573381 : (Matrix.of fun i j => aeval x (pderiv (.inr j) (ρ i))).mulVec (fun j => D (x (.inr j))) = 0 := by
    funext i
    have h := w795965 hρ D i
    rw [Fintype.sum_sum_type] at h
    simp only [hD, zero_mul, Finset.sum_const_zero, zero_add] at h
    simpa [Matrix.mulVec, dotProduct, mul_comm] using h
  exact congrFun (Matrix.eq_zero_of_mulVec_eq_zero w557112 w573381) j

theorem w896019 {K ι : Type} [Field K] [CharZero K] {v : ι → K}
    (w573381 : IsTranscendenceBasis ℚ v) : IsTranscendenceBasis (⊥ : IntermediateField ℚ K) v :=
  (Algebra.IsAlgebraic.isTranscendenceBasis_iff ℚ (⊥ : IntermediateField ℚ K)).mp w573381

theorem w714854 (w241891 : w866641) {σ ν K : Type} [Fintype σ] [DecidableEq σ] [Fintype ν]
    [DecidableEq ν] [Field K] [CharZero K] {ρ : ν → MvPolynomial (σ ⊕ ν) ℤ} {x : σ ⊕ ν → K} (hgen : gen x = ⊤)
    (hρ : ∀ i, aeval x (ρ i) = 0) (w557112 : (Matrix.of fun i j => aeval x (pderiv (.inr j) (ρ i))).det ≠ 0)
    (hind : AlgebraicIndependent ℚ (x ∘ .inl)) : IsTranscendenceBasis ℚ (x ∘ .inl) := by
  have halg : Algebra.IsAlgebraic (Algebra.adjoin ℚ (Set.range x)) K := by
    refine IntermediateField.isAlgebraic_adjoin_iff_top.mp ⟨fun z => ?_⟩
    have hz : z ∈ IntermediateField.adjoin ℚ (Set.range x) := by
      rw [show IntermediateField.adjoin ℚ (Set.range x) = ⊤ from hgen]
      exact IntermediateField.mem_top
    exact isAlgebraic_algebraMap (⟨z, hz⟩ : IntermediateField.adjoin ℚ (Set.range x))
  obtain ⟨u, w905690, hut, hu⟩ := exists_isTranscendenceBasis_between (R := ℚ) (Set.range (x ∘ .inl))
    (Set.range x) (Set.range_comp_subset_range _ _) hind.to_subtype_range
  have : Fintype u := ((Set.finite_range x).subset hut).fintype
  let e := (Fintype.equivFin u).symm
  obtain ⟨D, -, w432260⟩ := w241891 K ⊥ _ _ (w896019 (hu.comp_equiv e))
  have hus : u ⊆ Set.range (x ∘ .inl) := by
    intro z hz
    by_contra hzs
    set i := e.symm ⟨z, hz⟩
    have h0 : ∀ t, D i (x (.inl t)) = 0 := by
      intro t
      have hm : x (.inl t) ∈ u := w905690 ⟨t, rfl⟩
      have h := w432260 i (e.symm ⟨_, hm⟩)
      simp only [Function.comp_apply, Equiv.apply_symm_apply] at h
      rw [h, ite_eq_right_iff]
      intro hij
      exact (hzs ⟨t, by simpa [i] using congrArg Subtype.val (e.symm.injective hij).symm⟩).elim
    obtain ⟨l, rfl⟩ := hut hz
    have hl : D i (x l) = 0 := by
      cases l with
      | inl t => exact h0 t
      | inr j => exact w782416 hρ w557112 (D i) h0 j
    have h1 := w432260 i i
    simp only [Function.comp_apply, i, Equiv.apply_symm_apply, ite_true] at h1
    exact zero_ne_one (hl.symm.trans h1)
  have hb := hu.isAlgebraic
  rw [Subtype.range_coe, Set.Subset.antisymm hus w905690] at hb
  exact isTranscendenceBasis_iff_algebraicIndependent_isAlgebraic.mpr ⟨hind, hb⟩

end w826350

open w826350 in
theorem w595493 : w826350 := by
  intro w241891 w251088 σ ν K _ _ _ _ _ _ ρ x hgen hρ w557112 hind
  have w802162 := w896019 (w714854 w241891 hgen hρ w557112 hind)
  let e := (Fintype.equivFin σ).symm
  obtain ⟨D, -, w432260⟩ := w241891 K ⊥ _ _ (w802162.comp_equiv e)
  let φ : Derivation ℚ K K →ₗ[K] σ → K :=
    { toFun := fun d t => d (x (.inl t))
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hinj : Function.Injective φ := by
    refine (injective_iff_map_eq_zero φ).mpr fun d hd => w251088 K ⊥ K _ _ w802162 d ?_ fun t => congrFun hd t
    intro z hz
    obtain ⟨q, rfl⟩ := IntermediateField.mem_bot.mp hz
    exact d.map_algebraMap q
  have hsurj : Function.Surjective φ := by
    intro f
    refine ⟨∑ t, f t • D (e.symm t), funext fun s => ?_⟩
    have h := fun t => w432260 (e.symm t) (e.symm s)
    simp only [Function.comp_apply, Equiv.apply_symm_apply, e.symm.injective.eq_iff] at h
    simp [φ, h]
  let b := Basis.ofEquivFun (LinearEquiv.ofBijective φ ⟨hinj, hsurj⟩)
  have hb : ∀ s, φ (b s) = Pi.single s 1 := fun s => by
    simp only [b, Basis.coe_ofEquivFun]
    exact (LinearEquiv.ofBijective φ ⟨hinj, hsurj⟩).apply_symm_apply _
  refine ⟨b, hρ, w557112, fun s t => ?_, fun s i => w795965 hρ (b s) i⟩
  have h := congrFun (hb s) t
  simp only [φ, LinearMap.coe_mk, AddHom.coe_mk, Pi.single_apply] at h
  simpa only [eq_comm] using h

end w439130.V.w618655.Field
