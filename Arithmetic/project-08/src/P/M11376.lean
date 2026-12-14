module

public import P.M28899
public import P.M83248
public import P.M80859
public import Mathlib.RingTheory.MvPolynomial.Symmetric.NewtonIdentities
public import Mathlib.RingTheory.Polynomial.Vieta

@[expose] public section

open UpperHalfPlane Polynomial ModularForm

open scoped MatrixGroups

noncomputable section

namespace w243448

private def w498071 : Subalgebra ℚ (ℍ → ℂ) :=
  (Polynomial.aeval (R := ℚ) (w695924 : ℍ → ℂ)).range

private theorem w783562 {f : ℍ → ℂ} :
    f ∈ w498071 ↔ ∃ P : ℚ[X], ∀ τ, f τ = (P.map (algebraMap ℚ ℂ)).eval (w695924 τ) := by
  refine ⟨fun ⟨P, hP⟩ ↦ ⟨P, fun τ ↦ ?_⟩, fun ⟨P, hP⟩ ↦ ⟨P, funext fun τ ↦ ?_⟩⟩
  · rw [← hP, eval_map_algebraMap]
    exact (aeval_algHom_apply (Pi.evalAlgHom ℚ (fun _ : ℍ ↦ ℂ) τ) w695924 P).symm
  · rw [hP, eval_map_algebraMap]
    exact (aeval_algHom_apply (Pi.evalAlgHom ℚ (fun _ : ℍ ↦ ℂ) τ) w695924 P).symm

private def w371474 (m : ℕ) (x : w579006 m) : ℍ → ℂ := fun τ ↦ w695924 (w476284 x τ)

private theorem w422437 (m : ℕ) (p : MvPolynomial (w579006 m) ℚ) (τ : ℍ) :
    MvPolynomial.aeval (w371474 m) p τ = MvPolynomial.aeval (fun x ↦ w371474 m x τ) p :=
  MvPolynomial.comp_aeval_apply (f := w371474 m) (Pi.evalAlgHom ℚ (fun _ : ℍ ↦ ℂ) τ) p

private theorem w704679 (m r : ℕ) :
    MvPolynomial.aeval (w371474 m) (MvPolynomial.psum (w579006 m) ℚ r) ∈ w498071 := by
  have w990265 : MvPolynomial.aeval (w371474 m) (MvPolynomial.psum (w579006 m) ℚ r) =
      fun τ ↦ ∑ x ∈ w579006 m, w695924 (w476284 x τ) ^ r := by
    funext τ
    rw [w422437, ← Finset.sum_coe_sort (w579006 m)]
    simp [MvPolynomial.psum, w371474]
  rw [w990265]
  obtain ⟨c, hc⟩ := w989559 m r
  have hinv : ∀ (γ : SL(2, ℤ)) (τ : ℍ),
      ∑ x ∈ w579006 m, w695924 (w476284 x (γ • τ)) ^ r =
        ∑ x ∈ w579006 m, w695924 (w476284 x τ) ^ r := by
    intro γ τ
    obtain ⟨e, he⟩ := w994974 m γ
    rw [← Finset.sum_coe_sort (w579006 m), ← Finset.sum_coe_sort (w579006 m)]
    refine Fintype.sum_equiv e _ _ fun x ↦ ?_
    obtain ⟨δ, hδ⟩ := he x
    rw [hδ, w280800]
  obtain ⟨P, -, -, hP⟩ :=
    w700155 (⊤ : Ideal ℤ) one_pos hinv (fun _ ↦ Submodule.mem_top) hc
  refine w783562.mpr ⟨P.map (algebraMap ℤ ℚ), fun τ ↦ (hP τ).trans ?_⟩
  rw [Polynomial.map_map, ← IsScalarTower.algebraMap_eq, eval_map_algebraMap]

private theorem w420157 (m k : ℕ) :
    MvPolynomial.aeval (w371474 m) (MvPolynomial.esymm (w579006 m) ℚ k) ∈ w498071 := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  rcases k.eq_zero_or_pos with rfl | hk
  · simp [w498071.one_mem]
  have h := congrArg (MvPolynomial.aeval (w371474 m))
    (MvPolynomial.mul_esymm_eq_sum (w579006 m) ℚ k)
  simp only [map_mul, map_natCast, map_pow, map_neg, map_one, map_sum] at h
  have hmem : (k : ℍ → ℂ) *
      MvPolynomial.aeval (w371474 m) (MvPolynomial.esymm (w579006 m) ℚ k) ∈ w498071 := by
    rw [h]
    refine mul_mem (pow_mem (neg_mem (one_mem _)) _) (sum_mem fun a ha ↦ ?_)
    exact mul_mem (mul_mem (pow_mem (neg_mem (one_mem _)) _) (ih _ (Finset.mem_filter.mp ha).2))
      (w704679 m a.2)
  rw [← nsmul_eq_mul, ← Nat.cast_smul_eq_nsmul ℚ] at hmem
  have hk' : (k : ℚ) ≠ 0 := by exact_mod_cast hk.ne'
  simpa [smul_smul, inv_mul_cancel₀ hk'] using w498071.smul_mem hmem (k : ℚ)⁻¹

theorem w145882 (m k : ℕ) :
    ∃ P : ℚ[X], ∀ τ,
      (w875505 m τ).coeff k = (P.map (algebraMap ℚ ℂ)).eval (w695924 τ) := by
  refine w783562 (f := fun τ ↦ (w875505 m τ).coeff k) |>.mp ?_
  rcases le_or_gt k (w579006 m).card with hk | hk
  · have h : (fun τ ↦ (w875505 m τ).coeff k) = (-1) ^ ((w579006 m).card - k) *
        MvPolynomial.aeval (w371474 m)
          (MvPolynomial.esymm (w579006 m) ℚ ((w579006 m).card - k)) := by
      funext τ
      have w728137 : w875505 m τ = ((Finset.univ.val.map fun x : w579006 m ↦
          w695924 (w476284 x τ)).map fun t ↦ X - C t).prod := by
        rw [w875505, ← Finset.prod_coe_sort, Finset.prod_eq_multiset_prod, Multiset.map_map]
        rfl
      have hcard : Multiset.card (Finset.univ.val.map fun x : w579006 m ↦
          w695924 (w476284 x τ)) = (w579006 m).card := by
        rw [Multiset.card_map, Finset.card_val, Finset.card_univ, Fintype.card_coe]
      rw [w728137, Multiset.prod_X_sub_C_coeff _ (hcard ▸ hk), hcard]
      simp only [Pi.mul_apply, Pi.pow_apply, Pi.neg_apply, Pi.one_apply]
      rw [w422437, MvPolynomial.aeval_esymm_eq_multiset_esymm]
      rfl
    rw [h]
    exact mul_mem (pow_mem (neg_mem (one_mem _)) _) (w420157 m _)
  · have h : (fun τ ↦ (w875505 m τ).coeff k) = 0 := funext fun τ ↦
      coeff_eq_zero_of_natDegree_lt (by rw [w252229]; exact hk)
    rw [h]
    exact zero_mem _

end w243448
