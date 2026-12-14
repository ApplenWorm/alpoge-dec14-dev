import P.M66415

noncomputable section

open Set

namespace w439130.w705092.Core

open w772194 (v506607)
open v746865 (w703009 w703009.val)

private lemma w463604 {K : Type} [Field K] [Algebra ℂ K] {n : ℕ} {R : Subalgebra ℂ K} (u : Fin n → K)
    (hu : ∀ l, u l ∈ R) (P : MvPolynomial (Fin n) ℂ) (φ : w703009 R) :
    MvPolynomial.aeval u P ∈ R ∧
      MvPolynomial.eval (fun l => w703009.val (u l) φ) P = w703009.val (MvPolynomial.aeval u P) φ := by
  set w : Fin n → R := fun l => ⟨u l, hu l⟩
  have hw : MvPolynomial.aeval u P = (MvPolynomial.aeval w P : K) := by
    rw [← Subalgebra.coe_val, MvPolynomial.comp_aeval_apply]
    rfl
  have hmem : MvPolynomial.aeval u P ∈ R := hw ▸ (MvPolynomial.aeval w P).2
  refine ⟨hmem, ?_⟩
  have hφ : ∀ l, w703009.val (u l) φ = (show R →ₐ[ℂ] ℂ from φ) (w l) := fun l => by
    simp [w703009.val, hu l, w]
  have hP : w703009.val (MvPolynomial.aeval u P) φ = (show R →ₐ[ℂ] ℂ from φ) (MvPolynomial.aeval w P) := by
    simp only [w703009.val, hmem, ↓reduceDIte]
    congr 1
    exact Subtype.ext hw
  rw [hP, funext hφ, ← MvPolynomial.coe_aeval_eq_eval, MvPolynomial.comp_aeval_apply]
  rfl

private lemma v959279 {K : Type} [Field K] [Algebra ℂ K] {R : Subalgebra ℂ K} (s : K) :
    Continuous (w703009.val s : w703009 R → ℂ) := by
  have h : Continuous fun φ : w703009 R => fun t : K => w703009.val t φ := continuous_induced_dom
  exact (continuous_apply s).comp h

private lemma w371487 {K : Type} [Field K] [Algebra ℂ K] {n : ℕ} (u : Fin n → K)
    (hu : IntermediateField.adjoin ℂ (range u) = ⊤) : Nonempty (w439130.V.w052580.v827334 ℂ K) := by
  classical
  let v : Fin n → K := fun j => if u j = 0 then 1 else u j
  refine ⟨⟨n, Fin.cons 1 v, rfl, ?_, ?_⟩⟩
  · intro b
    refine Fin.cases one_ne_zero (fun j => ?_) b
    simp only [Fin.cons_succ, v]
    split_ifs with h
    · exact one_ne_zero
    · exact h
  · refine eq_top_iff.2 (hu ▸ IntermediateField.adjoin_le_iff.2 ?_)
    rintro _ ⟨j, rfl⟩
    by_cases h : u j = 0
    · rw [h]
      exact zero_mem _
    · apply IntermediateField.subset_adjoin
      exact ⟨j.succ, by simp [v, h]⟩

theorem w155165 : w640533 := by
  intro E hcf n I Δ hinf
  obtain ⟨K, _, _, u, i, w592256, hadj, hΔ, hI⟩ := hcf n I Δ hinf
  obtain ⟨D, hD⟩ := ((E.w072832 ℂ K 1).1) ![u i] w592256
  let w : Option (Fin n) → K := fun o => o.elim (MvPolynomial.aeval u Δ)⁻¹ u
  obtain ⟨R, U, hU, hw⟩ := E.w207695 ℂ K (Option (Fin n)) 1 ![u i] D w (w371487 u hadj) w592256 hD
  have hu : ∀ l, u l ∈ R := fun l => hw (some l)
  refine ⟨w703009 R, inferInstance, U, fun φ l => w703009.val (u l) φ, i, hU.w023062,
    continuous_pi fun l => v959279 (u l), fun l => hU.w998366 _ (hu l), fun φ => ⟨?_, ?_, ?_⟩⟩
  · rw [hU.proj]
    rfl
  · obtain ⟨hmem, he⟩ := w463604 u hu Δ φ
    rw [he]
    intro h0
    have hinv : (MvPolynomial.aeval u Δ)⁻¹ ∈ R := hw none
    have hmul := map_mul (show R →ₐ[ℂ] ℂ from φ) ⟨_, hmem⟩ ⟨_, hinv⟩
    have h1 : (⟨_, hmem⟩ : R) * ⟨_, hinv⟩ = 1 := Subtype.ext (mul_inv_cancel₀ hΔ)
    rw [h1, map_one] at hmul
    simp only [w703009.val, hmem, ↓reduceDIte] at h0
    rw [h0, zero_mul] at hmul
    exact one_ne_zero hmul
  · intro Q hQ
    obtain ⟨hmem, he⟩ := w463604 u hu Q φ
    rw [he]
    simp only [w703009.val, hmem, ↓reduceDIte]
    have : (⟨_, hmem⟩ : R) = 0 := Subtype.ext (hI Q hQ)
    rw [this]
    exact map_zero (show R →ₐ[ℂ] ℂ from φ)

end w439130.w705092.Core
