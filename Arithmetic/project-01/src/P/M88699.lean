import Mathlib
import P.M61274

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace w099071.C

noncomputable section

namespace w238573

open MvPolynomial

theorem w327027 {K : Type} [Field K] [Algebra K ℂ] {n : ℕ} (σ : ℂ →+* ℂ)
    (g : MvPolynomial (Fin n) K) (x : Fin n → ℂ)
    (hσ : ∀ d ∈ g.support, σ (algebraMap K ℂ (g.coeff d)) = algebraMap K ℂ (g.coeff d)) :
    aeval (fun a => σ (x a)) g = σ (aeval x g) := by
  rw [aeval_def, aeval_def, MvPolynomial.eval₂_eq, MvPolynomial.eval₂_eq, map_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  rw [map_mul, map_prod, hσ d hd]
  congr 1
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [map_pow]

open Classical in
def w270035 {K : Type} [Field K] [Algebra K ℂ] {n : ℕ} (G : Finset (MvPolynomial (Fin n) K)) :
    Finset ℂ :=
  G.biUnion (fun g => g.support.image (fun d => algebraMap K ℂ (g.coeff d)))

theorem w323432 {K : Type} [Field K] [Algebra K ℂ] {n : ℕ}
    (G : Finset (MvPolynomial (Fin n) K)) (g : MvPolynomial (Fin n) K) (hg : g ∈ G)
    (d : Fin n →₀ ℕ) (hd : d ∈ g.support) : algebraMap K ℂ (g.coeff d) ∈ w270035 G := by
  classical
  unfold w270035
  rw [Finset.mem_biUnion]
  exact ⟨g, hg, Finset.mem_image.2 ⟨d, hd, rfl⟩⟩

theorem v059528 (S : Finset ℂ) : ∃ (r : ℕ) (t : Fin r → ℂ), AlgebraicIndependent ℚ t ∧
    ∀ s ∈ S, IsAlgebraic (w297251 t) s := by
  obtain ⟨u, -, hu⟩ := exists_maximal_algebraicIndependent (R := ℚ) (∅ : Set ℂ) (S : Set ℂ)
    (Set.empty_subset _) (by
      unfold AlgebraicIndepOn
      exact (algebraicIndependent_empty_iff ℚ ℂ).2 (algebraMap ℚ ℂ).injective)
  have w625383 : u ⊆ S := hu.prop.2
  have hui : AlgebraicIndepOn ℚ id u := hu.prop.1
  have hfin : u.Finite := (S.finite_toSet).subset w625383
  obtain ⟨r, ⟨e⟩⟩ : ∃ r : ℕ, Nonempty (u ≃ Fin r) := by
    have := hfin.fintype
    exact ⟨_, ⟨Fintype.equivFin u⟩⟩
  let t : Fin r → ℂ := fun i => (e.symm i : ℂ)
  have hr : Set.range t = u := by
    ext y
    constructor
    · rintro ⟨i, rfl⟩
      exact (e.symm i).2
    · intro hy
      exact ⟨e ⟨y, hy⟩, by simp [t]⟩
  have hti : AlgebraicIndependent ℚ t := by
    have h1 : AlgebraicIndependent ℚ (fun i : u => (i : ℂ)) := hui
    exact h1.comp e.symm e.symm.injective
  refine ⟨r, t, hti, fun s hs => ?_⟩
  have w717004 : w297251 t = IntermediateField.adjoin ℚ u := by
    unfold w297251
    rw [hr]
  by_cases w905690 : s ∈ u
  · have hmem : s ∈ w297251 t := by
      rw [w717004]
      exact IntermediateField.subset_adjoin ℚ u w905690
    exact isAlgebraic_algebraMap (⟨s, hmem⟩ : w297251 t)
  · by_contra hna
    have w592256 : Transcendental (Algebra.adjoin ℚ (id '' u)) (id s) := by
      rw [Set.image_id]
      intro halg
      apply hna
      rw [w717004]
      exact (IntermediateField.isAlgebraic_adjoin_iff).2 halg
    have w627888 := hui.insert w592256
    have hle := hu.2 ⟨w627888, Set.insert_subset (Finset.mem_coe.2 hs) w625383⟩ (Set.subset_insert s u)
    exact w905690 (hle (Set.mem_insert s u))

end w238573

theorem w234030 : w150965 := by
  intro K _ _ n p
  classical
  obtain ⟨G, hG⟩ : p.FG := IsNoetherian.noetherian p
  obtain ⟨r, t, ht, halg⟩ := w238573.v059528 (w238573.w270035 G)
  refine ⟨r, t, ht, IntermediateField.adjoin (w297251 t) (↑(w238573.w270035 G) : Set ℂ), ?_, ?_⟩
  · exact IntermediateField.finiteDimensional_adjoin (fun s hs => (halg s hs).isIntegral)
  · intro σ x hx
    have hfix : ∀ g ∈ G, ∀ d ∈ g.support,
        σ (algebraMap K ℂ (g.coeff d)) = algebraMap K ℂ (g.coeff d) := by
      intro g hg d hd
      have hmem : algebraMap K ℂ (g.coeff d) ∈
          IntermediateField.adjoin (w297251 t) (↑(w238573.w270035 G) : Set ℂ) :=
        IntermediateField.subset_adjoin _ _ (w238573.w323432 G g hg d hd)
      exact σ.commutes (⟨_, hmem⟩ : IntermediateField.adjoin (w297251 t) (↑(w238573.w270035 G) : Set ℂ))
    intro F hF
    have hle : p ≤ RingHom.ker (MvPolynomial.aeval (fun a => σ (x a)) :
        MvPolynomial (Fin n) K →ₐ[K] ℂ).toRingHom := by
      rw [← hG]
      refine Submodule.span_le.2 fun g hg => ?_
      have hgp : g ∈ p := by
        rw [← hG]
        exact Submodule.subset_span hg
      show MvPolynomial.aeval (fun a => σ (x a)) g = 0
      have h1 := w238573.w327027 (σ : ℂ →+* ℂ) g x (hfix g hg)
      simp only [AlgHom.coe_toRingHom] at h1
      rw [h1, hx g hgp, map_zero]
    exact hle hF

end

end w099071.C
