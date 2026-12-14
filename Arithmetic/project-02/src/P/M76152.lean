import P.M90629
import P.M43019

noncomputable section

namespace w439130.w633140

open w439130.V.w052580

namespace w103240

open MvPolynomial

variable {L : Type} [Field L] {N : ℕ}

def w830426 (ψ : L →+ L) (P : MvPolynomial (Fin N) L) : MvPolynomial (Fin N) L :=
  ∑ d ∈ P.support, monomial d (ψ (P.coeff d))

theorem w483769 (ψ : L →+ L) (P : MvPolynomial (Fin N) L) (d : Fin N →₀ ℕ) :
    (w830426 ψ P).coeff d = ψ (P.coeff d) := by
  classical
  simp only [w830426, coeff_sum, coeff_monomial, Finset.sum_ite_eq', mem_support_iff]
  by_cases h : P.coeff d = 0 <;> simp [h]

theorem w802328 (ψ : L →+ L) {ι : Type} (s : Finset ι)
    (f : ι → MvPolynomial (Fin N) L) :
    w830426 ψ (∑ i ∈ s, f i) = ∑ i ∈ s, w830426 ψ (f i) := by
  ext d
  simp only [w483769, coeff_sum, map_sum]

theorem w746464 (ψ : L →+ L) (S : Set L) (hψ : ∀ c a, a ∈ S → ψ (c * a) = ψ c * a)
    (P g : MvPolynomial (Fin N) L) (hg : ∀ d, g.coeff d ∈ S) :
    w830426 ψ (P * g) = w830426 ψ P * g := by
  ext d
  rw [w483769, coeff_mul, coeff_mul, map_sum]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [w483769, hψ _ _ (hg _)]

end w103240

theorem w103240 : w714669 := by
  intro L K _ _ _ N x
  classical
  obtain ⟨s, hs⟩ := IsNoetherian.noetherian
    (RingHom.ker (MvPolynomial.aeval x : MvPolynomial (Fin N) L →ₐ[L] K))
  refine ⟨s.biUnion fun g => g.support.image g.coeff, ?_⟩
  intro F _ _ hA φ G G' hG' hG
  let ψ : L →+ L := (algebraMap F L).toAddMonoidHom.comp φ.toAddMonoidHom
  have hψ : ∀ c a, a ∈ Set.range (algebraMap F L) → ψ (c * a) = ψ c * a := by
    rintro c _ ⟨a, rfl⟩
    have h1 : c * algebraMap F L a = a • c := by rw [Algebra.smul_def, mul_comm]
    simp only [ψ, AddMonoidHom.coe_comp, Function.comp_apply, RingHom.toAddMonoidHom_eq_coe,
      AddMonoidHom.coe_coe, LinearMap.toAddMonoidHom_coe, h1, map_smul, smul_eq_mul, map_mul]
    ring
  have w428092 : MvPolynomial.map (algebraMap F L) G' = w103240.w830426 ψ G := by
    ext d
    rw [MvPolynomial.coeff_map, w103240.w483769, hG']
    rfl
  have hmem : G ∈ Submodule.span (MvPolynomial (Fin N) L) (s : Set _) := by
    rw [hs]; exact (RingHom.mem_ker).2 hG
  obtain ⟨c, -, hc⟩ := Submodule.mem_span_finset.1 hmem
  rw [w428092, ← hc, w103240.w802328, map_sum]
  refine Finset.sum_eq_zero fun g hg => ?_
  have w734129 : ∀ d, g.coeff d ∈ Set.range (algebraMap F L) := by
    intro d
    by_cases h0 : g.coeff d = 0
    · exact ⟨0, by rw [h0, map_zero]⟩
    · exact hA _ (Finset.mem_biUnion.2 ⟨g, hg, Finset.mem_image.2
        ⟨d, (MvPolynomial.mem_support_iff).2 h0, rfl⟩⟩)
  have hg0 : MvPolynomial.aeval x g = 0 := by
    have h : g ∈ Submodule.span (MvPolynomial (Fin N) L) (s : Set _) := Submodule.subset_span hg
    rw [hs] at h
    exact (RingHom.mem_ker).1 h
  rw [smul_eq_mul, w103240.w746464 ψ _ hψ _ _ w734129, map_mul, hg0, mul_zero]

end w439130.w633140
