import P.M56032

noncomputable section

open MvPolynomial

namespace w439130.w772194.v782823

variable {k : Type} [Field k] [Algebra k ℂ] {n : ℕ}

open Classical in
def v724479 {W : Submodule k ℂ} {m : ℕ} (b : Module.Basis (Fin m) k W) (a : Fin m) (z : ℂ) : k :=
  if h : z ∈ W then b.repr ⟨z, h⟩ a else 0

theorem w629784 {W : Submodule k ℂ} {m : ℕ} (b : Module.Basis (Fin m) k W) (a : Fin m) :
    v724479 b a 0 = 0 := by
  simp only [v724479, W.zero_mem, dite_true]
  rw [show (⟨0, W.zero_mem⟩ : W) = 0 from rfl, map_zero, Finsupp.zero_apply]

theorem w647566 {W : Submodule k ℂ} {m : ℕ} (b : Module.Basis (Fin m) k W) {z : ℂ} (hz : z ∈ W) :
    ∑ a, (b a : ℂ) * algebraMap k ℂ (v724479 b a z) = z := by
  have h := congrArg Subtype.val (b.sum_repr ⟨z, hz⟩)
  simp only [v724479, hz, dite_true]
  rw [Submodule.coe_sum] at h
  simpa [Algebra.smul_def, mul_comm] using h

section w687917

omit [Algebra k ℂ]

def w320916 (f : ℂ → k) (q : MvPolynomial (Fin n) ℂ) : MvPolynomial (Fin n) k :=
  ∑ α ∈ q.support, monomial α (f (q.coeff α))

theorem w592175 (f : ℂ → k) (hf : f 0 = 0) (q : MvPolynomial (Fin n) ℂ) (α : Fin n →₀ ℕ) :
    (w320916 f q).coeff α = f (q.coeff α) := by
  rw [w320916, coeff_sum]
  simp only [coeff_monomial]
  rw [Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · rw [notMem_support_iff.1 h, hf]

def w734351 (f : ℂ → k) (Q : Polynomial (MvPolynomial (Fin n) ℂ)) :
    Polynomial (MvPolynomial (Fin n) k) :=
  ∑ i ∈ Q.support, Polynomial.monomial i (w320916 f (Q.coeff i))

theorem w800106 (f : ℂ → k) (Q : Polynomial (MvPolynomial (Fin n) ℂ)) (i : ℕ) :
    (w734351 f Q).coeff i = w320916 f (Q.coeff i) := by
  rw [w734351, Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_monomial]
  rw [Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · rw [Polynomial.notMem_support_iff.1 h]
    simp [w320916]

end w687917

variable (k) in
theorem v008883 {r : ℕ} (S : Fin r → Polynomial (MvPolynomial (Fin n) ℂ)) :
    ∃ (m : ℕ) (c : Fin m → ℂ) (F : Fin r → Fin m → Polynomial (MvPolynomial (Fin n) k)),
      LinearIndependent k c ∧
        (∀ i, S i = ∑ a, Polynomial.C (MvPolynomial.C (c a)) * w379750 (F i a)) ∧
          ∀ i a q, (S i).coeff q = 0 → (F i a).coeff q = 0 := by
  classical
  let T : Finset ℂ :=
    Finset.univ.biUnion fun i => (S i).support.biUnion fun q => ((S i).coeff q).coeffs
  let W : Submodule k ℂ := Submodule.span k (T : Set ℂ)
  have hW : ∀ i q α, ((S i).coeff q).coeff α ∈ W := by
    intro i q α
    by_cases h : ((S i).coeff q).coeff α = 0
    · rw [h]; exact W.zero_mem
    refine Submodule.subset_span ?_
    have hq : q ∈ (S i).support := by
      rw [Polynomial.mem_support_iff]
      intro h0
      rw [h0] at h
      exact h (by simp)
    simp only [T, Finset.coe_biUnion, Finset.coe_univ, Set.mem_univ, Set.iUnion_true,
      Set.mem_iUnion, Finset.mem_coe]
    exact ⟨i, q, hq, coeff_mem_coeffs α h⟩
  let b := Module.finBasis k W
  refine ⟨Module.finrank k W, fun a => (b a : ℂ), fun i a => w734351 (v724479 b a) (S i), ?_, ?_,
    ?_⟩
  · exact b.linearIndependent.map' W.subtype (Submodule.ker_subtype W)
  · intro i
    ext q α
    rw [Polynomial.finsetSum_coeff, coeff_sum]
    simp only [Polynomial.coeff_C_mul, w379750, Polynomial.coeff_map, coeff_C_mul, coeff_map,
      w800106, w592175 _ (w629784 b _)]
    exact (w647566 b (hW i q α)).symm
  · intro i a q h
    rw [w800106, h]
    simp [w320916]

end w439130.w772194.v782823
