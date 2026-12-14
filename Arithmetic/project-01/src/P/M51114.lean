import Mathlib
set_option autoImplicit false

noncomputable section
namespace w675311.B.w038967
open MvPolynomial

theorem w844287 {K Ω F L ι κ : Type} [Field K] [CharZero K] [Field Ω] [CharZero Ω] [Field F] [CharZero F] [Field L] [CharZero L]
    (j : K →+* Ω) (f : F →+* L) {A : Subring Ω} (ψ : A →+* L) {y : ι → K} {y' : ι → F} {τ : κ → K} {u₀ : MvPolynomial ι ℚ}
    {w : κ → MvPolynomial ι ℚ} (hw : ∀ a, aeval y (w a) = aeval y u₀ * τ a) (n0 : aeval y' u₀ ≠ 0) (m : ∀ a, j (τ a) ∈ A)
    (hP : ∀ P : MvPolynomial ι ℚ, ∃ h : j (aeval y P) ∈ A, ψ ⟨_, h⟩ = f (aeval y' P)) :
    ∃ (μ : MvPolynomial ι ℚ →+* A) (ν : MvPolynomial κ ℚ →+* A), A.subtype.comp μ = j.comp (aeval y : _ →ₐ[ℚ] K).toRingHom ∧
      ψ.comp μ = f.comp (aeval y' : _ →ₐ[ℚ] F).toRingHom ∧ A.subtype.comp ν = (aeval (j ∘ τ) : _ →ₐ[ℚ] Ω).toRingHom ∧
        ψ.comp ν = (aeval fun a => f (aeval y' (w a) / aeval y' u₀) : _ →ₐ[ℚ] L).toRingHom := by
  choose h1 h2 using hP
  let μ := (j.comp (aeval y : _ →ₐ[ℚ] K).toRingHom).codRestrict A h1
  refine ⟨μ, eval₂Hom (μ.comp C) fun a => ⟨_, m a⟩, rfl, RingHom.ext h2, ringHom_ext' (Subsingleton.elim _ _) fun a => by simp,
    ringHom_ext' (Subsingleton.elim _ _) fun a => ?_⟩
  have : ψ ⟨_, m a⟩ * f (aeval y' u₀) = f (aeval y' (w a)) := by
    rw [← h2, ← h2, ← map_mul]
    exact congrArg ψ (Subtype.ext ((map_mul j _ _).symm.trans (congrArg j ((mul_comm _ _).trans (hw a).symm))))
  simp [eq_div_of_mul_eq ((map_ne_zero f).2 n0) this]

theorem v003294 (σ J : Type) [Fintype σ] [Fintype J] (d : ℕ) : ∃ (ι : Type) (_ : Fintype ι) (G : J → MvPolynomial σ (MvPolynomial ι ℚ)),
    (∀ j, (G j).IsHomogeneous d) ∧ (∀ i, ∃ j α, (G j).coeff α = X i) ∧ ∀ (F : Type) [Field F] [CharZero F] (G' : J → MvPolynomial σ F),
      (∀ j, (G' j).IsHomogeneous d) → ∃ y : ι → F, (fun j => map (aeval y : _ →ₐ[ℚ] F).toRingHom (G j)) = G' := by
  classical
  obtain ⟨s, hs⟩ : ∃ s : Finset (σ →₀ ℕ), ∀ α, α ∈ s ↔ α.degree = d :=
    ⟨((Finsupp.finite_of_degree_le (σ := σ) d).subset (t := {α | α.degree = d}) fun _ h => h.le).toFinset, fun _ => Set.Finite.mem_toFinset _⟩
  refine ⟨J × s, inferInstance, fun j => ∑ α : s, monomial α.1 (X (j, α)), fun j => .sum _ _ _ fun α _ => isHomogeneous_monomial _ ((hs _).1 α.2),
    fun i => ⟨i.1, i.2, by simp [coeff_monomial, -Finset.univ_eq_attach]⟩,
    fun F _ _ G' h => ⟨fun i => (G' i.1).coeff i.2, _root_.funext fun j => ?_⟩⟩
  rw [map_sum, Finset.sum_congr rfl fun α _ => (map_monomial _ _ _).trans (congrArg (monomial α.1) (aeval_X _ (j, α))),
    Finset.sum_coe_sort s fun α => monomial α ((G' j).coeff α)]
  refine (Finset.sum_subset (fun α m => (hs α).2 (by_contra fun n => mem_support_iff.1 m ((h j).coeff_eq_zero n))) fun α _ m => ?_).symm.trans
    (G' j).as_sum.symm
  rw [notMem_support_iff.1 m, map_zero]
end w675311.B.w038967
