import P.M96261

noncomputable section
namespace w439130.w906888
open NumberField Polynomial w439130.D

variable {F : Type} [Field F] [NumberField F]

theorem w652352 (hb : w053831) (G : (w387038 F)[X]) (α β : F) (lam : w387038 F) :
    ∃ m : 𝓞 F, m ≠ 0 ∧ w439130.v896959.w168457 m ≤ w255201 G α β lam + 2 * w697787 F ∧
      (∀ i e, ∃ y : 𝓞 F, (y : F) = m * (G.coeff i).coeff e ∧
        w439130.v896959.w168457 y ≤ w255201 G α β lam + 2 * w697787 F) ∧
      (∀ e, ∃ y : 𝓞 F, (y : F) = m * lam.coeff e ∧ w439130.v896959.w168457 y ≤ w255201 G α β lam + 2 * w697787 F) ∧
      (∃ y : 𝓞 F, (y : F) = m * α ∧ w439130.v896959.w168457 y ≤ w255201 G α β lam + 2 * w697787 F) ∧
      (∃ y : 𝓞 F, (y : F) = m * β ∧ w439130.v896959.w168457 y ≤ w255201 G α β lam + 2 * w697787 F) := by
  classical
  set B := w255201 G α β lam + 2 * w697787 F with w332491
  have hB0 : 0 ≤ B := by
    have := w340527 G α β lam
    have := w602543 (F := F)
    linarith
  let x : ((Σ _ : ℕ, Fin 2 →₀ ℕ) ⊕ ((Fin 2 →₀ ℕ) ⊕ Fin 2)) → F :=
    Sum.elim (fun p => (G.coeff p.1).coeff p.2) (Sum.elim lam.coeff ![α, β])
  let s := (G.support.sigma fun i => (G.coeff i).support).disjSum (lam.support.disjSum (Finset.univ : Finset (Fin 2)))
  have hsum : ∑ k ∈ s, w351061.ht (x k) = w255201 G α β lam := by
    simp only [s, x, Finset.sum_disjSum, Sum.elim_inl, Sum.elim_inr, Finset.sum_sigma, Fin.sum_univ_two,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    unfold w255201 v152075 v088786
    ring
  obtain ⟨m, y, hm0, hml, hy⟩ := hb F _ s x
  rw [hsum] at hml hy
  have h0 : w439130.v896959.w168457 (0 : 𝓞 F) = 0 := by
    simp [w439130.v896959.w168457, w439130.D.w991617.w016771]
  have w579418 : ∀ z : F, z = 0 → ∃ y : 𝓞 F, (y : F) = m * z ∧ w439130.v896959.w168457 y ≤ B := fun z hz =>
    ⟨0, by rw [hz, mul_zero]; rfl, by rw [h0]; exact hB0⟩
  refine ⟨m, hm0, hml, fun i e => ?_, fun e => ?_, ?_, ?_⟩
  · by_cases hmem : (⟨i, e⟩ : Σ _ : ℕ, Fin 2 →₀ ℕ) ∈ G.support.sigma fun i => (G.coeff i).support
    · exact ⟨y (Sum.inl ⟨i, e⟩), hy _ (Finset.inl_mem_disjSum.2 hmem)⟩
    · refine w579418 _ ?_
      simp only [Finset.mem_sigma, Polynomial.mem_support_iff, MvPolynomial.mem_support_iff, not_and_or,
        not_not] at hmem
      rcases hmem with h | h
      · rw [h]; rfl
      · exact h
  · by_cases hmem : e ∈ lam.support
    · exact ⟨y (Sum.inr (Sum.inl e)), hy _ (Finset.inr_mem_disjSum.2 (Finset.inl_mem_disjSum.2 hmem))⟩
    · exact w579418 _ (by rwa [MvPolynomial.mem_support_iff, not_not] at hmem)
  · exact ⟨y (Sum.inr (Sum.inr 0)), hy _ (Finset.inr_mem_disjSum.2 (Finset.inr_mem_disjSum.2 (Finset.mem_univ _)))⟩
  · exact ⟨y (Sum.inr (Sum.inr 1)), hy _ (Finset.inr_mem_disjSum.2 (Finset.inr_mem_disjSum.2 (Finset.mem_univ _)))⟩

end w439130.w906888
