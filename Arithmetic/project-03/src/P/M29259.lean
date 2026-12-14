module
public import P.M61271

@[expose] public section

noncomputable section

namespace w439130.w364882

open MvPolynomial Matrix

private theorem w900287 {k σ μ ι : Type} [Field k] [Fintype ι]
    (φ : MvPolynomial σ k ≃ₐ[k] MvPolynomial σ k) (B : Matrix μ ι (MvPolynomial σ k))
    (x : ι → MvPolynomial σ k) (m : μ) : (B.map φ *ᵥ fun i => φ (x i)) m = φ ((B *ᵥ x) m) := by
  simp [Matrix.mulVec, dotProduct, map_sum]

theorem w471040.v529181 {k σ μ ι : Type} [Field k] [Fintype ι] {A : Matrix μ ι (MvPolynomial σ k)} {β : ℕ}
    (ψ : MvPolynomial σ k ≃ₐ[k] MvPolynomial σ k) (hψ : ∀ Q, (ψ Q).totalDegree = Q.totalDegree)
    (h : w471040 (A.map ψ) β) : w471040 A β := by
  have hsymm : ∀ Q, (ψ.symm Q).totalDegree = Q.totalDegree := fun Q => by
    simpa using (hψ (ψ.symm Q)).symm
  have w266882 : (A.map ψ).map ψ.symm = A := by
    ext i j
    simp
  obtain ⟨h1, h2⟩ := h
  refine ⟨fun x hx => ?_, fun x e he => ?_⟩
  · have hx' : A.map ψ *ᵥ (fun i => ψ (x i)) = 0 := by
      funext m
      rw [w900287, hx]
      simp
    have w275348 : ∀ v ∈ Submodule.span (MvPolynomial σ k)
        {v | A.map ψ *ᵥ v = 0 ∧ ∀ i, (v i).totalDegree ≤ β},
        (fun i => ψ.symm (v i)) ∈
          Submodule.span (MvPolynomial σ k) {v | A *ᵥ v = 0 ∧ ∀ i, (v i).totalDegree ≤ β} := by
      intro v w573381
      induction w573381 using Submodule.span_induction with
      | mem v w573381 =>
        obtain ⟨hv1, w291978⟩ := w573381
        apply Submodule.subset_span
        refine ⟨?_, fun i => (hsymm _).trans_le (w291978 i)⟩
        funext m
        rw [← w266882, w900287, hv1]
        simp
      | zero =>
        convert Submodule.zero_mem _ using 1
        funext i
        simp
      | add v w _ _ w573381 hw =>
        convert Submodule.add_mem _ w573381 hw using 1
        funext i
        simp
      | smul a v _ w573381 =>
        convert Submodule.smul_mem _ (ψ.symm a) w573381 using 1
        funext i
        simp
    simpa using w275348 _ (h1 _ hx')
  · have w681963 : ∀ m, ((A.map ψ *ᵥ fun i => ψ (x i)) m).totalDegree ≤ e := by
      intro m
      rw [w900287, hψ]
      exact he m
    obtain ⟨x', w769502, w205954⟩ := h2 _ e w681963
    refine ⟨fun i => ψ.symm (x' i), ?_, fun i => (hsymm _).trans_le (w205954 i)⟩
    funext m
    conv_lhs => rw [← w266882]
    rw [w900287, w769502, w900287]
    simp

end w439130.w364882
