module
public import Mathlib

@[expose] public section

noncomputable section

namespace w439130.w056416

theorem w711430 {N : Type*} [Fintype N] {δ : MvPolynomial N ℂ} (hδ : δ ≠ 0) :
    IsConnected {w : N → ℂ | MvPolynomial.eval w δ ≠ 0} := by
  classical
  have w713276 : {w : N → ℂ | MvPolynomial.eval w δ ≠ 0}.Nonempty := by
    by_contra h
    apply hδ
    apply MvPolynomial.funext
    intro x
    simp only [Set.not_nonempty_iff_eq_empty, Set.eq_empty_iff_forall_notMem, Set.mem_ofPred_eq,
      not_not] at h
    simp [h x]
  refine IsPathConnected.isConnected (isPathConnected_iff.2 ⟨w713276, fun u hu v w573381 => ?_⟩)
  set L : ℂ → N → ℂ := fun s => u + s • (v - u) with hL
  set g : N → Polynomial ℂ := fun i => Polynomial.C (u i) + Polynomial.X * Polynomial.C (v i - u i)
  set q : Polynomial ℂ := MvPolynomial.aeval g δ
  have hq : ∀ s : ℂ, q.eval s = MvPolynomial.eval (L s) δ := by
    intro s
    have h : (Polynomial.evalRingHom s).comp (MvPolynomial.aeval g).toRingHom =
        MvPolynomial.eval (L s) := by
      apply MvPolynomial.ringHom_ext
      · intro r
        simp
      · intro i
        simp [g, L]
    exact DFunLike.congr_fun h δ
  have w190203 : q ≠ 0 := by
    intro h0
    apply hu
    have := hq 0
    simpa [h0, L] using this.symm
  have w512847 : ({s : ℂ | q.IsRoot s}).Countable := (Polynomial.finite_setOfPred_isRoot w190203).countable
  have hrank : 1 < Module.rank ℝ ℂ := by simp [Complex.rank_real_complex]
  have hpc := w512847.isPathConnected_compl_of_one_lt_rank hrank
  have h0 : (0 : ℂ) ∈ {s : ℂ | q.IsRoot s}ᶜ := by
    simpa [Polynomial.IsRoot, hq, L] using hu
  have h1 : (1 : ℂ) ∈ {s : ℂ | q.IsRoot s}ᶜ := by
    simpa [Polynomial.IsRoot, hq, L] using w573381
  have w513829 := (hpc.joinedIn 0 h0 1 h1).map (f := L) (by fun_prop)
  have w262360 : L 0 = u := by simp [L]
  have w831488 : L 1 = v := by simp [L]
  rw [w262360, w831488] at w513829
  refine w513829.mono ?_
  rintro _ ⟨s, hs, rfl⟩
  simpa [Polynomial.IsRoot, hq] using hs

end w439130.w056416
