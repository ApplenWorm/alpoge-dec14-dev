import P.M29184

noncomputable section

open Filter Topology

namespace w439130.w772194.v385816

private lemma w795460 {k N : ℕ} (g : Fin k → v506607 N) (V : v506607 N) :
    V ∈ LinearMap.ker (Matrix.of g).mulVecLin ↔ ∀ a, g a ⬝ᵥ V = 0 := by
  simp [funext_iff, Matrix.mulVec]

private lemma w156596 {k N : ℕ} (g : Fin k → v506607 N) (hg : LinearIndependent ℂ g) :
    Module.finrank ℂ (LinearMap.range (Matrix.of g).mulVecLin) = k := by
  have h := LinearIndependent.rank_matrix (M := Matrix.of g) hg
  simpa [Matrix.rank] using h

theorem w515658 {k N : ℕ} (g : Fin k → v506607 N) (hg : LinearIndependent ℂ g) :
    Function.Surjective (Matrix.of g).mulVecLin := by
  rw [← LinearMap.range_eq_top]
  apply Submodule.eq_top_of_finrank_eq
  rw [w156596 g hg, Module.finrank_fin_fun]

theorem w082187 {k N : ℕ} (g : Fin k → v506607 N) (hg : LinearIndependent ℂ g) :
    Module.finrank ℂ (LinearMap.ker (Matrix.of g).mulVecLin) = N - k := by
  have h := LinearMap.finrank_range_add_finrank_ker (Matrix.of g).mulVecLin
  rw [w156596 g hg, Module.finrank_fin_fun] at h
  omega

theorem w486278 {k N : ℕ} (g : Fin k → v506607 N) (hg : LinearIndependent ℂ g) :
    ∃ β : Fin k → Fin N, (Matrix.of fun a b => g a (β b)).det ≠ 0 := by
  let c : Fin N → Fin k → ℂ := fun l a => g a l
  have w477261 : Submodule.span ℂ (Set.range c) = ⊤ := by
    rw [eq_top_iff]
    rintro w -
    obtain ⟨v, rfl⟩ := w515658 g hg w
    have : (Matrix.of g).mulVecLin v = ∑ l, v l • c l := by
      ext a
      simp [Matrix.mulVec, dotProduct, c, mul_comm]
    rw [this]
    exact Submodule.sum_mem _ fun l _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨l, rfl⟩)
  obtain ⟨κ, a, -, w217862, hli⟩ := exists_linearIndependent' ℂ c
  have : Finite κ := hli.finite
  have : Fintype κ := Fintype.ofFinite κ
  have hcard : Fintype.card κ = k := by
    rw [← finrank_span_eq_card hli, w217862, w477261, finrank_top, Module.finrank_fin_fun]
  let e : κ ≃ Fin k := Fintype.equivFinOfCardEq hcard
  refine ⟨a ∘ e.symm, ?_⟩
  have hcols : LinearIndependent ℂ (Matrix.of fun a' b => g a' ((a ∘ e.symm) b)).col := by
    have := hli.comp e.symm e.symm.injective
    convert this using 1
    funext b a'
    rfl
  rw [Matrix.linearIndependent_cols_iff_isUnit, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero] at hcols
  exact hcols

theorem w650131 {k N : ℕ} (g : Fin k → v506607 N) (β : Fin k → Fin N)
    (h : (Matrix.of fun a b => g a (β b)).det ≠ 0) : LinearIndependent ℂ g := by
  have hrows : LinearIndependent ℂ (Matrix.of fun a b => g a (β b)).row := by
    rw [Matrix.linearIndependent_rows_iff_isUnit, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
    exact h
  apply LinearIndependent.of_comp (LinearMap.funLeft ℂ ℂ β)
  convert hrows using 1
  funext a b
  rfl

variable {N n : ℕ} (C : Cone N n)

theorem w655397 {y : v506607 N} (hy : y ∈ C.w715738) : ∃ μ : Fin C.w492881 → Fin C.count,
    LinearIndependent ℂ (fun a => w466165 (C.eqn (μ a)) y) ∧
    ∀ᶠ z in 𝓝 y, (∀ a, MvPolynomial.eval z (C.eqn (μ a)) = 0) → z ∈ C.w715738 := by
  obtain ⟨μ, hμ, h, hh, w547959⟩ := C.smooth y hy.1 hy.2
  refine ⟨μ, hμ, ?_⟩
  have h1 : ∀ᶠ z in 𝓝 y, MvPolynomial.eval z h ≠ 0 :=
    ((MvPolynomial.continuous_eval h).continuousAt).eventually_ne hh
  have h2 : ∀ᶠ z in 𝓝 y, z ≠ 0 := continuousAt_id.eventually_ne hy.1
  filter_upwards [h1, h2] with z hz w333658 w579418
  refine ⟨w333658, fun j => ?_⟩
  obtain ⟨c, hc⟩ := (Ideal.mem_span_range_iff_exists_fun).1 (w547959 j)
  have := congrArg (MvPolynomial.eval z) hc
  simp only [map_mul, map_sum, w579418, mul_zero, Finset.sum_const_zero] at this
  exact (mul_eq_zero.1 this.symm).resolve_left hz

private lemma w264601 {y : v506607 N} (hy : y ∈ C.w715738) : ∃ μ : Fin C.w492881 → Fin C.count,
    LinearIndependent ℂ (fun a => w466165 (C.eqn (μ a)) y) ∧ ∀ j, ∃ c : Fin C.w492881 → ℂ,
      w466165 (C.eqn j) y = ∑ a, c a • w466165 (C.eqn (μ a)) y := by
  obtain ⟨μ, hμ, h, hh, w547959⟩ := C.smooth y hy.1 hy.2
  refine ⟨μ, hμ, fun j => ?_⟩
  obtain ⟨c, hc⟩ := (Ideal.mem_span_range_iff_exists_fun).1 (w547959 j)
  refine ⟨fun a => (MvPolynomial.eval y h)⁻¹ * MvPolynomial.eval y (c a), ?_⟩
  ext i
  have := congrArg (fun p => MvPolynomial.eval y (MvPolynomial.pderiv i p)) hc
  simp only [map_sum, Derivation.leibniz, smul_eq_mul, map_add, map_mul, hy.2, zero_mul,
    add_zero] at this
  simp only [w466165, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  simp_rw [mul_assoc, ← Finset.mul_sum, this, inv_mul_cancel_left₀ hh]

private lemma w814046 {y : v506607 N} (hy : y ∈ C.w715738) : ∃ μ : Fin C.w492881 → Fin C.count,
    LinearIndependent ℂ (fun a => w466165 (C.eqn (μ a)) y) ∧
    LinearMap.ker (Matrix.of fun j => w466165 (C.eqn j) y).mulVecLin =
      LinearMap.ker (Matrix.of fun a => w466165 (C.eqn (μ a)) y).mulVecLin := by
  obtain ⟨μ, hμ, hc⟩ := w264601 C hy
  refine ⟨μ, hμ, le_antisymm ?_ ?_⟩
  · intro V hV
    rw [w795460] at hV ⊢
    exact fun a => hV (μ a)
  · intro V hV
    rw [w795460] at hV ⊢
    intro j
    obtain ⟨c, hcj⟩ := hc j
    simp [hcj, sum_dotProduct, smul_dotProduct, hV]

theorem w329820 {y : v506607 N} (hy : y ∈ C.w715738) :
    Module.finrank ℂ (LinearMap.ker (Matrix.of fun j => w466165 (C.eqn j) y).mulVecLin) = n + 1 := by
  obtain ⟨μ, hμ, heq⟩ := w814046 C hy
  rw [heq, w082187 _ hμ]
  have := C.dim
  omega

theorem w734008 {y : v506607 N} (hy : y ∈ C.w715738) (μ : Fin C.w492881 → Fin C.count)
    (hμ : LinearIndependent ℂ fun a => w466165 (C.eqn (μ a)) y) (V : v506607 N) :
    C.v864413 y V ↔ ∀ a, w466165 (C.eqn (μ a)) y ⬝ᵥ V = 0 := by
  have hle : LinearMap.ker (Matrix.of fun j => w466165 (C.eqn j) y).mulVecLin ≤
      LinearMap.ker (Matrix.of fun a => w466165 (C.eqn (μ a)) y).mulVecLin := by
    intro W hW
    rw [w795460] at hW ⊢
    exact fun a => hW (μ a)
  have heq := Submodule.eq_of_le_of_finrank_eq hle (by
    rw [w329820 C hy, w082187 _ hμ]
    have := C.dim
    omega)
  constructor
  · intro hV a
    exact hV (μ a)
  · intro hV
    have hmem : V ∈ LinearMap.ker (Matrix.of fun a => w466165 (C.eqn (μ a)) y).mulVecLin := (w795460 _ V).2 hV
    rw [← heq, w795460] at hmem
    exact hmem

end w439130.w772194.v385816
