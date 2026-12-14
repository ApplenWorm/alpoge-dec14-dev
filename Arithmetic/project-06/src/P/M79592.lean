module
public import P.M78374

@[expose] public section

namespace w387988

theorem w595064 (L : PeriodPair) (M : AddSubgroup ℂ) {n : ℕ}
    (hn : 0 < n) (w944725 : ∀ x ∈ L.lattice, x ∈ M) (hM : ∀ x ∈ M, (n : ℂ) * x ∈ L.lattice) :
    ∃ L' : PeriodPair, ∀ z, z ∈ L'.lattice ↔ z ∈ M := by
  classical
  have w929843 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  let S : PeriodPair :=
    { ω₁ := (n : ℂ)⁻¹ * L.ω₁
      ω₂ := (n : ℂ)⁻¹ * L.ω₂
      indep := by
        refine LinearIndependent.pair_iff.mpr fun s t hst => ?_
        refine LinearIndependent.pair_iff.mp L.indep s t ?_
        have h := congrArg ((n : ℂ) * ·) hst
        simp only [Complex.real_smul, mul_zero] at h ⊢
        rw [← h]
        field_simp }
  let N : Submodule ℤ ℂ := M.toIntSubmodule
  have w790653 : (N : Set ℂ) ⊆ S.lattice := by
    intro x hx
    obtain ⟨a, b, e⟩ := PeriodPair.mem_lattice.mp (hM x hx)
    refine PeriodPair.mem_lattice.mpr ⟨a, b, ?_⟩
    calc (a : ℂ) * ((n : ℂ)⁻¹ * L.ω₁) + b * ((n : ℂ)⁻¹ * L.ω₂)
        = (n : ℂ)⁻¹ * (a * L.ω₁ + b * L.ω₂) := by ring
      _ = x := by rw [e, inv_mul_cancel_left₀ w929843]
  have : DiscreteTopology N :=
    DiscreteTopology.of_subset (s := (S.lattice : Set ℂ))
      (inferInstanceAs (DiscreteTopology S.lattice)) w790653
  have : IsZLattice ℝ N := by
    refine ⟨eq_top_iff.mpr ?_⟩
    rw [← L.basis.span_eq]
    refine Submodule.span_mono ?_
    rintro _ ⟨i, rfl⟩
    fin_cases i
    · simpa [N] using w944725 _ L.ω₁_mem_lattice
    · simpa [N] using w944725 _ L.ω₂_mem_lattice
  have hr : Module.finrank ℤ N = 2 := by
    rw [ZLattice.rank ℝ N, Complex.finrank_real_complex]
  have := ZLattice.module_free ℝ N
  have := ZLattice.module_finite ℝ N
  let B := (Module.finBasisOfFinrankEq ℤ N hr).ofZLatticeBasis ℝ N
  have hB : ![B 0, B 1] = ⇑B := by
    ext i
    fin_cases i <;> rfl
  refine ⟨⟨B 0, B 1, hB ▸ B.linearIndependent⟩, fun z => ?_⟩
  have w286148 : ({B 0, B 1} : Set ℂ) = Set.range B := by
    rw [← hB, Matrix.range_cons, Matrix.range_cons, Matrix.range_empty, Set.union_empty,
      Set.singleton_union]
    rfl
  change z ∈ Submodule.span ℤ {B 0, B 1} ↔ z ∈ N
  rw [w286148, Module.Basis.ofZLatticeBasis_span]

end w387988
