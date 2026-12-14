module
public import Mathlib.NumberTheory.NumberField.House
public import Mathlib.NumberTheory.NumberField.Ideal.KummerDedekind
public import Mathlib.RingTheory.Ideal.Norm.AbsNorm

@[expose] public section

open scoped NumberField

variable {K : Type*} [Field K] [NumberField K]

theorem w866740 {x : 𝓞 K} {l : ℕ} (hl : l.Prime)
    (hx : l ∣ (Algebra.norm ℤ x).natAbs) :
    ∃ q : Ideal (𝓞 K), q.IsMaximal ∧ (l : 𝓞 K) ∈ q ∧ x ∈ q := by
  obtain ⟨q, hq, w563765, hdvd⟩ := Ideal.exists_isMaximal_dvd_of_dvd_absNorm' hl
    (Ideal.span {x}) (by rwa [Ideal.absNorm_span_singleton])
  refine ⟨q, hq, ?_, ?_⟩
  · have hmem : (l : ℤ) ∈ q.under ℤ := by
      rw [w563765]
      exact Ideal.mem_span_singleton_self _
    rw [Ideal.mem_comap] at hmem
    simpa using hmem
  · exact (Ideal.span_singleton_le_iff_mem q).mp (Ideal.le_of_dvd hdvd)
