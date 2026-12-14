module

public import P.M26907
public import P.M07723
public import Mathlib.RingTheory.Ideal.GoingUp

@[expose] public section

noncomputable section

open scoped NumberField

namespace w920300.w792438

open w883580 w883580.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem w061108 (P : Nat.Primes) (hP : w767388 L P) : ∃ p : v921748 L, p.1.P = P := by
  have : Fact (P : ℕ).Prime := ⟨P.2⟩
  have hmax : (Ideal.span {((P : ℕ) : ℤ)}).IsMaximal :=
    PrincipalIdealRing.isMaximal_of_irreducible
      (Nat.prime_iff_prime_int.mp P.2).irreducible
  obtain ⟨𝔓, w000060, w854551⟩ :=
    Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := 𝓞 L) (Ideal.span {((P : ℕ) : ℤ)})
  have hmem : ((P : ℕ) : 𝓞 L) ∈ 𝔓 := by
    have h1 : ((P : ℕ) : ℤ) ∈ 𝔓.under ℤ := by
      rw [← Ideal.over_def 𝔓 (Ideal.span {((P : ℕ) : ℤ)})]
      exact Ideal.mem_span_singleton_self _
    rw [Ideal.under, Ideal.mem_comap] at h1
    simpa using h1
  obtain ⟨ι, -⟩ := w337518 (L := L) (P : ℕ) 𝔓 hmem
  exact ⟨⟨⟨P, ι⟩, hP⟩, rfl⟩

end w920300.w792438
