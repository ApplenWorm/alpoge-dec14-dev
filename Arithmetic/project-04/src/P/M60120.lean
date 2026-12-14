module
public import Mathlib.RingTheory.Valuation.LocalSubring
public import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
public import Mathlib.RingTheory.AlgebraicIndependent.Transcendental

@[expose] public section

namespace w439130.v875870.w604267.w631147

theorem w753487 {L M : Type*} [Field L] [Field M] (f : L →+* M) (O₁ : ValuationSubring L) :
    ∃ O : ValuationSubring M, O.comap f = O₁ := by
  obtain ⟨O, hle, hloc⟩ := (O₁.toLocalSubring.map f).exists_le_valuationSubring
  refine ⟨O, ValuationSubring.ext _ _ fun x => ⟨fun hx => ?_, fun hx => hle ⟨x, hx, rfl⟩⟩⟩
  rw [ValuationSubring.mem_comap] at hx
  by_contra hx1
  have hx0 : x ≠ 0 := fun h => hx1 (h ▸ O₁.zero_mem)
  have hinv : x⁻¹ ∈ O₁ := (O₁.mem_or_inv_mem x).resolve_left hx1
  have hfx : f x⁻¹ * f x = 1 := by rw [← map_mul, inv_mul_cancel₀ hx0, map_one]
  have hu : IsUnit (Subring.inclusion hle ⟨f x⁻¹, x⁻¹, hinv, rfl⟩) :=
    isUnit_iff_exists_inv.mpr ⟨⟨f x, hx⟩, Subtype.ext hfx⟩
  obtain ⟨⟨y, z, hz, rfl⟩, hy⟩ := isUnit_iff_exists_inv.mp (hloc.map_nonunit _ hu)
  have hzx : f z = f x := by
    have h := congrArg Subtype.val hy
    simp only [Subring.coe_mul, OneMemClass.coe_one] at h
    rw [← one_mul (f z), ← hfx, mul_comm (f x⁻¹), mul_assoc, h, mul_one]
  exact hx1 (f.injective hzx ▸ hz)

theorem w339840 {K L M : Type} [Field K] [Field L] [Field M] [CharZero K] [CharZero L]
    [CharZero M] [Algebra K M] [Algebra L M] [Algebra.IsAlgebraic K M] [Algebra.IsAlgebraic L M] {n s : ℕ}
    {τ : Fin n → K} {T : Fin s → L} (hτ : IsTranscendenceBasis ℚ τ) (hT : IsTranscendenceBasis ℚ T) : s = n := by
  have hK := trdeg_add_eq ℚ K (A := M)
  have hL := trdeg_add_eq ℚ L (A := M)
  rw [trdeg_eq_zero (R := K) (A := M), add_zero, ← hτ.cardinalMk_eq_trdeg] at hK
  rw [trdeg_eq_zero (R := L) (A := M), add_zero, ← hT.cardinalMk_eq_trdeg, ← hK] at hL
  simpa using hL

end w439130.v875870.w604267.w631147
