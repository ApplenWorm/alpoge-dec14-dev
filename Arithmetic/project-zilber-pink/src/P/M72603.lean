module
public import P.M26888

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace w883580.Field.v690086.w993584.w198344.w758188
open w357961 w357961.w080701 w903466 w883580 w883580.Field w883580.Field.v690086 w883580.Field.v690086.w993584

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem w549645 {w : w178017 L} {c₂ cF : ℕ} {sc : w816080} {g : w566519} {w465045 : ℝ} {σ : L ≃ₐ[ℚ] L} {p : v921748 L}
    {κ : Type} [Fintype κ] [DecidableEq κ] (K : w446630 w c₂ cF sc g w465045 σ p κ) :
    Real.log (Nat.card (𝓞 L ⧸ RingHom.ker p.1.ι)) ≤ w465045 := by
  classical
  have hd : Module.finrank ℤ (𝓞 L) = Fintype.card w.D := Module.finrank_eq_card_basis w.ω
  have hle : Ideal.span {((p.1.P : ℕ) : 𝓞 L)} ≤ RingHom.ker p.1.ι := by
    rw [Ideal.span_le, Set.singleton_subset_iff]
    exact w575112 p.1.ι
  have hN : Ideal.absNorm (Ideal.span {((p.1.P : ℕ) : 𝓞 L)}) = (p.1.P : ℕ) ^ Fintype.card w.D := by
    have hcast : ((p.1.P : ℕ) : 𝓞 L) = algebraMap ℤ (𝓞 L) ((p.1.P : ℕ) : ℤ) := by simp
    rw [Ideal.absNorm_span_singleton, hcast, Algebra.norm_algebraMap, hd]
    simp [Int.natAbs_pow]
  have hcard : Nat.card (𝓞 L ⧸ RingHom.ker p.1.ι) ≤ (p.1.P : ℕ) ^ Fintype.card w.D := by
    have h1 := Ideal.absNorm_dvd_absNorm_of_le hle
    rw [hN] at h1
    have h2 := Nat.le_of_dvd (pow_pos p.1.P.2.pos _) h1
    rwa [Ideal.absNorm_apply, Submodule.cardQuot_apply] at h2
  have hT : (Nat.card (𝓞 L ⧸ RingHom.ker p.1.ι) : ℝ) ≤ w465045 :=
    calc (Nat.card (𝓞 L ⧸ RingHom.ker p.1.ι) : ℝ) ≤ (((p.1.P : ℕ) ^ Fintype.card w.D : ℕ) : ℝ) := by
          exact_mod_cast hcard
      _ = (w147085 p : ℝ) ^ Fintype.card w.D := by push_cast; rfl
      _ ≤ w465045 := K.w534064
  exact (Real.log_le_self (Nat.cast_nonneg _)).trans hT

end w883580.Field.v690086.w993584.w198344.w758188
