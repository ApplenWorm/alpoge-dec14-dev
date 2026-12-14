module

public import P.M87564

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace w920300.v493898.w925054
open w357961 w357961.w080701 w903466 w883580 w883580.Field w883580.Field.v690086 w920300.v493898

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem w008963 (w : w178017 L) {P : Nat.Primes} (hP : P ∈ w.w467740) {n : ℕ} (hn : 1 ≤ n) (a : 𝓞 L) :
    w.ι P hP a = (((w.w293067 P n a).val : ℕ) : w637941 P) := by
  have : NeZero ((P : ℕ) ^ n) := ⟨pow_ne_zero _ P.2.ne_zero⟩
  have h1 := w.w680422 hP (j := 1) hn a
  rw [ZMod.castHom_apply, ZMod.cast_eq_val] at h1
  rw [w.w850014 P hP a, ← w.w191849 hP, ← h1, ZMod.val_natCast, pow_one]
  exact (CharP.natCast_eq_natCast (w637941 P) (P : ℕ)).2 (Nat.mod_modEq _ _)

theorem w151289 {ϖ : 𝓞 L} (w925635 : ∀ (τ : L ≃ₐ[ℚ] L) (v : ℤ), 1 ≤ v → v ≤ 3 → τ • ϖ ≠ (v : 𝓞 L)) :
    ∃ C : ℝ, 0 < C ∧ ∀ (w : w178017 L) (P : Nat.Primes) (hP : P ∈ w.w467740), C ≤ ((P : ℕ) : ℝ) →
      ∀ (τ : L ≃ₐ[ℚ] L) (v : ℤ), 1 ≤ v → v ≤ 3 → w.ι P hP (τ • ϖ) ≠ (v : w637941 P) := by
  classical
  refine ⟨1 + ∑ τ : L ≃ₐ[ℚ] L, ∑ v ∈ Finset.Icc (1 : ℤ) 3,
      ((Algebra.norm ℤ (τ • ϖ - (v : 𝓞 L))).natAbs : ℝ), by positivity, ?_⟩
  intro w P hP hC τ v hv1 w677075 heq
  have h0 : w.ι P hP (τ • ϖ - (v : 𝓞 L)) = 0 := by rw [map_sub, map_intCast, heq, sub_self]
  have hdvd := w.w250257 hP ((w.v420115 hP _).1 h0)
  have w713276 : Algebra.norm ℤ (τ • ϖ - (v : 𝓞 L)) ≠ 0 := by
    rw [Ne, Algebra.norm_eq_zero_iff, sub_eq_zero]
    exact w925635 τ v hv1 w677075
  have hle : (P : ℕ) ≤ (Algebra.norm ℤ (τ • ϖ - (v : 𝓞 L))).natAbs :=
    Nat.le_of_dvd (Int.natAbs_pos.2 w713276) (Int.natCast_dvd.1 hdvd)
  have w220495 : ((Algebra.norm ℤ (τ • ϖ - (v : 𝓞 L))).natAbs : ℝ) ≤ ∑ τ' : L ≃ₐ[ℚ] L,
      ∑ v' ∈ Finset.Icc (1 : ℤ) 3, ((Algebra.norm ℤ (τ' • ϖ - (v' : 𝓞 L))).natAbs : ℝ) := by
    calc ((Algebra.norm ℤ (τ • ϖ - (v : 𝓞 L))).natAbs : ℝ)
        ≤ ∑ v' ∈ Finset.Icc (1 : ℤ) 3, ((Algebra.norm ℤ (τ • ϖ - (v' : 𝓞 L))).natAbs : ℝ) :=
          Finset.single_le_sum (f := fun v' : ℤ => ((Algebra.norm ℤ (τ • ϖ - (v' : 𝓞 L))).natAbs : ℝ))
            (fun _ _ => by positivity) (Finset.mem_Icc.2 ⟨hv1, w677075⟩)
      _ ≤ _ := Finset.single_le_sum
          (f := fun τ' : L ≃ₐ[ℚ] L => ∑ v' ∈ Finset.Icc (1 : ℤ) 3,
            ((Algebra.norm ℤ (τ' • ϖ - (v' : 𝓞 L))).natAbs : ℝ))
          (fun _ _ => Finset.sum_nonneg fun _ _ => by positivity) (Finset.mem_univ τ)
  have w704251 : ((P : ℕ) : ℝ) ≤ ((Algebra.norm ℤ (τ • ϖ - (v : 𝓞 L))).natAbs : ℝ) := by exact_mod_cast hle
  linarith

end w920300.v493898.w925054
