import Mathlib
import P.M33870
import P.M96595
import P.M46765
import P.M34496
import P.M68724

namespace v648205

namespace w507089

open NumberField NumberField.InfinitePlace

noncomputable section

theorem w692722 {K M : Type} [Field K] [NumberField K] [Field M]
    [NumberField M] [Algebra K M] [IsGalois K M] (hab : ∀ a b : Gal(M/K), a * b = b * a)
    (D : Subgroup Gal(M/K)) {p : Ideal (𝓞 K)} (hp : p.IsMaximal) (w092302 : ¬ w988379 K M p) :
    v254319 K M p ∈ D ↔ ∃ P : Ideal (𝓞 (IntermediateField.fixedField D)), P.IsMaximal ∧
      Ideal.relNorm (𝓞 K) P = p := by
  set F := IntermediateField.fixedField D with w517647
  constructor
  · intro hF
    obtain ⟨P', w892093, w136494⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := 𝓞 M) p
    have hP' : P'.under (𝓞 K) = p := (Ideal.over_def P' p).symm
    obtain ⟨h1, -, -⟩ := w170872 hab D hp w092302 hF P' hP'
    exact ⟨P'.under (𝓞 F), Ideal.IsMaximal.under _ P', h1⟩
  · rintro ⟨P, w044968, w773064⟩
    have w577635 : P.under (𝓞 K) = p := by
      have hle : p ≤ P.under (𝓞 K) := by rw [← w773064]; exact Ideal.relNorm_le_comap (𝓞 K) P
      have w713276 : P.under (𝓞 K) ≠ ⊤ := (Ideal.IsMaximal.under (𝓞 K) P).ne_top
      exact (hp.eq_of_le w713276 hle).symm
    have : P.LiesOver p := ⟨w577635.symm⟩
    have hf : P.inertiaDeg (𝓞 K) = 1 := by
      have h := Ideal.relNorm_eq_pow_of_isMaximal P p
      rw [w773064] at h
      have h2 := congrArg Ideal.absNorm h
      rw [map_pow] at h2
      have hp0 : p ≠ ⊥ :=
        Ring.ne_bot_of_isMaximal_of_not_isField hp (RingOfIntegers.not_isField K)
      have w112245 : 2 ≤ Ideal.absNorm p := by
        have a0 : Ideal.absNorm p ≠ 0 := fun h => hp0 (Ideal.absNorm_eq_zero_iff.mp h)
        have a1 : Ideal.absNorm p ≠ 1 := fun h => hp.ne_top (Ideal.absNorm_eq_one_iff.mp h)
        omega
      exact (Nat.pow_right_injective w112245 (by simpa using h2.symm))
    obtain ⟨Q, w703124, w070215⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := 𝓞 M) P
    have hQP : Q.under (𝓞 F) = P := (Ideal.over_def Q P).symm
    have w375737 : Q.under (𝓞 K) = p := by rw [← Ideal.under_under Q (B := 𝓞 F), hQP, w577635]
    have : Q.IsPrime := w703124.isPrime
    obtain ⟨σ, hσ⟩ := IsArithFrobAt.exists_of_isInvariant (𝓞 F) Gal(M/F) Q
    have hτ := w015166 hab hp w092302 Q w375737
    have hmem := w885112 Q σ hσ (v254319 K M p) hτ
    rw [hQP, hf, pow_one, w715210 w092302 Q w375737, Subgroup.mem_bot,
      mul_inv_eq_one] at hmem
    rw [← hmem, ← IntermediateField.fixingSubgroup_fixedField D, ← w517647,
      IntermediateField.mem_fixingSubgroup_iff]
    intro x hx
    exact σ.commutes ⟨x, hx⟩

end

end w507089

end v648205
