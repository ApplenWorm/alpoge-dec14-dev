module
public import P.M68006
public import P.M21587
public import P.M16074

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

noncomputable section

open MeasureTheory
open scoped NNReal BigOperators NumberField

namespace w883580.Field.v690086.w993584.w940195

open w357961 w357961.w080701 w903466 w904492 w883580 w883580.Field w883580.Field.v690086 w883580.Field.v690086.w993584 w883580.Field.v690086.w993584.w323032

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]
variable {w : w178017 L} {c cF : ℕ} {sc : w816080} {g : w566519} {w465045 : ℝ} {σ : L ≃ₐ[ℚ] L} {p : v921748 L} {κ : Type}
  [Fintype κ] [DecidableEq κ]

theorem w053371 (K : w446630 w c cF sc g w465045 σ p κ) :
    ∃ (C : Type) (_ : Fintype C) (_ : DecidableEq C) (c₀ : C) (ul : C → 𝓞 L), ul c₀ = 0 ∧
      Nat.card (𝓞 L ⧸ RingHom.ker p.1.ι) = Fintype.card C ∧ Fintype.card C = w147085 p ^ w852458 p ∧
      (Fintype.card C : ℝ) ≤ sc.T ∧
      (∀ τ : L ≃ₐ[ℚ] L, τ = σ ∨ τ = 1 → Function.Injective (fun v => p.1.ι (τ • ul v)) ∧
        ∀ v (n : ℤ), n < 0 → τ • ul v ≠ (n : 𝓞 L)) ∧
      ∀ v, NumberField.house (ul v : L) ≤ sc.T ^ 62 := by
  obtain ⟨C, hF, hD, c₀, ul, h0, hcard, -, hT, hinj, hneg, w115161⟩ :=
    w883580.Field.v690086.w993584.w888826.w174603 K
  have hq : Ideal.absNorm (RingHom.ker p.1.ι) = Nat.card (𝓞 L ⧸ RingHom.ker p.1.ι) := by
    rw [Ideal.absNorm_apply, Submodule.cardQuot_apply]
  have hfix : ∀ n : ℤ, σ • (n : 𝓞 L) = n := fun n => by
    have h := map_intCast (MulSemiringAction.toRingHom (L ≃ₐ[ℚ] L) (𝓞 L) σ) n
    rwa [MulSemiringAction.toRingHom_apply] at h
  refine ⟨C, hF, hD, c₀, ul, h0, hcard, ?_, hT, ?_, w115161⟩
  · have hN : Ideal.absNorm (RingHom.ker p.1.ι) =
        (p.1.P : ℕ) ^ w008867 L p.1.P (RingHom.ker p.1.ι) := (w219854 p).1
    show Fintype.card C = (p.1.P : ℕ) ^ w008867 L p.1.P (RingHom.ker p.1.ι)
    rw [← hcard, ← hq]
    exact hN
  · intro τ hτ
    rcases hτ with rfl | rfl
    · exact ⟨hinj, hneg⟩
    · refine ⟨fun v v' h => hinj ?_, fun v n hn h => hneg v n hn ?_⟩
      · have h' : p.1.ι (ul v) = p.1.ι (ul v') := by simpa only [one_smul] using h
        show p.1.ι (σ • ul v) = p.1.ι (σ • ul v')
        rw [K.frob, K.frob, h']
      · have h' : ul v = (n : 𝓞 L) := by simpa only [one_smul] using h
        rw [h', hfix]

end w883580.Field.v690086.w993584.w940195
