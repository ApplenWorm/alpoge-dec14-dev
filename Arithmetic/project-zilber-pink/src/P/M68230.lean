module
public import P.M39079

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

noncomputable section
open MeasureTheory
open scoped NNReal NumberField
namespace w883580.Field.v690086.w998853
open w357961 w357961.w080701 w903466 w883580.Field w883580.Field.v690086

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {w : w178017 L} {sc : w816080} {g : w566519} {c : ℕ}
  {σ₀ σ₁ : Type} [Fintype σ₀] [DecidableEq σ₀] [Fintype σ₁] [DecidableEq σ₁]
  {w743383 w700772 : Type} [Fintype w743383] [DecidableEq w743383] [Fintype w700772] [DecidableEq w700772]
  {N : ℕ} [NeZero N] {w340002 : σ₀ ⊕ σ₁ → ℕ} [∀ γ, NeZero (w340002 γ)] (w696289 : w646399 w sc g c σ₀ σ₁ w743383 w700772 N w340002)

private theorem w360908 (A : w131897 → Prop) : 0 ≤ v780494 A := measureReal_nonneg

theorem w999119 (P : Nat.Primes) (n : ℕ) {ε δ : ℝ} (v : ℤ)
    (E : Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L) → w131897 → ZMod ((P : ℕ) ^ n)) (hE : w.w356504 P n ε E w696289.V)
    (hδ : v780494 (fun o => w.w623945 1 (w248530 w696289 v) o ≠ w.w623945 1 w696289.X o + (v : 𝓞 L) * w.w623945 1 (w696289.U (.inr w696289.j)) o) ≤ δ) :
    w.w356504 P n (2 * ε + δ) (w001849 w696289 E (v : ZMod ((P : ℕ) ^ n))) fun α => w.w623945 1 (w719592 w696289 v α) := by
  set s : ZMod ((P : ℕ) ^ n) := (v : ZMod ((P : ℕ) ^ n)) with hs
  let e : (Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L) → ZMod ((P : ℕ) ^ n)) ≃
      (Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L) → ZMod ((P : ℕ) ^ n)) :=
    { toFun := fun f i => Option.elim i.1 (f i + s * f (some (.inr w696289.j), i.2)) fun _ => f i
      invFun := fun f i => Option.elim i.1 (f i - s * f (some (.inr w696289.j), i.2)) fun _ => f i
      left_inv := by
        intro f
        funext i
        rcases i with ⟨_ | γ, τ'⟩ <;> simp
      right_inv := by
        intro f
        funext i
        rcases i with ⟨_ | γ, τ'⟩ <;> simp }
  refine ⟨?_, ?_⟩
  · convert w063112.w523873 hE.1 e
    all_goals first | rfl | (classical exact inferInstance)
  · rintro (_ | γ) τ'
    · have hA := hE.2 none τ'
      have hB := hE.2 (some (.inr w696289.j)) τ'
      have hsub : ∀ o, w001849 w696289 E s (none, τ') o ≠ w.w293067 P n (τ' • w.w623945 1 (w719592 w696289 v none) o) →
          (E (none, τ') o ≠ w.w293067 P n (τ' • w696289.V none o) ∨
            E (some (.inr w696289.j), τ') o ≠ w.w293067 P n (τ' • w696289.V (some (.inr w696289.j)) o)) ∨
          w.w623945 1 (w248530 w696289 v) o ≠ w.w623945 1 w696289.X o + (v : 𝓞 L) * w.w623945 1 (w696289.U (.inr w696289.j)) o := by
        intro o h
        by_contra hc
        push_neg at hc
        obtain ⟨⟨h1, h2⟩, h3⟩ := hc
        apply h
        show E (none, τ') o + s * E (some (.inr w696289.j), τ') o = w.w293067 P n (τ' • w.w623945 1 (w248530 w696289 v) o)
        have w573381 : τ' • ((v : 𝓞 L)) = (v : 𝓞 L) := by
          first
            | (rw [← zsmul_one, smul_comm, smul_one])
            | simp
        rw [h3, h1, h2, smul_add, smul_mul', map_add, w573381]
        congr 1
        rw [hs, ← zsmul_eq_mul, ← map_zsmul, zsmul_eq_mul]
        rfl
      have w076856 : 0 ≤ ε := le_trans (w360908 _) hA
      calc v780494 (fun o => w001849 w696289 E s (none, τ') o ≠ w.w293067 P n (τ' • w.w623945 1 (w719592 w696289 v none) o))
          ≤ v780494 (fun o => (E (none, τ') o ≠ w.w293067 P n (τ' • w696289.V none o) ∨
              E (some (.inr w696289.j), τ') o ≠ w.w293067 P n (τ' • w696289.V (some (.inr w696289.j)) o)) ∨
              w.w623945 1 (w248530 w696289 v) o ≠ w.w623945 1 w696289.X o + (v : 𝓞 L) * w.w623945 1 (w696289.U (.inr w696289.j)) o) :=
            measureReal_mono (fun o h => hsub o h)
        _ ≤ v780494 (fun o => E (none, τ') o ≠ w.w293067 P n (τ' • w696289.V none o)) +
              v780494 (fun o => E (some (.inr w696289.j), τ') o ≠ w.w293067 P n (τ' • w696289.V (some (.inr w696289.j)) o)) +
              v780494 (fun o => w.w623945 1 (w248530 w696289 v) o ≠ w.w623945 1 w696289.X o + (v : 𝓞 L) * w.w623945 1 (w696289.U (.inr w696289.j)) o) := by
            refine le_trans (measureReal_union_le _ _) ?_
            exact add_le_add (measureReal_union_le _ _) le_rfl
        _ ≤ 2 * ε + δ := by linarith
    · have hA := hE.2 (some γ) τ'
      have w522544 : 0 ≤ δ := le_trans (w360908 _) hδ
      have w076856 : 0 ≤ ε := le_trans (w360908 _) hA
      have heq : (fun o => w001849 w696289 E s (some γ, τ') o ≠ w.w293067 P n (τ' • w.w623945 1 (w719592 w696289 v (some γ)) o)) =
          fun o => E (some γ, τ') o ≠ w.w293067 P n (τ' • w696289.V (some γ) o) := rfl
      rw [heq]
      linarith

end w883580.Field.v690086.w998853
