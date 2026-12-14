module

public import P.M22798
import P.M01645
import P.M53389
import P.M68164
import P.M44414

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace w920300.v476373.w031335
open w357961 w357961.w080701 w903466 w883580 w883580.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (w : w883580.Field.v690086.w178017 L)

def w292614 {P : Nat.Primes} {n : ℕ} (σ : ZMod ((P : ℕ) ^ n))
    (E : Fin 2 × (L ≃ₐ[ℚ] L) → w131897 → ZMod ((P : ℕ) ^ n)) : Fin 2 × (L ≃ₐ[ℚ] L) → w131897 → ZMod ((P : ℕ) ^ n) :=
  fun i o => if i.1 = 0 then E i o + σ * E (1, i.2) o else E i o

theorem w657379 {P : Nat.Primes} (hP : P ∈ w.w467740) {n : ℕ} {A : Fin 2 × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0}
    (hA : ∀ i, w849085 n (A i)) (hle : ∀ τ k μ, A (0, τ) k μ ≤ A (1, τ) k μ)
    {ε : ℝ} {E : Fin 2 × (L ≃ₐ[ℚ] L) → w131897 → ZMod ((P : ℕ) ^ n)} {V : Fin 2 → w131897 → 𝓞 L}
    (hE : w.w356504 P n ε E V)
    (σ : ZMod ((P : ℕ) ^ n)) :
    (w381257 Finset.univ fun i => w.v886128.v439092 P n (A i) (w292614 σ E i)) =
      w381257 Finset.univ fun i => w.v886128.v439092 P n (A i) (E i) := by
  classical
  haveI : NeZero ((P : ℕ) ^ n) := ⟨pow_ne_zero _ P.2.ne_zero⟩
  have hU : w369767 fun o i => E i o := by convert hE.1
  by_cases h7 : 7 ≤ (P : ℕ)
  swap
  · simp only [w178017.v439092, dif_neg h7]
  change w.v886128.v896483 P n A (w292614 σ E) = w.v886128.v896483 P n A E
  rw [w178017.w190463 _ P h7, w178017.w190463 _ P h7]
  congr 1
  have w713276 : ∀ τ : L ≃ₐ[ℚ] L, ((0, τ) : Fin 2 × (L ≃ₐ[ℚ] L)) ≠ (1, τ) := fun τ h => by simp at h
  let H : Finset (L ≃ₐ[ℚ] L) → Fin 2 × (L ≃ₐ[ℚ] L) → w131897 → ZMod ((P : ℕ) ^ n) :=
    fun T i o => if i.1 = 0 ∧ i.2 ∈ T then E i o + σ * E (1, i.2) o else E i o
  have step : ∀ (T : Finset (L ≃ₐ[ℚ] L)) (a : L ≃ₐ[ℚ] L), a ∉ T →
      H (insert a T) = w026286 (H T) (0, a) (1, a) σ := by
    intro T a w404379
    funext i o
    rcases i with ⟨k, τ⟩
    fin_cases k
    · by_cases h : τ = a
      · subst h; simp [H, w026286, w404379]
      · simp [H, w026286, Function.update_apply, h]
    · simp [H, w026286, Function.update_apply]
  have key : ∀ T : Finset (L ≃ₐ[ℚ] L), (w369767 fun o i => H T i o) ∧
      Cone.v896483 (w.v886128.sys P h7) n A (fun o i => H T i o) = Cone.v896483 (w.v886128.sys P h7) n A fun o i => E i o := by
    intro T
    induction T using Finset.induction_on with
    | empty =>
      have h0 : H ∅ = E := by funext i o; simp [H]
      rw [h0]
      exact ⟨hU, rfl⟩
    | @insert a T w404379 ih =>
      rw [step T a w404379]
      refine ⟨w883580.w572385.w440379 ih.1 (w713276 a) σ, ?_⟩
      rw [← ih.2]
      have w500537 : ∀ m, ∀ μ ∈ w357961.w560388.v383305 (P : ℕ), A (0, a) (m + ((0 : Fin 2) : ℕ)) μ ≤ A (1, a) m μ :=
        fun m μ _ => by simpa using hle a m μ
      have w800729 := Cone.w682671 (w.v886128.sys P h7) hA (w713276 a) (0 : Fin 2) w500537 1 σ ih.1
      rw [← w800729]
      congr 1
      funext o i
      by_cases hi : i = (0, a)
      · subst hi; simp [w026286]
      · simp [w026286, Function.update_apply, hi]
  have w264725 : w292614 σ E = H Finset.univ := by funext i o; simp [H, w292614]
  rw [w264725]
  exact (key Finset.univ).2

end w920300.v476373.w031335
