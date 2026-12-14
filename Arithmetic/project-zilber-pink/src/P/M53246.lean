module
public import P.M95510
public import P.M92413
import P.M37267

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace w883580.Field.v690086
open w357961 w357961.w080701 w903466 w883580.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]
variable {σ : Type} [Fintype σ] [DecidableEq σ]

section Core
variable {P : Nat.Primes} [Fact (P : ℕ).Prime] {W : w630197 (P : ℕ)} [W.IsDense] {D : v873289 W}
  (w886607 : w357961.w560388.w911996 D) {n : ℕ}

theorem w627890 (w : w178017 L) {A : σ → ℕ → ℝ → ℝ≥0} (hA : ∀ α, w849085 n (A α)) {ϱ : ℝ≥0}
    (w041845 : ∀ α i μ, A α i μ ≤ ϱ) {E : σ → w131897 → ZMod ((P : ℕ) ^ n)} {V : σ → w131897 → 𝓞 L}
    (hV : ∀ α, Loc (V α)) {τ' : ℝ} (w242663 : 0 ≤ τ') (hτ₁ : τ' ≤ 1 / 4) (hE : w.w098394 P n τ' E V) :
    dist (Cone.v896483 w886607 n A fun o α => E α o) (w831599 (fun o α => V α o) (Cone.v896483 w886607 n A fun o α => E α o)) ≤
      4 * ϱ * Fintype.card σ * w001460 (2 * τ') (n * Real.log ((P : ℕ) : ℝ)) :=
  w560535 w886607 hA w041845 hE.1 (Loc.v361912 hV) (f := fun α z => w.w293067 P n (z α)) w242663 hτ₁ fun α => hE.2 α

end Core

theorem w844923 (w : w178017 L) {S G : ℝ} (hS : 100 ≤ S) (hc : w.w809109 ≤ S) (hG : 1 ≤ G)
    (w463900 : Real.log G ≤ S) {N : ℕ} (hN : (N : ℝ) ≤ 2 * S ^ 20) :
    400 * w.w809109 * (N : ℝ) * (S ^ 3 + 1) * Real.log (G ^ 2) ≤ S ^ 30 :=
  by
  have hS0 : 0 < S := by linarith
  have w308160 : 0 ≤ Real.log G := Real.log_nonneg hG
  have hl : Real.log (G ^ 2) ≤ 2 * S := by rw [Real.log_pow]; push_cast; linarith
  have w667311 : 0 ≤ Real.log (G ^ 2) := by rw [Real.log_pow]; positivity
  have h3 : S ^ 3 + 1 ≤ 2 * S ^ 3 := by
    nlinarith [pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1) (show (1:ℝ) ≤ S by linarith) 3]
  have hX : 0 ≤ (N : ℝ) * (S ^ 3 + 1) * Real.log (G ^ 2) := by positivity
  calc 400 * w.w809109 * (N : ℝ) * (S ^ 3 + 1) * Real.log (G ^ 2)
      = 400 * w.w809109 * ((N : ℝ) * (S ^ 3 + 1) * Real.log (G ^ 2)) := by ring
    _ ≤ 400 * S * ((N : ℝ) * (S ^ 3 + 1) * Real.log (G ^ 2)) :=
        mul_le_mul_of_nonneg_right (by linarith) hX
    _ ≤ 400 * S * ((2 * S ^ 20) * (2 * S ^ 3) * (2 * S)) := by gcongr
    _ = 3200 * S ^ 25 := by ring
    _ ≤ S ^ 5 * S ^ 25 := by
        gcongr
        calc (3200 : ℝ) ≤ 100 ^ 5 := by norm_num
          _ ≤ S ^ 5 := by gcongr
    _ = S ^ 30 := by ring

end w883580.Field.v690086
