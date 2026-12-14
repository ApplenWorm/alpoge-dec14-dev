import P.M63849

noncomputable section
namespace w439130.w660845
open Polynomial
open w439130.D hiding w049288 w943200 w456038 w601201 w556601 w792882 w003172 w075576 w093960 w172429

theorem w049288.w178677 {K : Type} [Field K] {p a N : ℕ} {G b c : K[X][X]} {Δ : K[X]} (h : w049288 p a N G b c Δ) :
    N < Δ.natDegree := by
  obtain ⟨u, v, hR⟩ := h.R
  simpa using hR 1 (one_dvd _) (one_dvd _)

theorem w856438 (p N : ℕ) (hN : N ≠ 0) : 2 * (N * v407895 p N) ≤ 2 * (N * p) + p + 2 * N := by
  have h := Nat.div_mul_le_self (p + 2 * N - 1) (2 * N)
  have e : 2 * (N * v407895 p N) = 2 * (N * p) + (p + 2 * N - 1) / (2 * N) * (2 * N) := by unfold v407895; ring
  omega

def w261675 : Prop := ∀ (K : Type) [Field K] [IsAlgClosed K] (p : ℕ) [Fact p.Prime] [CharP K p] (a N : ℕ)
  (G b c : K[X][X]) (Δ : K[X]), w049288 p a N G b c Δ → 30 * a * N ^ 2 < p →
  ∀ q qs w020806 R R' : K[X][X], v208099 p G b c Δ q qs w020806 R R' → w943200 p a N Δ 0 R R' →
    ∃ q' w939531 w558500 ρ : K[X][X], v208099 p G b c Δ q' w939531 w558500 R R' ∧ w654877 a (D.w601201 p a N : ℕ) q' ∧
      w654877 a ((D.w601201 p a N : ℤ) - (a + 1) * p) w939531 ∧ w654877 a ((D.w601201 p a N : ℤ) - 2 * p) w558500 ∧
      w654877 a (((p * Δ.natDegree : ℕ) : ℤ) + a * ((N : ℤ) - 1)) ρ ∧ G ∣ C (Δ ^ p) * q' - (R + c * ρ) ∧
      G ∣ C (Δ ^ p) * w939531 - derivative G ^ p * ρ ∧ G ∣ C (Δ ^ p) * w558500 - (R' + v409239 G ^ p * ρ)

end w439130.w660845
