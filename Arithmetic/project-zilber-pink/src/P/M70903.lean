import P.M62577

noncomputable section
namespace w439130.v262029.v819083.w623282
open w439130.V.v817492
open w439130.v262029.w988133.v645707.w842788 (w830282 w397981)

namespace w692921

theorem w765762 (M g : ℕ) : 1 ≤ v734797.w429958 M g := by
  unfold v734797.w429958
  exact Nat.one_le_pow _ _ (by omega)

theorem w765065 (P E w265480 H e₀ S : ℝ) (hP : 1 ≤ P) (hE : 1 ≤ E) (hH : 1 ≤ H) (he₀ : 0 ≤ e₀)
    (hS : 0 ≤ S) (w903318 : S ≤ w265480 * (w265480 * H)) :
    0 ≤ P * (E * (1 + S) + e₀) ∧ P * (E * (1 + S) + e₀) ≤ P * E * (1 + w265480 ^ 2) * (H + e₀) := by
  have w647901 : 1 ≤ P * E := one_le_mul_of_one_le_of_one_le hP hE
  have hS' : 1 + S ≤ (1 + w265480 ^ 2) * H := by nlinarith
  have w688451 : 1 ≤ 1 + w265480 ^ 2 := by nlinarith
  refine ⟨by positivity, ?_⟩
  have h1 : P * E * (1 + S) ≤ P * E * ((1 + w265480 ^ 2) * H) :=
    mul_le_mul_of_nonneg_left hS' (by linarith)
  have h2 : P * e₀ ≤ P * E * (1 + w265480 ^ 2) * e₀ := by
    have : P ≤ P * E * (1 + w265480 ^ 2) := by nlinarith
    exact mul_le_mul_of_nonneg_right this he₀
  nlinarith

end w692921

open w692921 in
theorem w149547 : w692921 := by
  intro a G G' h g m r s H e₀ S hs ha hH he₀ hS w903318
  have hK : G g * (1 + (w067994 G g m r s + 2) ^ 6 *
      v734797.w429958 (G (G (G g))) (G (G (G g))) ^ 3 * (1 + G g ^ 2)) ≤ 2 ^ G' g :=
    w830282 h g m r s hs ha
  have w944894 := w765762 (G (G (G g))) (G (G (G g)))
  have w048693 : (1000 : ℝ) ≤ G g := by exact_mod_cast w397981 h.1 g
  set N := w067994 G g m r s
  set w459056 := v734797.w429958 (G (G (G g))) (G (G (G g)))
  set K : ℕ := (N + 2) ^ 6 * w459056 ^ 3 * (1 + G g ^ 2) with w347109
  have hKr : (G g : ℝ) * (1 + K) ≤ ((2 ^ G' g : ℕ) : ℝ) := by exact_mod_cast hK
  have hT : w057446 G g m r s S e₀ = ((N : ℝ) + 2) ^ 6 * ((w459056 : ℝ) ^ 3 * (1 + S) + e₀) := rfl
  obtain ⟨w404670, hTK⟩ := w765065 (((N : ℝ) + 2) ^ 6) ((w459056 : ℝ) ^ 3) (G g) H e₀ S
    (one_le_pow₀ (by linarith [(Nat.cast_nonneg N : (0 : ℝ) ≤ N)]))
    (one_le_pow₀ (by exact_mod_cast w944894)) hH he₀ hS w903318
  have w430520 : ((N : ℝ) + 2) ^ 6 * (w459056 : ℝ) ^ 3 * (1 + (G g : ℝ) ^ 2) = K := by rw [w347109]; push_cast; ring
  rw [w430520, ← hT] at hTK
  rw [← hT] at w404670
  have hK0 : (0 : ℝ) ≤ K := Nat.cast_nonneg _
  have w528251 : 0 ≤ H + e₀ := by linarith
  have hB : (G g : ℝ) * (1 + K) * (H + e₀) ≤ ((2 ^ G' g : ℕ) : ℝ) * (H + e₀) :=
    mul_le_mul_of_nonneg_right hKr w528251
  refine ⟨?_, ?_, ?_⟩
  · have : (K : ℝ) * (H + e₀) ≤ G g * (1 + K) * (H + e₀) :=
      mul_le_mul_of_nonneg_right (by nlinarith) w528251
    linarith
  · rw [abs_of_nonneg w404670]
    calc (G g : ℝ) * (H + w057446 G g m r s S e₀) ≤ G g * (H + K * (H + e₀)) := by gcongr
      _ ≤ G g * (1 + K) * (H + e₀) := by nlinarith
      _ ≤ _ := hB
  · have : (G g : ℝ) * H ≤ G g * (1 + K) * (H + e₀) := by nlinarith
    linarith

end w439130.v262029.v819083.w623282
