import P.M00037

open MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w439130.w906888.v602443.Box
open w357961 w357961.w075803 w903466 NumberField v896959 w439130.w906888 w439130.w906888.w682013

namespace w779614

def w270557 (A : v166225) (P : A.w682678) (y z : A.M.F) : ℝ :=
  ∫ p, |p.1 - p.2| ∂w560912.w663959 (A.w420401 P (y ⊞₂ z)) (A.w420401 P y ⊞₂ A.w420401 P z)

theorem w474362 (A : v166225) (P : A.w682678) {y z : A.M.F} {R : ℕ} (hy : w904492.w327685 y R) (hz : w904492.w327685 z R) :
    dist (A.w420401 P (y ⊞₂ z)) (A.w420401 P y ⊞₂ A.w420401 P z) ^ 2 ≤ 4 * R * w270557 A P y z ∧
      w530770 (A.w420401 P y) (A.w420401 P z) - w530770 y z ≤ 2 * R * w270557 A P y z := by
  have my : w510657 y 1 R := w438137.2 hy
  have w646542 : w510657 z 1 R := w438137.2 hz
  have w314414 : w510657 (y ⊞₂ z) 1 ((R + R : ℕ) : ℝ) := by
    rw [Nat.cast_add]; exact my.box one_pos w646542
  have m₁ : w510657 (A.w420401 P (y ⊞₂ z)) 1 ((R + R : ℕ) : ℝ) :=
    w438137.2 (A.w267651 P (w438137.1 w314414))
  have m₂ : w510657 (A.w420401 P y ⊞₂ A.w420401 P z) 1 ((R : ℝ) + R) :=
    (w438137.2 (A.w267651 P hy)).box one_pos (w438137.2 (A.w267651 P hz))
  rw [Nat.cast_add] at m₁
  obtain ⟨h₁, h₂⟩ := w560912.w542077 m₁.w694196 m₂.w694196
  rw [w909958, A.w466093 P, A.w466093 P, A.w466093 P, w909958] at h₂
  unfold w270557
  constructor <;> linarith

end w779614

open w779614 in
theorem w709431 (l1 : w442791) : w779614 := by
  intro A y z R _ w971534 w001209 hy hz
  have w032401 := fun (P : Nat.Primes) (s : Finset (A.v129527 →+* v608917 P)) => l1 A y z R P s w971534 w001209 hy hz
  have hR : (0 : ℝ) ≤ R := Nat.cast_nonneg R
  refine ⟨⟨fun P => sq_nonneg _, fun P s => ?_⟩, ⟨fun P => sub_nonneg.2 (A.w191662 P y z), fun P s => ?_⟩⟩
  · calc ∑ τ ∈ s, dist (A.w420401 ⟨P, τ⟩ (y ⊞₂ z)) (A.w420401 ⟨P, τ⟩ y ⊞₂ A.w420401 ⟨P, τ⟩ z) ^ 2
        ≤ ∑ τ ∈ s, 4 * R * w270557 A ⟨P, τ⟩ y z := Finset.sum_le_sum fun τ _ => (w474362 A ⟨P, τ⟩ hy hz).1
      _ = 4 * R * ∑ τ ∈ s, w270557 A ⟨P, τ⟩ y z := (Finset.mul_sum _ _ _).symm
      _ ≤ 4 * R * (A.dim * (2 * A.B.v345744 P y z)) := mul_le_mul_of_nonneg_left (w032401 P s) (by positivity)
      _ = A.dim * (8 * R * A.B.v345744 P y z) := by ring
  · calc ∑ τ ∈ s, (w530770 (A.w420401 ⟨P, τ⟩ y) (A.w420401 ⟨P, τ⟩ z) - w530770 y z)
        ≤ ∑ τ ∈ s, 2 * R * w270557 A ⟨P, τ⟩ y z := Finset.sum_le_sum fun τ _ => (w474362 A ⟨P, τ⟩ hy hz).2
      _ = 2 * R * ∑ τ ∈ s, w270557 A ⟨P, τ⟩ y z := (Finset.mul_sum _ _ _).symm
      _ ≤ 2 * R * (A.dim * (2 * A.B.v345744 P y z)) := mul_le_mul_of_nonneg_left (w032401 P s) (by positivity)
      _ = A.dim * (4 * R * A.B.v345744 P y z) := by ring

end w439130.w906888.v602443.Box
