module

public import P.M01166

@[expose] public section

namespace w439130.w250134.v370472

open Polynomial

variable {k A : Type} [CommRing k] [CommRing A] [Algebra k A] {F : w237025 k A}

private theorem w720414 {n : ℕ} {G : A[X]} :
    G ∈ w331577 F n ↔ ∀ j, (j ≤ n → G.coeff j ∈ F.level (n - j)) ∧ (n < j → G.coeff j = 0) :=
  Iff.rfl

private theorem w092459 {m n a b : ℕ} {G H : A[X]} (hG : G ∈ w331577 F m)
    (hH : H ∈ w331577 F n) : G.coeff a * H.coeff b ∈ F.level (m + n - (a + b)) := by
  rw [w720414] at hG hH
  rcases le_or_gt a m with ha | ha
  · rcases le_or_gt b n with hb | hb
    · have h := F.mul_mem ((hG a).1 ha) ((hH b).1 hb)
      rwa [show m - a + (n - b) = m + n - (a + b) by omega] at h
    · simp [(hH b).2 hb]
  · simp [(hG a).2 ha]

private theorem w802165 {m n a b : ℕ} {G H : A[X]} (hG : G ∈ w331577 F m)
    (hH : H ∈ w331577 F n) (h : m + n < a + b) : G.coeff a * H.coeff b = 0 := by
  rw [w720414] at hG hH
  rcases le_or_gt a m with ha | ha
  · simp [(hH b).2 (by omega)]
  · simp [(hG a).2 ha]

theorem w115204 : w536087 := by
  intro k A _ _ _ F
  refine ⟨fun m n hmn G hG => ?_, ?_, fun m n G H hG hH => ?_⟩
  · rw [w720414] at hG ⊢
    refine fun j => ⟨fun hj => ?_, fun hj => (hG j).2 (by omega)⟩
    rcases le_or_gt j m with h | h
    · exact F.mono (by omega) ((hG j).1 h)
    · simp [(hG j).2 h]
  · rw [w720414]
    refine fun j => ⟨fun hj => ?_, fun hj => ?_⟩
    · simpa [Nat.le_zero.mp hj] using F.one_mem
    · simp [coeff_one, hj.ne']
  · rw [w720414]
    refine fun j => ⟨fun hj => ?_, fun hj => ?_⟩
    · rw [coeff_mul]
      refine Submodule.sum_mem _ fun x hx => ?_
      rw [← Finset.HasAntidiagonal.mem_antidiagonal.mp hx]
      exact w092459 hG hH
    · rw [coeff_mul]
      refine Finset.sum_eq_zero fun x hx => w802165 hG hH ?_
      rwa [Finset.HasAntidiagonal.mem_antidiagonal.mp hx]

end w439130.w250134.v370472
