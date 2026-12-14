module
public import P.M96245

@[expose] public section

noncomputable section

namespace w439130.w611278.w451509

open MvPolynomial

variable {c ι B : Type} [CommRing B]

private theorem w714427 (w : ι → B) (P : MvPolynomial ι ℤ) :
    w809924 c w (rename Sum.inr P) = C (aeval w P) := by
  induction P using MvPolynomial.induction_on with
  | C a => simp [w809924]
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => rw [map_mul, map_mul, hp, rename_X, map_mul]; simp [w809924]

private theorem w294957 (w : ι → B) (a : c) :
    w809924 c w (X (Sum.inl a)) = X a := by
  simp [w809924]

theorem w532767 : w166515 := by
  intro c ι B _ N w hw F
  induction F using MvPolynomial.induction_on with
  | C b =>
    obtain ⟨k, P, hP⟩ := hw b
    refine ⟨k, rename Sum.inr P, ?_⟩
    rw [w714427, ← hP, map_mul, map_pow, map_natCast]
  | add F G hF hG =>
    obtain ⟨k, P, hP⟩ := hF
    obtain ⟨l, Q, hQ⟩ := hG
    refine ⟨k + l, N ^ l * P + N ^ k * Q, ?_⟩
    rw [map_add, map_mul, map_mul, map_pow, map_pow, map_natCast, ← hP, ← hQ]
    ring
  | mul_X F a hF =>
    obtain ⟨k, P, hP⟩ := hF
    refine ⟨k, P * X (Sum.inl a), ?_⟩
    rw [map_mul, w294957, ← hP, mul_assoc]

end w439130.w611278.w451509
