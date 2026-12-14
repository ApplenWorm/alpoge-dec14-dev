module
public import P.M49231

@[expose] public section

namespace w387988.w007212

open w387988.w304991 Filter

private lemma w922171 (w577631 : w472527) (f : ℕ → ℤ → ℤ → ℕ) (p : Nat.Primes)
    (h2 : (p : ℕ) ≠ 2) (h3 : (p : ℕ) ≠ 3) : 1 ≤ w009727 f p := by
  have h5 : 5 ≤ (p : ℕ) := p.2.five_le_of_ne_two_of_ne_three h2 h3
  rw [w009727, ite_eq_right (by omega)]
  exact (w577631 p h5).2.2

private lemma w237439 (w577631 : w472527) (w947722 : w961518)
    (f : ℕ → ℤ → ℤ → ℕ) (two three : Nat.Primes) (h2 : (two : ℕ) = 2) (h3 : (three : ℕ) = 3)
    (s : Finset Nat.Primes) (hs : {two, three} ⊆ s) :
    w463206 f 2 * w463206 f 3 ≤ ∏ p ∈ s, w009727 f p := by
  have w220781 : 1 ≤ ∏ p ∈ s \ {two, three}, w009727 f p := by
    refine Finset.one_le_prod₀ fun p hp => ?_
    simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, not_or] at hp
    exact w922171 w577631 f p (fun h => hp.2.1 (Subtype.ext (h.trans h2.symm)))
      (fun h => hp.2.2 (Subtype.ext (h.trans h3.symm)))
  have w713276 : two ≠ three := ne_of_apply_ne (fun p : Nat.Primes => (p : ℕ)) (by omega)
  rw [← Finset.prod_sdiff hs, Finset.prod_pair w713276, h2, h3, w009727, w009727,
    ite_eq_left (by norm_num), ite_eq_left (by norm_num)]
  have w503105 := (w947722 f 2 (Or.inl rfl)).2.1
  have w466624 := (w947722 f 3 (Or.inr rfl)).2.1
  exact le_mul_of_one_le_left (mul_pos w503105 w466624).le w220781

theorem w232830 : w857398 := by
  intro w254330 w577631 w947722 w512655 f hf
  obtain ⟨hmul, -⟩ := w254330 f hf
  refine ⟨hmul, mul_pos ?_ ?_⟩
  · exact add_pos (w512655 1 (Or.inl rfl)).2.1 (w512655 (-1) (Or.inr rfl)).2.1
  · have w503105 := (w947722 f 2 (Or.inl rfl)).2.1
    have w466624 := (w947722 f 3 (Or.inr rfl)).2.1
    exact (mul_pos w503105 w466624).trans_le <| ge_of_tendsto hmul.hasProd <|
      (eventually_ge_atTop _).mono <|
        w237439 w577631 w947722 f ⟨2, Nat.prime_two⟩ ⟨3, Nat.prime_three⟩ rfl rfl

end w387988.w007212
