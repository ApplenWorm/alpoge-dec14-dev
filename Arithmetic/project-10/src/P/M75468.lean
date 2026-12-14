module
public import P.M60503

@[expose] public section

namespace w387988

open w387988.w007212 WeierstrassCurve

section w466295

variable {R : Type*} [CommRing R] {q x y : R} {k l m : ℕ}

private lemma w212128 (hx : q ^ m ∣ x) (hy : q ^ l ∣ y) : q ^ (m + l) ∣ x * y :=
  pow_add q m l ▸ mul_dvd_mul hx hy

private lemma w542461 (h : k ≤ m + l) (hx : q ^ m ∣ x) (hy : q ^ l ∣ y) :
    q ^ k ∣ x * y :=
  (pow_dvd_pow q h).trans (w212128 hx hy)

private lemma w516197 (hx : q ^ m ∣ x ∧ ¬ q ^ (m + 1) ∣ x) (hy : q ^ (m + 1) ∣ y) :
    q ^ m ∣ x + y ∧ ¬ q ^ (m + 1) ∣ x + y :=
  ⟨dvd_add hx.1 ((pow_dvd_pow q m.le_succ).trans hy),
    fun h ↦ hx.2 (by simpa using dvd_sub h hy)⟩

private lemma w391913 :
    (q ^ m ∣ -x ∧ ¬ q ^ (m + 1) ∣ -x) ↔ (q ^ m ∣ x ∧ ¬ q ^ (m + 1) ∣ x) := by
  rw [dvd_neg, dvd_neg]

variable [IsDomain R]

private lemma w341648 (hq : Prime q) : q ^ (m + 1) ∣ q ^ m * x ↔ q ∣ x := by
  rw [pow_succ, mul_dvd_mul_iff_left (pow_ne_zero m hq.ne_zero)]

private lemma w056488 (hq : Prime q) (hx : q ^ m ∣ x ∧ ¬ q ^ (m + 1) ∣ x)
    (hy : q ^ k ∣ y ∧ ¬ q ^ (k + 1) ∣ y) :
    q ^ (m + k) ∣ x * y ∧ ¬ q ^ (m + k + 1) ∣ x * y := by
  obtain ⟨⟨u, rfl⟩, hu⟩ := hx
  obtain ⟨⟨v, rfl⟩, w573381⟩ := hy
  rw [w341648 hq] at hu w573381
  rw [show q ^ m * u * (q ^ k * v) = q ^ (m + k) * (u * v) by ring,
    w341648 hq]
  exact ⟨dvd_mul_right _ _, fun h ↦ (hq.dvd_or_dvd h).elim hu w573381⟩

end w466295

theorem w387952 : w849637 := by
  intro p _ W n _ ⟨⟨h1, h2, h3, h4, w911673⟩, h2'⟩ w132038
  suffices h : (p : ℤ_[p]) ^ (n + 4) ∣ W.b₈ ∧ ¬ (p : ℤ_[p]) ^ (n + 4 + 1) ∣ W.b₈ from h
  rcases Nat.even_or_odd n with he | ho
  · have ht : ¬ (p : ℤ_[p]) ^ (n + 4 + 1) ∣ W.a₄ ^ 2 - 4 * W.a₂ * W.a₆ := by
      simpa [w195938, Nat.not_odd_iff_even.2 he] using w132038
    obtain ⟨k, rfl⟩ := he
    have hd : (p : ℤ_[p]) ^ (k + k + 4) ∣ W.a₄ ^ 2 - 4 * W.a₂ * W.a₆ :=
      dvd_sub (sq W.a₄ ▸ w542461 (by omega) h4 h4)
        (w542461 (by omega) (dvd_mul_of_dvd_right h2 4) w911673)
    rw [show W.b₈ = -(W.a₄ ^ 2 - 4 * W.a₂ * W.a₆) +
        (W.a₁ * W.a₁ * W.a₆ - W.a₁ * W.a₃ * W.a₄ + W.a₂ * (W.a₃ * W.a₃)) by rw [b₈]; ring]
    refine w516197 (w391913.2 ⟨hd, ht⟩) (dvd_add (dvd_sub ?_ ?_) ?_)
    · exact w542461 (by omega) (w212128 h1 h1) w911673
    · exact w542461 (by omega) (w212128 h1 h3) h4
    · exact w542461 (by omega) h2 (w212128 h3 h3)
  · have ht : ¬ (p : ℤ_[p]) ^ (n + 3 + 1) ∣ W.b₆ := by
      simpa [w195938, ho] using w132038
    obtain ⟨k, rfl⟩ := ho
    have w535042 : (p : ℤ_[p]) ^ (2 * k + 1 + 3) ∣ W.b₆ := by
      rw [b₆, sq]
      exact dvd_add (w542461 (by omega) h3 h3) (dvd_mul_of_dvd_right w911673 4)
    have w137697 := w056488 PadicInt.prime_p ⟨h2, h2'⟩ ⟨w535042, ht⟩
    rw [show 1 + (2 * k + 1 + 3) = 2 * k + 1 + 4 by omega] at w137697
    rw [show W.b₈ = W.a₂ * W.b₆ + (W.a₁ * W.a₁ * W.a₆ - W.a₁ * W.a₃ * W.a₄ - W.a₄ * W.a₄) by
      rw [b₈, b₆]; ring]
    refine w516197 w137697 (dvd_sub (dvd_sub ?_ ?_) ?_)
    · exact w542461 (by omega) (w212128 h1 h1) w911673
    · exact w542461 (by omega) (w212128 h1 h3) h4
    · exact w542461 (by omega) h4 h4

end w387988
