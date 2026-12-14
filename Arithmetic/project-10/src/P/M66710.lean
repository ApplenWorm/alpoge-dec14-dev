module
public import P.M60503

@[expose] public section

namespace w387988

open w387988.w007212 WeierstrassCurve

private lemma w436048 (x : ℤ_[2]) : Even x ∨ Odd x := by
  have h := PadicInt.sub_zmodRepr_mem x
  rw [PadicInt.maximalIdeal_eq_span_p, Ideal.mem_span_singleton] at h
  obtain ⟨k, hk⟩ := h
  have hlt : x.zmodRepr < 2 := PadicInt.zmodRepr_lt_p x
  interval_cases x.zmodRepr
  · exact Or.inl ⟨k, by push_cast at hk; linear_combination hk⟩
  · exact Or.inr ⟨k, by push_cast at hk; linear_combination hk⟩

private lemma w007829 {x : ℤ_[2]} (hx : Odd x) : ¬ (2 : ℤ_[2]) ∣ x := by
  obtain ⟨k, rfl⟩ := hx
  intro h
  have hp : Prime (2 : ℤ_[2]) := by simpa using PadicInt.prime_p (p := 2)
  exact hp.not_isUnit (isUnit_of_dvd_one ((dvd_add_right (dvd_mul_right 2 k)).1 h))

private lemma w248492 (k : ℕ) (x : ℤ_[2]) :
    (2 : ℤ_[2]) ^ (k + 1) ∣ 2 ^ k * x ↔ 2 ∣ x := by
  rw [pow_succ, mul_dvd_mul_iff_left (pow_ne_zero k two_ne_zero)]

private lemma w965403 {x u : ℤ_[2]} {e : ℕ} (he : e < 5) (hu : Odd u)
    (hx : x = 2 ^ e * u) : ¬ (2 : ℤ_[2]) ^ 5 ∣ x := fun h ↦
  w007829 hu ((w248492 e u).1 (hx ▸ (pow_dvd_pow 2 he).trans h))

private lemma w753385 (i : ℕ) {α β T Z w : ℤ_[2]} (hβ : Odd β) (hw : Odd w)
    (hrel : w = (α ^ 2 + 2 * β) * Z - T ^ 2) :
    ¬ (2 : ℤ_[2]) ^ 5 ∣ -(α ^ 2 + 2 * β) ^ 2 * w - 32 * 2 ^ i * T ^ 3 -
      108 * (2 ^ i) ^ 2 * Z ^ 2 + 36 * (α ^ 2 + 2 * β) * 2 ^ i * T * Z := by
  rcases w436048 α with ⟨a, rfl⟩ | hα
  swap
  · have hu : Odd (-((α ^ 2 + 2 * β) ^ 2 * w) + 2 * (-16 * 2 ^ i * T ^ 3 -
        54 * (2 ^ i) ^ 2 * Z ^ 2 + 18 * (α ^ 2 + 2 * β) * 2 ^ i * T * Z)) :=
      ((hα.pow.add_even (even_two_mul β)).pow.mul hw).neg.add_even (even_two_mul _)
    exact w965403 (e := 0) (by norm_num) hu (by ring)
  have hB : Odd (2 * a ^ 2 + β) := (even_two_mul _).add_odd hβ
  rcases i with _ | i
  · rcases w436048 T with ⟨t, rfl⟩ | ⟨t, rfl⟩
    · exact (w007829 hw ⟨(2 * a ^ 2 + β) * Z - 2 * t ^ 2, by rw [hrel]; ring⟩).elim
    rcases w436048 Z with ⟨z, rfl⟩ | ⟨z, rfl⟩
    · have hu : Odd (-((2 * a ^ 2 + β) ^ 2 * w) + 2 * (-4 * (2 * t + 1) ^ 3 - 54 * z ^ 2 +
          18 * (2 * a ^ 2 + β) * (2 * t + 1) * z)) :=
        (hB.pow.mul hw).neg.add_even (even_two_mul _)
      exact w965403 (e := 2) (by norm_num) hu (by ring)
    · obtain ⟨b, hb⟩ := hB
      obtain rfl : β = 2 * b + 1 - 2 * a ^ 2 := by linear_combination hb
      subst hrel
      refine w965403 (e := 3) (by norm_num) (odd_two_mul_add_one
        (-8 * b ^ 3 * z - 4 * b ^ 3 + 4 * b ^ 2 * t ^ 2 + 4 * b ^ 2 * t - 12 * b ^ 2 * z -
          5 * b ^ 2 + 4 * b * t ^ 2 + 36 * b * t * z + 22 * b * t + 12 * b * z + 7 * b -
          16 * t ^ 3 - 23 * t ^ 2 + 18 * t * z - 2 * t - 27 * z ^ 2 - 19 * z - 5)) ?_
      ring
  · have hu : Odd (-((2 * a ^ 2 + β) ^ 2 * w) + 2 * (-8 * 2 ^ i * T ^ 3 -
        54 * (2 ^ i) ^ 2 * Z ^ 2 + 18 * (2 * a ^ 2 + β) * 2 ^ i * T * Z)) :=
      (hB.pow.mul hw).neg.add_even (even_two_mul _)
    exact w965403 (e := 2) (by norm_num) hu (by ring)

theorem w214110 : w369584 := by
  intro w376869 n hn hn1 W hW hΔ
  obtain ⟨i, rfl⟩ : ∃ i, n = 2 * i + 2 := by
    obtain ⟨r, rfl⟩ := hn
    exact ⟨r - 1, by omega⟩
  obtain ⟨hst, w132038⟩ := hW
  obtain ⟨⟨w, w052579⟩, hw⟩ := w376869 2 W _ hn1 hst w132038
  obtain ⟨⟨⟨α, h1⟩, ⟨β, h2⟩, ⟨γ, h3⟩, ⟨δ, h4⟩, ⟨ε, w911673⟩⟩, h2'⟩ := hst
  rw [show (2 * i + 2 + 4) / 2 = i + 3 by omega] at h3
  rw [show (2 * i + 2 + 5) / 2 = i + 3 by omega] at h4
  simp only [Nat.cast_ofNat, pow_one] at h1 h2 h2' h3 h4 w911673 w052579 hw hΔ
  have hβ : Odd β := by
    refine (w436048 β).resolve_left fun h ↦ h2' ?_
    rw [h2, pow_two]
    exact mul_dvd_mul_left 2 (even_iff_two_dvd.1 h)
  have hw' : Odd w := by
    refine (w436048 w).resolve_left fun h ↦ hw ?_
    rw [w052579, show 2 * i + 2 + 5 = 2 * i + 2 + 4 + 1 by omega, w248492]
    exact even_iff_two_dvd.1 h
  have hrel : w = (α ^ 2 + 2 * β) * (γ ^ 2 + 2 * ε) - (δ + α * γ) ^ 2 := by
    have h := W.b_relation
    rw [w052579] at h
    simp only [b₂, b₄, b₆, h1, h2, h3, h4, w911673] at h
    have h' : (2 : ℤ_[2]) ^ (2 * i + 8) *
        (w - ((α ^ 2 + 2 * β) * (γ ^ 2 + 2 * ε) - (δ + α * γ) ^ 2)) = 0 := by
      linear_combination h
    linear_combination (mul_eq_zero.1 h').resolve_left (pow_ne_zero _ two_ne_zero)
  rw [show 2 * i + 2 + 13 = 2 * i + 10 + 5 by omega, pow_add] at hΔ
  refine w753385 i hβ hw' hrel
    ((mul_dvd_mul_iff_left (pow_ne_zero (2 * i + 10) two_ne_zero)).1 ?_)
  convert hΔ using 1
  rw [Δ, w052579]
  simp only [b₂, b₄, b₆, h1, h2, h3, h4, w911673]
  ring

end w387988
