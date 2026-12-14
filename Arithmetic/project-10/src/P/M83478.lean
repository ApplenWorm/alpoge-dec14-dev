module

public import P.M60503

@[expose] public section

namespace w387988

open w387988.w007212 WeierstrassCurve

private def w187852 : WeierstrassCurve ℤ := ⟨0, -1, 1, -10, -20⟩

private lemma w732369 : w187852.Δ = -161051 := by
  simp [w187852, Δ, b₂, b₄, b₆, b₈]

private lemma w192178 : w187852.c₄ = 496 := by
  simp [w187852, c₄, b₂, b₄]

private lemma w321836 :
    w187852.baseChange ℚ = ⟨0, -1, 1, -10, -20⟩ := by
  ext <;> simp [w187852]

private lemma w462187 {p : ℕ} [Fact p.Prime] {x : ℤ_[p]} {n : ℕ}
    (h : (p : ℤ_[p]) ^ n ∣ x) (h' : ¬ (p : ℤ_[p]) ^ (n + 1) ∣ x) : x.valuation = n := by
  have hx : x ≠ 0 := by rintro rfl; exact h' (dvd_zero _)
  have h₁ := (PadicInt.mem_span_pow_iff_le_valuation x hx n).1 (Ideal.mem_span_singleton.2 h)
  have h₂ := mt (PadicInt.mem_span_pow_iff_le_valuation x hx (n + 1)).2
    (by rwa [Ideal.mem_span_singleton])
  omega

private lemma w309618 (w247560 : w630337) (p : ℕ) [Fact p.Prime] (n : ℕ)
    (hn : (p : ℤ) ^ n ∣ -161051) (hn' : ¬ (p : ℤ) ^ (n + 1) ∣ -161051)
    (hc : n = 0 ∨ ¬ (p : ℤ) ∣ 496) :
    w171622 ((w187852.baseChange ℚ).baseChange ℚ_[p]) + max n 1 = n + 1 := by
  have hΔ : (w187852.baseChange ℤ_[p]).Δ = ((-161051 : ℤ) : ℤ_[p]) := by
    simp [baseChange, map_Δ, w732369]
  have hc₄ : (w187852.baseChange ℤ_[p]).c₄ = ((496 : ℤ) : ℤ_[p]) := by
    simp [baseChange, map_c₄, w192178]
  have hdvd : (p : ℤ_[p]) ^ n ∣ (w187852.baseChange ℤ_[p]).Δ := by
    rwa [hΔ, PadicInt.pow_p_dvd_int_iff]
  have w392499 : ¬ (p : ℤ_[p]) ^ (n + 1) ∣ (w187852.baseChange ℤ_[p]).Δ := by
    rwa [hΔ, PadicInt.pow_p_dvd_int_iff]
  have w365541 : w727919 (w187852.baseChange ℤ_[p]) (.w316087 n) := by
    refine ⟨hdvd, w392499, hc.imp_right fun h => ?_⟩
    rwa [hc₄, ← pow_one (p : ℤ_[p]), PadicInt.pow_p_dvd_int_iff, pow_one]
  have w121828 : w990196 (w187852.baseChange ℤ_[p])
      ((w187852.baseChange ℚ).baseChange ℚ_[p]) := by
    refine ⟨1, ?_⟩
    ext <;> simp [w187852] <;> norm_cast
  have hE : ((w187852.baseChange ℚ).baseChange ℚ_[p]).Δ ≠ 0 := by
    simp [baseChange, map_Δ, w732369]
  simpa [w594332.w514445, w462187 hdvd w392499] using
    w247560 p _ hE _ _ w121828 w365541

theorem w624069 : w343487 := by
  intro w247560
  rw [w612590, ← w321836, w007212.v579723,
    finprod_eq_single _ ⟨11, by norm_num⟩]
  · have : Fact (Nat.Prime 11) := ⟨by norm_num⟩
    have h := w309618 w247560 11 5 (by norm_num) (by norm_num)
      (Or.inr (by norm_num))
    simp only at h ⊢
    rw [show w171622 ((w187852.baseChange ℚ).baseChange ℚ_[11]) = 1 by omega,
      pow_one]
  · intro q hq
    have : Fact (q : ℕ).Prime := ⟨q.2⟩
    have hq' : (q : ℕ) ≠ 11 := fun h => hq (Subtype.ext h)
    have w392499 : ¬ ((q : ℕ) : ℤ) ∣ -161051 := by
      rw [Int.dvd_neg, show (161051 : ℤ) = ((11 ^ 5 : ℕ) : ℤ) by norm_num,
        Int.natCast_dvd_natCast]
      exact fun h => hq' ((Nat.prime_dvd_prime_iff_eq q.2 (by norm_num)).1 (q.2.dvd_of_dvd_pow h))
    have h := w309618 w247560 q 0 (by simp) (by simpa using w392499) (Or.inl rfl)
    rw [show w171622 ((w187852.baseChange ℚ).baseChange ℚ_[q]) = 0 by omega,
      pow_zero]

end w387988
