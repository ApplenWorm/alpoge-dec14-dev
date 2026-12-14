module
public import P.M58766

@[expose] public section

namespace w387988.w007212

open WeierstrassCurve

private lemma w682336 {R : Type*} [CommRing R] {q d a b : R} (hq : q ∣ d)
    (h : Ideal.Quotient.mk (Ideal.span {d}) a = Ideal.Quotient.mk (Ideal.span {d}) b) :
    q ∣ a ↔ q ∣ b := by
  have hab : q ∣ a - b := hq.trans (Ideal.mem_span_singleton.mp (Ideal.Quotient.eq.mp h))
  exact ⟨fun ha => by simpa using dvd_sub ha hab, fun hb => by simpa using dvd_add hb hab⟩

private lemma w943073 {p : ℕ} [Fact p.Prime] {x y : ℤ_[p]} (hx : x ≠ 0)
    (hy : y ≠ 0) (h : x.valuation = y.valuation) (j : ℕ) :
    (p : ℤ_[p]) ^ j ∣ x ↔ (p : ℤ_[p]) ^ j ∣ y := by
  rw [← Ideal.mem_span_singleton, ← Ideal.mem_span_singleton,
    PadicInt.mem_span_pow_iff_le_valuation x hx, PadicInt.mem_span_pow_iff_le_valuation y hy, h]

theorem w831728 : w599256 := by
  intro p _ W W' κ T hT w254445 h₁ h₂ h₃ h₄ h₆ w870431 w573381 hΔ hW
  set f := Ideal.Quotient.mk (Ideal.span {(p : ℤ_[p]) ^ T})
  have w350645 : f W'.a₄ = f W.a₄ := Ideal.Quotient.eq.mpr (Ideal.mem_span_singleton.mpr h₄)
  have w720244 : f W'.a₆ = f W.a₆ := Ideal.Quotient.eq.mpr (Ideal.mem_span_singleton.mpr h₆)
  have w428092 : W'.map f = W.map f := by
    ext <;> simp [h₁, h₂, h₃, w350645, w720244]
  have hb₂ : W'.b₂ = W.b₂ := by simp [b₂, h₁, h₂]
  have w788767 : f W'.b₆ = f W.b₆ := by simpa using congrArg b₆ w428092
  have w960011 : f W'.b₈ = f W.b₈ := by simpa using congrArg b₈ w428092
  have hc₄ : f W'.c₄ = f W.c₄ := by simpa using congrArg c₄ w428092
  have hdisc : f (w416330 W') = f (w416330 W) := by
    simp only [w416330, map_sub, map_add, map_mul, map_pow, map_ofNat, h₂, w350645, w720244]
  have w540136 : f (W'.a₄ ^ 2 - 4 * W.a₂ * W'.a₆) = f (W.a₄ ^ 2 - 4 * W.a₂ * W.a₆) := by
    simp only [map_sub, map_mul, map_pow, map_ofNat, w350645, w720244]
  have tr := fun {a b : ℤ_[p]} (h : f a = f b) {q : ℤ_[p]} (hq : q ∣ (p : ℤ_[p]) ^ T) =>
    w682336 hq h
  have w827809 := w943073 w870431 hΔ w573381
  cases κ
  case w401001 n =>
    have hn := w254445 n rfl
    cases n <;>
      simp (disch := first | exact pow_dvd_pow _ (by omega) | exact dvd_pow_self _ (by omega))
        only [w727919, w213565, w195938, w022120, h₁, h₂, h₃,
          tr w350645, tr w720244, tr w788767, tr w540136, tr hdisc] at hW ⊢ <;>
      exact hW
  all_goals
    simp (disch := first | exact pow_dvd_pow _ (by omega) | exact dvd_pow_self _ (by omega))
      only [w727919, w233671, w022120, h₁, h₂, h₃, hb₂, w827809,
        tr w350645, tr w720244, tr w788767, tr w960011, tr hc₄] at hW ⊢
    exact hW

end w387988.w007212
