module

public import P.M61491
public import P.M31838

@[expose] public section

namespace w387988.w623502

open NumberField Module Real w351061 w387988.w113691 w387988.w295499

private lemma w151847 {K : Type} [Field K] [NumberField K] {σ : K ≃ₐ[ℚ] K}
    {S : Set K} {B M : ℕ} (hB : B < M) (hS : w895957 σ S B) {e : Fin M → K}
    (he : Function.Injective e) (w944894 : ∀ i, e i ∈ S) : ∃ i, ∀ q : ℚ, e i ≠ q := by
  by_contra! h
  have hmaps : Set.MapsTo e Set.univ
      {z ∈ S | 0 * z * σ z + 1 * z + (-1) * σ z + 0 = 0} := by
    intro i _
    obtain ⟨q, hq⟩ := h i
    refine ⟨w944894 i, ?_⟩
    rw [hq, map_ratCast]
    ring
  have hle := (Set.encard_le_encard_of_injOn hmaps he.injOn).trans
    (hS 0 1 (-1) 0 (by simp))
  simp only [Set.encard_univ, ENat.card_eq_coe_fintype_card, Fintype.card_fin,
    Nat.cast_le] at hle
  omega

private lemma w979947 {h J M T r r' D : ℝ} (hh : 0 ≤ h) (w513829 : 1 ≤ J) (hr : r ≤ M * J)
    (hr' : r' ≤ M * J) (hD : D ≤ 10 * J) (hM : 0 ≤ M) (hT : 136 * (2 * M + 10) ≤ T) :
    1 / T * (h + r + r' + D) ≤ (h + J) / 136 := by
  have w404670 : 0 < T := by linarith
  rw [one_div_mul_eq_div, div_le_div_iff₀ w404670 (by norm_num)]
  nlinarith

private lemma w951597 {m h J s : ℝ} (hm : 10200 ≤ m) (hh : 0 ≤ h) (w513829 : 0 ≤ J)
    (hs : s ≤ 12 * (2 * m) * (h + J) + (4 * (2 * m) + 1) + h) :
    3 * s / m ^ 2 ≤ (h + J) / 136 + 1 := by
  rw [div_le_iff₀ (by positivity)]
  nlinarith [mul_nonneg (sub_nonneg.2 hm) (add_nonneg hh w513829)]

theorem w237727 : w046979 := by
  intro w694745 w585416 w850081 w099030 B m t R C hB hm w826143 w681546 K _ _ σ S e J hK hS w794032 he w944894
    w513829 w039821
  obtain ⟨P, hP0, hPdeg, hPe, w840623⟩ :=
    w694745 (2 * m) (m ^ 2) (by nlinarith) K σ e J hK (by linarith) w039821
  refine ⟨P, hP0, hPdeg, ?_⟩
  by_contra hX
  rw [not_le] at hX
  have w681963 : w757361 (σ ∘ e) := ⟨σ.injective.comp he.1, fun a => by simpa using he.2 a⟩
  obtain ⟨x, ⟨hxS, hPx, hx⟩, hxe, w647923⟩ := w681546 K e (σ ∘ e) _ hK he w681963 hX
  refine hx ⟨hxe, ?_⟩
  obtain ⟨i, hi⟩ := w151847 hB w794032 he.1 w944894
  have w432456 : w616154 e ≤ ((m ^ 2 : ℕ) : ℝ) * J := by
    calc w616154 e ≤ ∑ _a : Fin (m ^ 2), J := Finset.sum_le_sum fun a _ => w039821 a
      _ = ((m ^ 2 : ℕ) : ℝ) * J := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have w833937 : w616154 (σ ∘ e) ≤ ((m ^ 2 : ℕ) : ℝ) * J := by
    simpa [w616154, w852673] using w432456
  have hsq (i : Fin (m ^ 2)) : IsSquare ((x - e i) * σ (x - e i)) := by
    obtain ⟨q, hq⟩ := hS x hxS (e i) (w944894 i)
    exact ⟨q, by rw [hq, sq]⟩
  obtain ⟨a, b, c, hab, hac, hbc, w168253⟩ :=
    w850081 K (m ^ 2) e (σ ∘ e) x (by have := Nat.le_self_pow two_ne_zero m; omega) he hxe
  refine ⟨a, b, c, hab, hac, hbc, ?_⟩
  have hhx := w552000 x
  have hdisc : log |(discr K : ℝ)| ≤ 10 * J := by linarith [w099030 K (e i) hK hi, w039821 i]
  have hT : 136 * (2 * ((m ^ 2 : ℕ) : ℝ) + 10) ≤ (t : ℝ) + 1 := by exact_mod_cast w826143
  have w702253 := w979947 hhx w513829 w432456 w833937 hdisc (Nat.cast_nonneg _) hT
  have w387345 : w489620 e (σ ∘ e) x ≤
      12 * (2 * (m : ℝ)) * (ht x + J) + (4 * (2 * m) + 1) + ht x := by
    have hP := w840623 x
    push_cast at hP
    linarith [w585416 K σ (m ^ 2) e x P hsq hPe hPx]
  have w445383 := w951597 (by exact_mod_cast hm) hhx (by linarith) w387345
  push_cast at w168253 w702253 ⊢
  linarith [Real.log_two_lt_d9]

end w387988.w623502
