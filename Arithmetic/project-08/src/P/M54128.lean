module
public import P.M49856

@[expose] public section

namespace w387988

open IsDedekindDomain NumberField WeierstrassCurve Polynomial
open scoped Classical

variable {L : Type} [Field L] [NumberField L] (w : HeightOneSpectrum (𝓞 L))

private lemma v066607 {Γ : Type} [LinearOrderedCommMonoidWithZero Γ] {a b : Γ}
    (ha : a ≤ 1) (hb : b ≤ 1) (h : a * b = 1) : a = 1 :=
  le_antisymm ha (h ▸ mul_le_of_le_one_right' hb)

private lemma w848680 (n : ℤ) : w.valuation L (n : L) ≤ 1 := by
  rw [← map_intCast (algebraMap (𝓞 L) L) n]
  exact w.valuation_le_one _

private lemma w082743 {p : ℕ} (h : w.valuation L (6 * p : L) = 1) :
    w.valuation L 2 = 1 ∧ w.valuation L 3 = 1 ∧ w.valuation L 6 = 1 ∧ w.valuation L 12 = 1 ∧
      w.valuation L (p : L) = 1 := by
  have h2 : w.valuation L 2 ≤ 1 := by simpa using w848680 w 2
  have h3 : w.valuation L 3 ≤ 1 := by simpa using w848680 w 3
  have hp : w.valuation L (p : L) ≤ 1 := by simpa using w848680 w p
  have w911673 : w.valuation L 6 = w.valuation L 2 * w.valuation L 3 := by
    rw [← map_mul]; norm_num
  rw [map_mul, w911673] at h
  have h23 : w.valuation L 2 * w.valuation L 3 = 1 :=
    v066607 (mul_le_one' h2 h3) hp h
  have e2 := v066607 h2 h3 h23
  have w694113 := v066607 h3 h2 (by rw [mul_comm]; exact h23)
  have f670928 := v066607 hp (mul_le_one' h2 h3) (by rw [mul_comm]; exact h)
  refine ⟨e2, w694113, by rw [w911673, e2, w694113, one_mul], ?_, f670928⟩
  rw [show (12 : L) = 2 * 2 * 3 by norm_num, map_mul, map_mul, e2, w694113, one_mul, one_mul]

omit [NumberField L] in
private lemma w444743 {W : WeierstrassCurve L} (P : W.toAffine.Point) (hP : P ≠ 0) :
    ∃ (x y : L) (h : W.toAffine.Nonsingular x y), P = Affine.Point.some x y h := by
  cases P with
  | zero => exact absurd rfl hP
  | some x y h => exact ⟨x, y, h, rfl⟩

omit [NumberField L] in
private lemma w205030 {W : WeierstrassCurve L} {P Q : W.toAffine.Point}
    (hP : P ≠ 0) (hQ : Q ≠ 0) (h : P.xRep 0 = Q.xRep 0) : P = Q ∨ P = -Q := by
  obtain ⟨x₁, y₁, h₁, rfl⟩ := w444743 P hP
  obtain ⟨x₂, y₂, h₂, rfl⟩ := w444743 Q hQ
  apply Affine.Point.eq_or_eq_neg_of_xRep_eq_xRep
  simp only [Affine.Point.xRep_some] at h ⊢
  simp only [Matrix.cons_val_zero] at h
  rw [h]

private lemma w615833 (hI : w358920) {W : WeierstrassCurve L}
    (w647932 : W.Δ ≠ 0) (hΔ : w.valuation L W.Δ = 1) (hc : w.valuation L (W.c₄ ^ 3) ≤ 1)
    (ha₁ : W.a₁ = 0) (ha₂ : W.a₂ = 0) (ha₃ : W.a₃ = 0) {p : ℕ} (hp : p.Prime)
    (w258551 : w.valuation L (6 * p : L) = 1) {x y : L} (h : W.toAffine.Nonsingular x y)
    (hP : p • (Affine.Point.some x y h : W.toAffine.Point) = 0) :
    w.valuation L x ≤ 1 ∧ w.valuation L y ≤ 1 := by
  obtain ⟨h2, -, -, h12, -⟩ := w082743 w w258551
  have hb₂ : W.b₂ = 0 := by simp [WeierstrassCurve.b₂, ha₁, ha₂]
  obtain ⟨hx, hy⟩ := hI L W w p x y h w647932 hp w258551 (hc.trans hΔ.ge) hP
  rw [hb₂, add_zero, hΔ, map_pow, pow_le_one_iff (by norm_num), map_mul, h12, one_mul] at hx
  rw [ha₁, ha₃, zero_mul, add_zero, add_zero, hΔ, map_pow, pow_le_one_iff (by norm_num), map_mul,
    h2, one_mul] at hy
  exact ⟨hx, hy⟩

private lemma w518586 (hI : w358920) (w513829 : w553833)
    {W : WeierstrassCurve L} (w647932 : W.Δ ≠ 0) (hΔ : w.valuation L W.Δ = 1)
    (hc : w.valuation L (W.c₄ ^ 3) ≤ 1) (ha₁ : W.a₁ = 0) (ha₂ : W.a₂ = 0) (ha₃ : W.a₃ = 0)
    (w350645 : w.valuation L W.a₄ ≤ 1) {p : ℕ} (hp : p.Prime) (w258551 : w.valuation L (6 * p : L) = 1)
    {x₁ y₁ x₂ y₂ : L} (h₁ : W.toAffine.Nonsingular x₁ y₁) (h₂ : W.toAffine.Nonsingular x₂ y₂)
    (hP : p • (Affine.Point.some x₁ y₁ h₁ : W.toAffine.Point) = 0)
    (hQ : p • (Affine.Point.some x₂ y₂ h₂ : W.toAffine.Point) = 0)
    (hQP : (Affine.Point.some x₂ y₂ h₂ : W.toAffine.Point) ≠ Affine.Point.some x₁ y₁ h₁)
    (w720730 : (Affine.Point.some x₂ y₂ h₂ : W.toAffine.Point) ≠ -Affine.Point.some x₁ y₁ h₁) :
    w.valuation L (x₁ - x₂) = 1 := by
  obtain ⟨h2, -, -, h12, -⟩ := w082743 w w258551
  obtain ⟨hx₁, hy₁⟩ := w615833 w hI w647932 hΔ hc ha₁ ha₂ ha₃ hp w258551 h₁ hP
  obtain ⟨hx₂, hy₂⟩ := w615833 w hI w647932 hΔ hc ha₁ ha₂ ha₃ hp w258551 h₂ hQ
  refine le_antisymm ((w.valuation L).map_sub_le hx₁ hx₂) (not_lt.1 fun hlt => ?_)
  have e₁ := (Affine.equation_iff ..).1 h₁.1
  have e₂ := (Affine.equation_iff ..).1 h₂.1
  have key : (y₁ - y₂) * (y₁ + y₂) = (x₁ - x₂) * (x₁ ^ 2 + x₁ * x₂ + x₂ ^ 2 + W.a₄) := by
    simp only [ha₁, ha₂, ha₃] at e₁ e₂
    linear_combination e₁ - e₂
  have w220781 : w.valuation L (x₁ ^ 2 + x₁ * x₂ + x₂ ^ 2 + W.a₄) ≤ 1 := by
    have s1 : w.valuation L (x₁ ^ 2) ≤ 1 := by rw [map_pow]; exact pow_le_one' hx₁ 2
    have s2 : w.valuation L (x₁ * x₂) ≤ 1 := by rw [map_mul]; exact mul_le_one' hx₁ hx₂
    have w624511 : w.valuation L (x₂ ^ 2) ≤ 1 := by rw [map_pow]; exact pow_le_one' hx₂ 2
    exact (w.valuation L).map_add_le ((w.valuation L).map_add_le
      ((w.valuation L).map_add_le s1 s2) w624511) w350645
  have w740289 : w.valuation L (y₁ - y₂) * w.valuation L (y₁ + y₂) < 1 := by
    rw [← map_mul, key, map_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_right' w220781) hlt
  have hx12 : w.valuation L ((12 * (x₁ - x₂)) ^ 6) < w.valuation L W.Δ := by
    rw [hΔ, map_pow, pow_lt_one_iff (by norm_num), map_mul, h12, one_mul]; exact hlt
  by_cases hd : w.valuation L (y₁ - y₂) < 1
  · obtain ⟨rfl, rfl⟩ := w513829 L W w p x₁ y₁ x₂ y₂ h₁ h₂ w647932 hp w258551 (hc.trans hΔ.ge) hP hQ hx12
      (by rw [ha₁, zero_mul, add_zero, hΔ, map_pow, pow_lt_one_iff (by norm_num), map_mul, h2,
        one_mul]; exact hd)
    exact hQP rfl
  · have w110546 : w.valuation L (y₁ - y₂) = 1 :=
      le_antisymm ((w.valuation L).map_sub_le hy₁ hy₂) (not_lt.1 hd)
    rw [w110546, one_mul] at w740289
    have hneg : W.toAffine.negY x₂ y₂ = -y₂ := by simp [Affine.negY, ha₁, ha₃]
    have w293824 : p • (-Affine.Point.some x₂ y₂ h₂ : W.toAffine.Point) = 0 := by
      rw [smul_neg, hQ, neg_zero]
    rw [Affine.Point.neg_some] at w293824
    obtain ⟨rfl, hy⟩ := w513829 L W w p x₁ y₁ x₂ (W.toAffine.negY x₂ y₂) h₁ _ w647932 hp w258551
      (hc.trans hΔ.ge) hP w293824 hx12
      (by rw [ha₁, zero_mul, add_zero, hΔ, map_pow, pow_lt_one_iff (by norm_num), map_mul, h2,
        one_mul, hneg, sub_neg_eq_add]; exact w740289)
    have hPQ : (Affine.Point.some x₁ y₁ h₁ : W.toAffine.Point) = -Affine.Point.some x₁ y₂ h₂ := by
      rw [Affine.Point.neg_some]
      subst hy
      rfl
    exact w720730 (by rw [hPQ, neg_neg])


private lemma w613421 (hI : w358920) (w513829 : w553833)
    {W : WeierstrassCurve L} (w647932 : W.Δ ≠ 0) (hΔ : w.valuation L W.Δ = 1)
    (hc : w.valuation L (W.c₄ ^ 3) ≤ 1) (ha₁ : W.a₁ = 0) (ha₂ : W.a₂ = 0) (ha₃ : W.a₃ = 0)
    (w350645 : w.valuation L W.a₄ ≤ 1) {p : ℕ} (hp : p.Prime) (w258551 : w.valuation L (6 * p : L) = 1)
    {P Q : W.toAffine.Point} (hP0 : P ≠ 0) (w307765 : Q ≠ 0) (hP : p • P = 0) (hQ : p • Q = 0)
    (hQP : Q ≠ P) (w720730 : Q ≠ -P) : w.valuation L (P.xRep 0 - Q.xRep 0) = 1 := by
  obtain ⟨x₁, y₁, h₁, rfl⟩ := w444743 P hP0
  obtain ⟨x₂, y₂, h₂, rfl⟩ := w444743 Q w307765
  simp only [Affine.Point.xRep_some, Matrix.cons_val_zero]
  exact w518586 w hI w513829 w647932 hΔ hc ha₁ ha₂ ha₃ w350645 hp w258551 h₁ h₂ hP hQ hQP w720730

private lemma w342725 (hI : w358920) (w513829 : w553833)
    (hR : w231652) {W : WeierstrassCurve L} (w647932 : W.Δ ≠ 0)
    (hΔ : w.valuation L W.Δ = 1) (hc : w.valuation L (W.c₄ ^ 3) ≤ 1) (ha₁ : W.a₁ = 0)
    (ha₂ : W.a₂ = 0) (ha₃ : W.a₃ = 0) (w350645 : w.valuation L W.a₄ ≤ 1) {p : ℕ} (hp : p.Prime)
    (w258551 : w.valuation L (6 * p : L) = 1) (h5 : 5 ≤ p) (s : Finset W.toAffine.Point)
    (hs : s.card = p ^ 2) (w217862 : ∀ Q ∈ s, p • Q = 0) {P : W.toAffine.Point} (hP0 : P ≠ 0)
    (hP : p • P = 0) : w.valuation L ((W.preΨ p).derivative.eval (P.xRep 0)) = 1 := by
  obtain ⟨-, -, -, -, w710571⟩ := w082743 w w258551
  have hodd : Odd p := hp.odd_of_ne_two (by omega)
  have hpL : ((p : ℤ) : L) ≠ 0 := by exact_mod_cast hp.ne_zero
  have w925595 : (p : L) ≠ 0 := by exact_mod_cast hp.ne_zero
  have w231317 : ¬ Even (p : ℤ) := Int.not_even_iff_odd.2 ((Int.odd_coe_nat p).2 hodd)
  have w432456 : ∀ Q : W.toAffine.Point, Q ≠ 0 → p • Q = 0 → (W.preΨ p).IsRoot (Q.xRep 0) :=
    fun Q w307765 hQ => (hR L W Q p w647932 hodd w925595 w307765).1 hQ
  have w029106 : W.preΨ p ≠ 0 := W.preΨ_ne_zero hpL
  have w795580 : (W.preΨ p).natDegree = (p ^ 2 - 1) / 2 := by
    rw [W.natDegree_preΨ hpL]
    simp [w231317]
  have hlc : (W.preΨ p).leadingCoeff = p := by
    rw [W.leadingCoeff_preΨ hpL]
    simp [w231317]
  set t := s.erase 0 with ht
  set xs := t.image (fun Q => Q.xRep 0) with hxs
  have hmem : ∀ a ∈ xs, ∃ Q ∈ t, Q ≠ 0 ∧ p • Q = 0 ∧ Q.xRep 0 = a := by
    intro a ha
    obtain ⟨Q, hQ, rfl⟩ := Finset.mem_image.1 ha
    exact ⟨Q, hQ, Finset.ne_of_mem_erase hQ, w217862 Q (Finset.mem_of_mem_erase hQ), rfl⟩
  have hsub : xs.val ≤ (W.preΨ p).roots := by
    refine (Multiset.le_iff_subset xs.nodup).2 fun a ha => ?_
    obtain ⟨Q, -, w307765, hQ, rfl⟩ := hmem a ha
    exact (mem_roots w029106).2 (w432456 Q w307765 hQ)
  have w423081 : ∀ b ∈ xs, (t.filter fun Q => Q.xRep 0 = b).card ≤ 2 := by
    intro b hb
    obtain ⟨Q₀, -, w640784, -, rfl⟩ := hmem b hb
    calc (t.filter fun Q => Q.xRep 0 = Q₀.xRep 0).card ≤ ({Q₀, -Q₀} : Finset _).card := by
          refine Finset.card_le_card fun Q hQ => ?_
          rw [Finset.mem_filter] at hQ
          rcases w205030 (Finset.ne_of_mem_erase hQ.1) w640784 hQ.2 with h | h <;>
            simp [h]
      _ ≤ 2 := Finset.card_le_two
  have hcard : t.card ≤ 2 * xs.card := Finset.card_le_mul_card_image t 2 w423081
  have w038255 : s.card - 1 ≤ t.card := Finset.pred_card_le_card_erase
  have hle : xs.card ≤ (W.preΨ p).natDegree :=
    (Multiset.card_le_card hsub).trans (card_roots' _)
  have w787733 : xs.card = (W.preΨ p).natDegree := by omega
  have heq : (W.preΨ p).roots = xs.val :=
    (Multiset.eq_of_le_of_card_le hsub (by
      change Multiset.card (W.preΨ p).roots ≤ xs.card
      exact (card_roots' _).trans w787733.ge)).symm
  have w728137 : W.preΨ p = C (p : L) * ∏ b ∈ xs, (X - C b) := by
    have h := C_leadingCoeff_mul_prod_multiset_X_sub_C (p := W.preΨ p)
      (by rw [heq]; exact w787733)
    rw [heq, hlc] at h
    rw [Finset.prod_eq_multiset_prod]
    exact h.symm
  have ha : P.xRep 0 ∈ xs := by
    rw [← Finset.mem_val, ← heq]
    exact (mem_roots w029106).2 (w432456 P hP0 hP)
  have hderiv : (W.preΨ p).derivative.eval (P.xRep 0) =
      p * ∏ b ∈ xs.erase (P.xRep 0), (P.xRep 0 - b) := by
    rw [w728137, ← Finset.mul_prod_erase xs (fun b => X - C b) ha]
    simp [derivative_mul, eval_prod]
  rw [hderiv, map_mul, w710571, one_mul, map_prod]
  refine Finset.prod_eq_one fun b hb => ?_
  obtain ⟨hba, hb⟩ := Finset.mem_erase.1 hb
  obtain ⟨Q, -, w307765, hQ, rfl⟩ := hmem b hb
  exact w613421 w hI w513829 w647932 hΔ hc ha₁ ha₂ ha₃ w350645 hp w258551 hP0 w307765 hP hQ
    (fun h => hba (by rw [h])) (fun h => hba (by rw [h, Affine.Point.xRep_neg]))

omit [NumberField L] in
private lemma w171559 (j₀ : ℤ) :
    (w362772 j₀ (0 : L)).a₁ = 0 ∧ (w362772 j₀ (0 : L)).a₂ = 0 ∧
      (w362772 j₀ (0 : L)).a₃ = 0 ∧
      ((w362772 j₀ (0 : L)).a₄ = -27 ∨ (w362772 j₀ (0 : L)).a₄ = 0) ∧
      ((w362772 j₀ (0 : L)).Δ = 6 ^ 6 * 3 ^ 3 ∨ (w362772 j₀ (0 : L)).Δ = -(6 ^ 6 * 3 ^ 3)) ∧
      ((w362772 j₀ (0 : L)).c₄ = 1296 ∨ (w362772 j₀ (0 : L)).c₄ = 0) := by
  unfold w362772
  split_ifs
  · refine ⟨rfl, rfl, rfl, .inl rfl, .inl ?_, .inl ?_⟩ <;>
      norm_num [WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
        WeierstrassCurve.b₆, WeierstrassCurve.b₈, WeierstrassCurve.c₄]
  · refine ⟨rfl, rfl, rfl, .inr (by simp), .inr ?_, .inr ?_⟩ <;>
      norm_num [WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
        WeierstrassCurve.b₆, WeierstrassCurve.b₈, WeierstrassCurve.c₄]

theorem w055449 : w681606 := by
  intro hI w513829 hR L _ _ w j₀ p s _ hp h5 w258551 hs w217862 P Q hP hQ hP0
  obtain ⟨ha₁, ha₂, ha₃, w350645, hΔ, hc₄⟩ := w171559 (L := L) j₀
  obtain ⟨-, h3, w911673, -, -⟩ := w082743 w w258551
  have w647932 : (w362772 j₀ (0 : L)).Δ ≠ 0 := by rcases hΔ with h | h <;> rw [h] <;> norm_num
  have w695307 : w.valuation L (w362772 j₀ (0 : L)).Δ = 1 := by
    rcases hΔ with h | h <;> simp [h, map_mul, map_pow, w911673, h3]
  have w144612 : w.valuation L ((w362772 j₀ (0 : L)).c₄ ^ 3) ≤ 1 := by
    rcases hc₄ with h | h <;> rw [h]
    · rw [map_pow]; exact pow_le_one' (by simpa using w848680 w 1296) 3
    · simp
  have w915834 : w.valuation L (w362772 j₀ (0 : L)).a₄ ≤ 1 := by
    rcases w350645 with h | h <;> rw [h]
    · rw [Valuation.map_neg]; simpa using w848680 w 27
    · simp
  refine ⟨?_, w342725 w hI w513829 hR w647932 w695307 w144612 ha₁ ha₂ ha₃ w915834 hp w258551 h5 s hs w217862 hP0 hP,
    fun w307765 hQP w720730 => w613421 w hI w513829 w647932 w695307 w144612 ha₁ ha₂ ha₃ w915834 hp w258551 hP0 w307765 hP hQ
      hQP w720730⟩
  obtain ⟨x, y, h, rfl⟩ := w444743 P hP0
  simpa using (w615833 w hI w647932 w695307 w144612 ha₁ ha₂ ha₃ hp w258551 h hP).1

end w387988
