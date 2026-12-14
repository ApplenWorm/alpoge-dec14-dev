module
public import P.M60503

@[expose] public section

namespace w387988

open w387988.w007212 WeierstrassCurve

section Divisibility

variable {R : Type*} [CommRing R] (q : R)

private lemma w542461 {x y : R} {a b m : ℕ} (hx : q ^ a ∣ x) (hy : q ^ b ∣ y)
    (h : m ≤ a + b) : q ^ m ∣ x * y :=
  (pow_dvd_pow q h).trans <| by rw [pow_add]; exact mul_dvd_mul hx hy

private lemma w690189 {x : R} {a k m : ℕ} (hx : q ^ a ∣ x) (h : m ≤ a * k) :
    q ^ m ∣ x ^ k :=
  (pow_dvd_pow q h).trans <| by rw [pow_mul]; exact pow_dvd_pow_of_dvd hx k

private lemma w341958 {x : R} {a m : ℕ} (hx : q ^ a ∣ x) (h : m ≤ a) : q ^ m ∣ x :=
  (pow_dvd_pow q h).trans hx

private lemma w393256 {W : WeierstrassCurve R} (h₂ : q ∣ W.b₂) (h₄ : q ∣ W.b₄) :
    q ∣ W.c₄ :=
  dvd_sub (dvd_pow h₂ two_ne_zero) (h₄.mul_left 24)

private lemma w410017 {W : WeierstrassCurve R} (k₂ k₄ w020633 w451063 : ℕ) {m : ℕ}
    (h₂ : q ^ k₂ ∣ W.b₂) (h₄ : q ^ k₄ ∣ W.b₄) (h₆ : q ^ w020633 ∣ W.b₆) (h₈ : q ^ w451063 ∣ W.b₈)
    (hm : m ≤ k₂ * 2 + w451063 ∧ m ≤ k₄ * 3 ∧ m ≤ w020633 * 2 ∧ m ≤ k₂ + k₄ + w020633) : q ^ m ∣ W.Δ := by
  obtain ⟨w329570, w226377, w787697, w159190⟩ := hm
  have w885795 : q ^ m ∣ W.b₂ ^ 2 * W.b₈ := w542461 q (w690189 q h₂ le_rfl) h₈ w329570
  have w421866 : q ^ m ∣ W.b₂ * W.b₄ * W.b₆ :=
    w542461 q (w542461 q h₂ h₄ le_rfl) h₆ w159190
  rw [Δ, neg_mul, mul_assoc 9, mul_assoc 9]
  exact dvd_add (dvd_sub (dvd_sub (dvd_neg.2 w885795) ((w690189 q h₄ w226377).mul_left 8))
    ((w690189 q h₆ w787697).mul_left 27)) (w421866.mul_left 9)

end Divisibility

namespace w007212

variable {p : ℕ} [Fact p.Prime]

private lemma w651746 {x : ℤ_[p]} (h : (p : ℤ_[p]) ^ 3 ∣ x ^ 2) :
    (p : ℤ_[p]) ^ 2 ∣ x := by
  rcases eq_or_ne x 0 with rfl | hx
  · exact dvd_zero _
  have w573381 := (PadicInt.mem_span_pow_iff_le_valuation _ (pow_ne_zero 2 hx) 3).1
    (Ideal.mem_span_singleton.2 h)
  rw [PadicInt.valuation_pow] at w573381
  exact Ideal.mem_span_singleton.1 ((PadicInt.mem_span_pow_iff_le_valuation x hx 2).2 (by omega))

private lemma w233671.w999387 {W : WeierstrassCurve ℤ_[p]} (h : w233671 W) :
    (p : ℤ_[p]) ∣ W.b₄ ∧ (p : ℤ_[p]) ∣ W.b₆ :=
  ⟨dvd_add (h.2.1.mul_left 2) (h.1.mul_left _),
    dvd_add (dvd_pow h.1 two_ne_zero) (h.2.2.1.mul_left 4)⟩

private lemma w233671.w403421 {W : WeierstrassCurve ℤ_[p]} (h : w233671 W) :
    (p : ℤ_[p]) ∣ W.b₈ := by
  obtain ⟨h₃, h₄, h₆, -⟩ := h
  exact dvd_sub (dvd_add (dvd_sub (dvd_add (h₆.mul_left _) (h₆.mul_left _)) (h₄.mul_left _))
    ((dvd_pow h₃ two_ne_zero).mul_left _)) (dvd_pow h₄ two_ne_zero)

private lemma w720116 {W : WeierstrassCurve ℤ_[p]} (h₃ : (p : ℤ_[p]) ∣ W.a₃)
    (h₆ : (p : ℤ_[p]) ^ 2 ∣ W.a₆) : (p : ℤ_[p]) ^ 2 ∣ W.b₆ :=
  dvd_add (pow_dvd_pow_of_dvd h₃ 2) (h₆.mul_left 4)

private lemma w022120.w896934 {W : WeierstrassCurve ℤ_[p]} {i₂ i₃ i₄ i₆ : ℕ}
    (h : w022120 W 1 i₂ i₃ i₄ i₆) (hi₂ : i₂ ≠ 0) (hi₄ : i₄ ≠ 0) :
    (p : ℤ_[p]) ∣ W.c₄ := by
  obtain ⟨h₁, h₂, -, h₄, -⟩ := h
  rw [pow_one] at h₁
  exact w393256 _
    (dvd_add (dvd_pow h₁ two_ne_zero) (((dvd_pow_self _ hi₂).trans h₂).mul_left 4))
    (dvd_add (((dvd_pow_self _ hi₄).trans h₄).mul_left 2) (h₁.mul_right _))

private lemma w022120.w353347 {W : WeierstrassCurve ℤ_[p]} {i₁ i₂ i₃ i₄ i₆ m : ℕ}
    (h : w022120 W i₁ i₂ i₃ i₄ i₆) (k₂ k₄ w020633 w451063 : ℕ)
    (hk : (k₂ ≤ i₁ * 2 ∧ k₂ ≤ i₂) ∧ (k₄ ≤ i₄ ∧ k₄ ≤ i₁ + i₃) ∧ (w020633 ≤ i₃ * 2 ∧ w020633 ≤ i₆) ∧
      w451063 ≤ i₁ * 2 + i₆ ∧ w451063 ≤ i₂ + i₆ ∧ w451063 ≤ i₁ + i₃ + i₄ ∧ w451063 ≤ i₂ + i₃ * 2 ∧ w451063 ≤ i₄ * 2)
    (hm : m ≤ k₂ * 2 + w451063 ∧ m ≤ k₄ * 3 ∧ m ≤ w020633 * 2 ∧ m ≤ k₂ + k₄ + w020633) :
    (p : ℤ_[p]) ^ m ∣ W.Δ := by
  obtain ⟨h₁, h₂, h₃, h₄, h₆⟩ := h
  obtain ⟨⟨e₁, e₂⟩, ⟨e₃, e₄⟩, ⟨e₅, e₆⟩, e₇, e₈, w437849, w475674, w691820⟩ := hk
  refine w410017 _ k₂ k₄ w020633 w451063 ?_ ?_ ?_ ?_ hm
  · exact dvd_add (w690189 _ h₁ e₁) ((w341958 _ h₂ e₂).mul_left 4)
  · exact dvd_add ((w341958 _ h₄ e₃).mul_left 2) (w542461 _ h₁ h₃ e₄)
  · exact dvd_add (w690189 _ h₃ e₅) ((w341958 _ h₆ e₆).mul_left 4)
  · rw [b₈, mul_assoc 4]
    refine dvd_sub (dvd_add (dvd_sub (dvd_add ?_ ?_) ?_) ?_) ?_
    · exact w542461 _ (w690189 _ h₁ le_rfl) h₆ e₇
    · exact (w542461 _ h₂ h₆ e₈).mul_left 4
    · exact w542461 _ (w542461 _ h₁ h₃ le_rfl) h₄ w437849
    · exact w542461 _ h₂ (w690189 _ h₃ le_rfl) w475674
    · exact w690189 _ h₄ w691820

end w007212

variable {p : ℕ} [Fact p.Prime]

theorem w777959 : w439901 := by
  intro w254445 p _ W κ hκ w081924
  cases κ with
  | w316087 n => exact absurd rfl (w081924 n)
  | w795114 =>
    obtain ⟨hc, -⟩ := hκ
    obtain ⟨h₄, h₆⟩ := hc.w999387
    refine ⟨w393256 _ hc.2.2.2 h₄, w410017 _ 1 1 1 0
      (by simpa using hc.2.2.2) (by simpa using h₄) (by simpa using h₆)
      (by rw [pow_zero]; exact one_dvd _) (by decide)⟩
  | w832021 =>
    obtain ⟨hc, h₆, -⟩ := hκ
    refine ⟨w393256 _ hc.2.2.2 hc.w999387.1, w410017 _ 1 1 2 1
      (by simpa using hc.2.2.2) (by simpa using hc.w999387.1) (w720116 hc.1 h₆)
      (by simpa using hc.w403421) (by decide)⟩
  | w312668 =>
    obtain ⟨hc, h₆, h₈, -⟩ := hκ
    have w788767 := w720116 hc.1 h₆
    have w207071 : (p : ℤ_[p]) ^ 2 ∣ W.b₄ := by
      refine w651746 ?_
      rw [show W.b₄ ^ 2 = W.b₂ * W.b₆ - 4 * W.b₈ by linear_combination W.b_relation]
      exact dvd_sub (w542461 _ (by simpa using hc.2.2.2) w788767 le_rfl) (h₈.mul_left 4)
    refine ⟨w393256 _ hc.2.2.2 hc.w999387.1,
      w410017 _ 1 2 2 3 (by simpa using hc.2.2.2) w207071 w788767 h₈ (by decide)⟩
  | w401001 n =>
    cases n with
    | zero => exact ⟨hκ.1.w896934 one_ne_zero two_ne_zero, hκ.1.w353347 1 2 3 4 (by decide)
        (by decide)⟩
    | succ n => exact ⟨hκ.1.1.w896934 one_ne_zero (by omega),
        (w254445 p W (n + 1) (Nat.le_add_left 1 n) hκ.1).1⟩
  | w164508 => exact ⟨hκ.1.w896934 two_ne_zero three_ne_zero, hκ.1.w353347 2 3 4 6
      (by decide) (by decide)⟩
  | w254273 => exact ⟨hκ.1.w896934 two_ne_zero three_ne_zero, hκ.1.w353347 2 3 5 6
      (by decide) (by decide)⟩
  | w977806 => exact ⟨hκ.1.w896934 two_ne_zero four_ne_zero, hκ.1.w353347 2 4 5 7
      (by decide) (by decide)⟩

end w387988
