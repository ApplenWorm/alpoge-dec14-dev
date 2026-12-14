module
public import P.M58766

@[expose] public section

namespace w387988.w007212

open WeierstrassCurve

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

private lemma w410017 {W : WeierstrassCurve R} {k₂ k₄ w020633 w451063 m : ℕ}
    (h₂ : q ^ k₂ ∣ W.b₂) (h₄ : q ^ k₄ ∣ W.b₄) (h₆ : q ^ w020633 ∣ W.b₆) (h₈ : q ^ w451063 ∣ W.b₈)
    (w329570 : m ≤ k₂ * 2 + w451063) (w226377 : m ≤ k₄ * 3) (w787697 : m ≤ w020633 * 2) (w159190 : m ≤ k₂ + k₄ + w020633) :
    q ^ m ∣ W.Δ := by
  have w885795 : q ^ m ∣ W.b₂ ^ 2 * W.b₈ := w542461 q (w690189 q h₂ le_rfl) h₈ w329570
  have w862644 : q ^ m ∣ W.b₄ ^ 3 := w690189 q h₄ w226377
  have w174571 : q ^ m ∣ W.b₆ ^ 2 := w690189 q h₆ w787697
  have w421866 : q ^ m ∣ W.b₂ * W.b₄ * W.b₆ :=
    w542461 q (w542461 q h₂ h₄ le_rfl) h₆ w159190
  rw [Δ, neg_mul, mul_assoc 9, mul_assoc 9]
  exact dvd_add (dvd_sub (dvd_sub (dvd_neg.2 w885795) (w862644.mul_left 8)) (w174571.mul_left 27))
    (w421866.mul_left 9)

private lemma w943479 {W : WeierstrassCurve R} (h₁ : q ^ 1 ∣ W.a₁)
    (h₂ : q ^ 1 ∣ W.a₂) (h₃ : q ^ 2 ∣ W.a₃) (h₄ : q ^ 2 ∣ W.a₄) (h₆ : q ^ 3 ∣ W.a₆) :
    q ^ 6 ∣ W.Δ := by
  refine w410017 q (k₂ := 1) (k₄ := 2) (w020633 := 3) (w451063 := 4) ?_ ?_ ?_ ?_
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact dvd_add (w690189 q h₁ (by norm_num)) (h₂.mul_left 4)
  · exact dvd_add (h₄.mul_left 2) (w542461 q h₁ h₃ (by norm_num))
  · exact dvd_add (w690189 q h₃ (by norm_num)) (h₆.mul_left 4)
  · rw [b₈, mul_assoc 4]
    refine dvd_sub (dvd_add (dvd_sub (dvd_add ?_ ?_) ?_) ?_) ?_
    · exact w542461 q (w690189 q h₁ le_rfl) h₆ (by norm_num)
    · exact (w542461 q h₂ h₆ (by norm_num)).mul_left 4
    · exact w542461 q (w542461 q h₁ h₃ le_rfl) h₄ (by norm_num)
    · exact w542461 q h₂ (w690189 q h₃ le_rfl) (by norm_num)
    · exact w690189 q h₄ (by norm_num)

private lemma w894092 {W : WeierstrassCurve R} (h₁ : q ^ 1 ∣ W.a₁)
    (h₂ : q ^ 2 ∣ W.a₂) (h₃ : q ^ 3 ∣ W.a₃) (h₄ : q ^ 3 ∣ W.a₄) (h₆ : q ^ 5 ∣ W.a₆) :
    q ^ 9 ∣ W.Δ := by
  refine w410017 q (k₂ := 2) (k₄ := 3) (w020633 := 5) (w451063 := 6) ?_ ?_ ?_ ?_
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact dvd_add (w690189 q h₁ (by norm_num)) (h₂.mul_left 4)
  · exact dvd_add (h₄.mul_left 2) (w542461 q h₁ h₃ (by norm_num))
  · exact dvd_add (w690189 q h₃ (by norm_num)) (h₆.mul_left 4)
  · rw [b₈, mul_assoc 4]
    refine dvd_sub (dvd_add (dvd_sub (dvd_add ?_ ?_) ?_) ?_) ?_
    · exact w542461 q (w690189 q h₁ le_rfl) h₆ (by norm_num)
    · exact (w542461 q h₂ h₆ (by norm_num)).mul_left 4
    · exact w542461 q (w542461 q h₁ h₃ le_rfl) h₄ (by norm_num)
    · exact w542461 q h₂ (w690189 q h₃ le_rfl) (by norm_num)
    · exact w690189 q h₄ (by norm_num)

end Divisibility

variable {p : ℕ} [Fact p.Prime]

private lemma w233671.w999387 {W : WeierstrassCurve ℤ_[p]} (h : w233671 W) :
    (p : ℤ_[p]) ∣ W.b₄ ∧ (p : ℤ_[p]) ∣ W.b₆ :=
  ⟨dvd_add (h.2.1.mul_left 2) (h.1.mul_left _),
    dvd_add (dvd_pow h.1 two_ne_zero) (h.2.2.1.mul_left 4)⟩

private lemma w022120.mono {W : WeierstrassCurve ℤ_[p]}
    {i₁ i₂ i₃ i₄ i₆ j₁ j₂ j₃ j₄ w099321 : ℕ}
    (h : w022120 W i₁ i₂ i₃ i₄ i₆) (h₁ : j₁ ≤ i₁) (h₂ : j₂ ≤ i₂) (h₃ : j₃ ≤ i₃)
    (h₄ : j₄ ≤ i₄) (h₆ : w099321 ≤ i₆) : w022120 W j₁ j₂ j₃ j₄ w099321 :=
  ⟨w341958 _ h.1 h₁, w341958 _ h.2.1 h₂, w341958 _ h.2.2.1 h₃,
    w341958 _ h.2.2.2.1 h₄, w341958 _ h.2.2.2.2 h₆⟩

private lemma w022120.w986398 {W : WeierstrassCurve ℤ_[p]}
    (h : w022120 W 1 1 2 2 3) : (p : ℤ_[p]) ^ 6 ∣ W.Δ := by
  obtain ⟨h₁, h₂, h₃, h₄, h₆⟩ := h
  exact w943479 _ h₁ h₂ h₃ h₄ h₆

private lemma w022120.w802465 {W : WeierstrassCurve ℤ_[p]}
    (h : w022120 W 1 2 3 3 5) : (p : ℤ_[p]) ^ 9 ∣ W.Δ := by
  obtain ⟨h₁, h₂, h₃, h₄, h₆⟩ := h
  exact w894092 _ h₁ h₂ h₃ h₄ h₆

private lemma w269383 {x : ℤ_[p]} {n : ℕ} (hx : x ≠ 0)
    (h : (p : ℤ_[p]) ^ n ∣ x) : n ≤ x.valuation :=
  (PadicInt.mem_span_pow_iff_le_valuation x hx n).1 (Ideal.mem_span_singleton.2 h)

theorem w043473 : w876223 := by
  intro w254445 p _ W κ hΔ hκ
  have w573381 {n : ℕ} (h : (p : ℤ_[p]) ^ n ∣ W.Δ) : n ≤ W.Δ.valuation := w269383 hΔ h
  cases κ with
  | w316087 n => exact max_le ((w573381 hκ.1).trans (Nat.le_succ _)) (Nat.le_add_left 1 _)
  | w795114 => exact Nat.le_add_left 1 _
  | w832021 =>
    obtain ⟨hc, -, -⟩ := hκ
    obtain ⟨h₄, h₆⟩ := hc.w999387
    refine Nat.succ_le_succ (w573381 (w410017 _ (k₂ := 1) (k₄ := 1) (w020633 := 1) (w451063 := 0)
      (by simpa using hc.2.2.2) (by simpa using h₄) (by simpa using h₆) (by simp)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)))
  | w312668 =>
    obtain ⟨hc, -, h₈, -⟩ := hκ
    obtain ⟨h₄, h₆⟩ := hc.w999387
    refine Nat.succ_le_succ (w573381 (w410017 _ (k₂ := 1) (k₄ := 1) (w020633 := 1) (w451063 := 3)
      (by simpa using hc.2.2.2) (by simpa using h₄) (by simpa using h₆) h₈
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)))
  | w401001 n =>
    cases n with
    | zero =>
      have := w573381 hκ.1.w986398
      change 5 ≤ W.Δ.valuation + 1
      omega
    | succ n =>
      have := w573381 (w254445 p W (n + 1) (Nat.le_add_left 1 n) hκ.1).1
      change n + 1 + 5 ≤ W.Δ.valuation + 1
      omega
  | w164508 =>
    have h : w022120 W 1 1 2 2 3 :=
      hκ.1.mono le_rfl (by norm_num) le_rfl (by norm_num) (by norm_num)
    have := w573381 h.w986398
    change 7 ≤ W.Δ.valuation + 1
    omega
  | w254273 =>
    have := w573381 hκ.1.w802465
    change 8 ≤ W.Δ.valuation + 1
    omega
  | w977806 =>
    have h : w022120 W 1 2 3 3 5 := hκ.1.mono le_rfl le_rfl le_rfl (by norm_num) le_rfl
    have := w573381 h.w802465
    change 9 ≤ W.Δ.valuation + 1
    omega

end w387988.w007212
