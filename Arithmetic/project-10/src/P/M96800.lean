module
public import P.M58766

public section

namespace w387988.w007212

open WeierstrassCurve

variable {p : ℕ} [Fact p.Prime]

private lemma w552475 {x : ℤ_[p]} (hx : x ≠ 0) (n : ℕ) :
    (p : ℤ_[p]) ^ n ∣ x ↔ n ≤ x.valuation := by
  rw [← Ideal.mem_span_singleton, PadicInt.mem_span_pow_iff_le_valuation x hx]

private lemma w620845 {x : ℤ_[p]} {k : ℕ} (h : (p : ℤ_[p]) ^ k ∣ x)
    (h' : ¬ (p : ℤ_[p]) ^ (k + 1) ∣ x) : x.valuation = k := by
  have hx : x ≠ 0 := by
    rintro rfl
    exact h' (dvd_zero _)
  rw [w552475 hx] at h h'
  omega

private lemma w568988 {c : ℤ_[p]} (h : ¬ (p : ℤ_[p]) ∣ c) : IsUnit c := by
  by_contra hc
  exact h ((PadicInt.norm_lt_one_iff_dvd c).mp (PadicInt.not_isUnit_iff.mp hc))

private lemma w746954 (hp : 5 ≤ p) (a b : ℕ) :
    IsUnit ((2 : ℤ_[p]) ^ a * 3 ^ b) := by
  refine w568988 fun h => ?_
  have h' : (p : ℤ_[p]) ^ 1 ∣ ((2 ^ a * 3 ^ b : ℤ) : ℤ_[p]) := by simpa using h
  rw [PadicInt.pow_p_dvd_int_iff, pow_one] at h'
  have hpr : p.Prime := Fact.out
  have hdvd : p ∣ 2 ^ a * 3 ^ b := by exact_mod_cast h'
  rcases hpr.dvd_mul.mp hdvd with h₂ | h₃
  · have := Nat.le_of_dvd two_pos (hpr.dvd_of_dvd_pow h₂)
    omega
  · have := Nat.le_of_dvd three_pos (hpr.dvd_of_dvd_pow h₃)
    omega

private lemma w264335 (hp : 5 ≤ p) {c : ℤ_[p]} (a b : ℕ) (h : c = 2 ^ a * 3 ^ b) :
    IsUnit c :=
  h ▸ w746954 hp a b

private lemma w396556 {x y : ℤ_[p]} {a b : ℕ} (hx : (p : ℤ_[p]) ^ a ∣ x)
    (hy : (p : ℤ_[p]) ^ b ∣ y) : (p : ℤ_[p]) ^ (a + b) ∣ x * y :=
  pow_add (p : ℤ_[p]) a b ▸ mul_dvd_mul hx hy

private lemma w565274 {x : ℤ_[p]} {a : ℕ} (hx : (p : ℤ_[p]) ^ a ∣ x) (m : ℕ) :
    (p : ℤ_[p]) ^ (m * a) ∣ x ^ m := by
  rw [mul_comm, pow_mul]
  exact pow_dvd_pow_of_dvd hx m

private lemma w341958 {x : ℤ_[p]} {a n : ℕ} (hx : (p : ℤ_[p]) ^ a ∣ x) (hn : n ≤ a) :
    (p : ℤ_[p]) ^ n ∣ x :=
  (pow_dvd_pow _ hn).trans hx

private lemma w045721 {x y : ℤ_[p]} {n : ℕ} (hx : ¬ (p : ℤ_[p]) ^ n ∣ x)
    (hy : (p : ℤ_[p]) ^ n ∣ y) : ¬ (p : ℤ_[p]) ^ n ∣ x + y :=
  fun h => hx ((dvd_add_left hy).mp h)

private lemma w834149 {x y : ℤ_[p]} {k : ℕ} (hx : (p : ℤ_[p]) ^ k ∣ x)
    (hx' : ¬ (p : ℤ_[p]) ^ (k + 1) ∣ x) (hy : (p : ℤ_[p]) ^ (k + 1) ∣ y) :
    (x + y).valuation = k :=
  w620845 (dvd_add hx (w341958 hy k.le_succ)) (w045721 hx' hy)

private lemma w376482 {b c : ℤ_[p]} {j : ℕ} (hc : IsUnit c)
    (hb : (p : ℤ_[p]) ^ j ∣ b) (hb' : ¬ (p : ℤ_[p]) ^ (j + 1) ∣ b) (m : ℕ) :
    (p : ℤ_[p]) ^ (m * j) ∣ c * b ^ m ∧ ¬ (p : ℤ_[p]) ^ (m * j + 1) ∣ c * b ^ m := by
  have w055743 : b ≠ 0 := by
    rintro rfl
    exact hb' (dvd_zero _)
  refine ⟨dvd_mul_of_dvd_right (w565274 hb m) c, ?_⟩
  rw [hc.dvd_mul_left, w552475 (pow_ne_zero m w055743), PadicInt.valuation_pow,
    w620845 hb hb']
  omega

section w712526

variable {W : WeierstrassCurve ℤ_[p]} {i₁ i₂ i₃ i₄ i₆ n : ℕ}

private lemma w914336 (h : w022120 W i₁ i₂ i₃ i₄ i₆) (h₁ : n ≤ 2 * i₁)
    (h₂ : n ≤ i₂) : (p : ℤ_[p]) ^ n ∣ W.b₂ := by
  obtain ⟨ha₁, ha₂, -, -, -⟩ := h
  rw [b₂]
  exact dvd_add (w341958 (w565274 ha₁ 2) h₁)
    (dvd_mul_of_dvd_right (w341958 ha₂ h₂) 4)

private lemma w644397 (h : w022120 W i₁ i₂ i₃ i₄ i₆) (h₄ : n ≤ i₄)
    (h₁₃ : n ≤ i₁ + i₃) : (p : ℤ_[p]) ^ n ∣ W.b₄ := by
  obtain ⟨ha₁, -, ha₃, w350645, -⟩ := h
  rw [b₄]
  exact dvd_add (dvd_mul_of_dvd_right (w341958 w350645 h₄) 2)
    (w341958 (w396556 ha₁ ha₃) h₁₃)

private lemma w664759 (h : w022120 W i₁ i₂ i₃ i₄ i₆) (h₃ : n ≤ 2 * i₃)
    (h₆ : n ≤ i₆) : (p : ℤ_[p]) ^ n ∣ W.b₆ := by
  obtain ⟨-, -, ha₃, -, w720244⟩ := h
  rw [b₆]
  exact dvd_add (w341958 (w565274 ha₃ 2) h₃)
    (dvd_mul_of_dvd_right (w341958 w720244 h₆) 4)

private lemma w590493 (h : w022120 W i₁ i₂ i₃ i₄ i₆) (w897463 : n ≤ 2 * i₁ + i₆)
    (w326848 : n ≤ i₂ + i₆) (w278429 : n ≤ i₁ + i₃ + i₄) (h₂₃ : n ≤ i₂ + 2 * i₃) (h₄ : n ≤ 2 * i₄) :
    (p : ℤ_[p]) ^ n ∣ W.b₈ := by
  obtain ⟨ha₁, ha₂, ha₃, w350645, w720244⟩ := h
  rw [b₈, mul_assoc 4]
  refine dvd_sub (dvd_add (dvd_sub (dvd_add ?_ ?_) ?_) ?_) ?_
  · exact w341958 (w396556 (w565274 ha₁ 2) w720244) w897463
  · exact dvd_mul_of_dvd_right (w341958 (w396556 ha₂ w720244) w326848) 4
  · exact w341958 (w396556 (w396556 ha₁ ha₃) w350645) w278429
  · exact w341958 (w396556 ha₂ (w565274 ha₃ 2)) h₂₃
  · exact w341958 (w565274 w350645 2) h₄

private lemma w896934 {e f : ℕ} (h₂ : (p : ℤ_[p]) ^ (e + 1) ∣ W.b₂)
    (h₄ : (p : ℤ_[p]) ^ (f + 1) ∣ W.b₄) : (p : ℤ_[p]) ∣ W.c₄ := by
  rw [c₄]
  exact dvd_sub (dvd_pow ((dvd_pow_self _ e.succ_ne_zero).trans h₂) two_ne_zero)
    (dvd_mul_of_dvd_right ((dvd_pow_self _ f.succ_ne_zero).trans h₄) 24)

private lemma w233671.w982529 (h : w233671 W) :
    w022120 W 0 0 1 1 1 := by
  obtain ⟨h₃, h₄, h₆, -⟩ := h
  simp only [w022120, pow_zero, one_dvd, pow_one, true_and]
  exact ⟨h₃, h₄, h₆⟩

end w712526

section Discriminant

variable {W : WeierstrassCurve ℤ_[p]}

private lemma w478287 (hp : 5 ≤ p) {j e₂ e₄ e₈ : ℕ} (h₂ : (p : ℤ_[p]) ^ e₂ ∣ W.b₂)
    (h₄ : (p : ℤ_[p]) ^ e₄ ∣ W.b₄) (h₈ : (p : ℤ_[p]) ^ e₈ ∣ W.b₈)
    (h₆ : (p : ℤ_[p]) ^ j ∣ W.b₆) (w158747 : ¬ (p : ℤ_[p]) ^ (j + 1) ∣ W.b₆)
    (w885795 : 2 * j + 1 ≤ 2 * e₂ + e₈) (w677435 : 2 * j + 1 ≤ 3 * e₄) (h₂₄ : 2 * j + 1 ≤ e₂ + e₄ + j) :
    W.Δ.valuation = 2 * j := by
  have hu : IsUnit (-27 : ℤ_[p]) := (w264335 hp 0 3 (by norm_num)).neg
  obtain ⟨hx, hx'⟩ := w376482 hu h₆ w158747 2
  have hΔ : W.Δ = -27 * W.b₆ ^ 2 +
      (9 * (W.b₂ * W.b₄ * W.b₆) - W.b₂ ^ 2 * W.b₈ - 8 * W.b₄ ^ 3) := by
    rw [Δ]
    ring
  rw [hΔ]
  refine w834149 hx hx' (dvd_sub (dvd_sub ?_ ?_) ?_)
  · exact dvd_mul_of_dvd_right (w341958 (w396556 (w396556 h₂ h₄) h₆) h₂₄) 9
  · exact w341958 (w396556 (w565274 h₂ 2) h₈) w885795
  · exact dvd_mul_of_dvd_right (w341958 (w565274 h₄ 3) w677435) 8

private lemma w034646 (hp : 5 ≤ p) {j e₂ e₆ e₈ : ℕ} (h₂ : (p : ℤ_[p]) ^ e₂ ∣ W.b₂)
    (h₆ : (p : ℤ_[p]) ^ e₆ ∣ W.b₆) (h₈ : (p : ℤ_[p]) ^ e₈ ∣ W.b₈)
    (h₄ : (p : ℤ_[p]) ^ j ∣ W.b₄) (w565975 : ¬ (p : ℤ_[p]) ^ (j + 1) ∣ W.b₄)
    (w885795 : 3 * j + 1 ≤ 2 * e₂ + e₈) (w174571 : 3 * j + 1 ≤ 2 * e₆) (w326848 : 3 * j + 1 ≤ e₂ + j + e₆) :
    W.Δ.valuation = 3 * j := by
  have hu : IsUnit (-8 : ℤ_[p]) := (w264335 hp 3 0 (by norm_num)).neg
  obtain ⟨hx, hx'⟩ := w376482 hu h₄ w565975 3
  have hΔ : W.Δ = -8 * W.b₄ ^ 3 +
      (9 * (W.b₂ * W.b₄ * W.b₆) - W.b₂ ^ 2 * W.b₈ - 27 * W.b₆ ^ 2) := by
    rw [Δ]
    ring
  rw [hΔ]
  refine w834149 hx hx' (dvd_sub (dvd_sub ?_ ?_) ?_)
  · exact dvd_mul_of_dvd_right (w341958 (w396556 (w396556 h₂ h₄) h₆) w326848) 9
  · exact w341958 (w396556 (w565274 h₂ 2) h₈) w885795
  · exact dvd_mul_of_dvd_right (w341958 (w565274 h₆ 2) w174571) 27

end Discriminant

private lemma w610223 {x : ℤ_[p]} (h : (p : ℤ_[p]) ^ 3 ∣ x ^ 2) :
    (p : ℤ_[p]) ^ 2 ∣ x := by
  rcases eq_or_ne x 0 with rfl | hx
  · exact dvd_zero _
  rw [w552475 (pow_ne_zero 2 hx), PadicInt.valuation_pow] at h
  rw [w552475 hx]
  omega

section Symbols

variable {W : WeierstrassCurve ℤ_[p]}

private lemma w054819 (hp : 5 ≤ p) (hW : w727919 W .w795114) :
    (p : ℤ_[p]) ∣ W.c₄ ∧ W.Δ.valuation = 2 := by
  obtain ⟨hc, w720244⟩ := hW
  have h := hc.w982529
  have hb₂ : (p : ℤ_[p]) ^ 1 ∣ W.b₂ := by
    rw [pow_one]
    exact hc.2.2.2
  have w207071 : (p : ℤ_[p]) ^ 1 ∣ W.b₄ := w644397 h (by norm_num) (by norm_num)
  have w788767 : (p : ℤ_[p]) ^ 1 ∣ W.b₆ := w664759 h (by norm_num) (by norm_num)
  have w960011 : (p : ℤ_[p]) ^ 1 ∣ W.b₈ :=
    w590493 h (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have w596228 : ¬ (p : ℤ_[p]) ^ 2 ∣ W.b₆ := by
    rw [b₆, add_comm]
    refine w045721 ?_ (w565274 h.2.2.1 2)
    rwa [(w264335 hp 2 0 (by norm_num) : IsUnit (4 : ℤ_[p])).dvd_mul_left]
  exact ⟨w896934 hb₂ w207071, w478287 hp (j := 1) hb₂ w207071 w960011 w788767 w596228
    (by norm_num) (by norm_num) (by norm_num)⟩

private lemma w213976 (hp : 5 ≤ p) (hW : w727919 W .w832021) :
    (p : ℤ_[p]) ∣ W.c₄ ∧ W.Δ.valuation = 3 := by
  obtain ⟨hc, w720244, w730819⟩ := hW
  obtain ⟨ha₁, ha₂, ha₃, w350645, -⟩ := hc.w982529
  have h : w022120 W 0 0 1 1 2 := ⟨ha₁, ha₂, ha₃, w350645, w720244⟩
  have hb₂ : (p : ℤ_[p]) ^ 1 ∣ W.b₂ := by
    rw [pow_one]
    exact hc.2.2.2
  have w207071 : (p : ℤ_[p]) ^ 1 ∣ W.b₄ := w644397 h (by norm_num) (by norm_num)
  have w788767 : (p : ℤ_[p]) ^ 2 ∣ W.b₆ := w664759 h (by norm_num) (by norm_num)
  have w960011 : (p : ℤ_[p]) ^ 2 ∣ W.b₈ :=
    w590493 h (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have w924085 : ¬ (p : ℤ_[p]) ^ 2 ∣ W.b₄ := by
    intro h₄
    apply w730819
    rw [← (w264335 hp 2 0 (by norm_num) : IsUnit (4 : ℤ_[p])).dvd_mul_left, b_relation]
    exact dvd_sub (w396556 hb₂ w788767) (w341958 (w565274 h₄ 2) (by norm_num))
  exact ⟨w896934 hb₂ w207071, w034646 hp (j := 1) hb₂ w788767 w960011 w207071 w924085
    (by norm_num) (by norm_num) (by norm_num)⟩

private lemma w922294 (hp : 5 ≤ p) (hW : w727919 W .w312668) :
    (p : ℤ_[p]) ∣ W.c₄ ∧ W.Δ.valuation = 4 := by
  obtain ⟨hc, w720244, w960011, w596228⟩ := hW
  obtain ⟨ha₁, ha₂, ha₃, w350645, -⟩ := hc.w982529
  have h : w022120 W 0 0 1 1 2 := ⟨ha₁, ha₂, ha₃, w350645, w720244⟩
  have hb₂ : (p : ℤ_[p]) ^ 1 ∣ W.b₂ := by
    rw [pow_one]
    exact hc.2.2.2
  have w788767 : (p : ℤ_[p]) ^ 2 ∣ W.b₆ := w664759 h (by norm_num) (by norm_num)
  have w207071 : (p : ℤ_[p]) ^ 2 ∣ W.b₄ := by
    refine w610223 ?_
    rw [show W.b₄ ^ 2 = W.b₂ * W.b₆ - 4 * W.b₈ by linear_combination W.b_relation]
    exact dvd_sub (w396556 hb₂ w788767) (dvd_mul_of_dvd_right w960011 4)
  exact ⟨w896934 hb₂ w207071, w478287 hp (j := 2) hb₂ w207071 w960011 w788767 w596228
    (by norm_num) (by norm_num) (by norm_num)⟩

private lemma w354590 (hp : 5 ≤ p) (hW : w727919 W (.w401001 0)) :
    (p : ℤ_[p]) ∣ W.c₄ ∧ W.Δ.valuation = 6 := by
  obtain ⟨h, hd⟩ := hW
  obtain ⟨⟨c₁, h₁⟩, ⟨c₂, h₂⟩, ⟨c₃, h₃⟩, ⟨c₄, h₄⟩, ⟨c₆, h₆⟩⟩ := id h
  have hb₂ : (p : ℤ_[p]) ^ 1 ∣ W.b₂ := w914336 h (by norm_num) (by norm_num)
  have w207071 : (p : ℤ_[p]) ^ 1 ∣ W.b₄ := w644397 h (by norm_num) (by norm_num)
  have hcd : (p : ℤ_[p]) ^ 6 ∣ w416330 W :=
    ⟨c₂ ^ 2 * c₄ ^ 2 - 4 * c₄ ^ 3 - 4 * c₂ ^ 3 * c₆ + 18 * c₂ * c₄ * c₆ - 27 * c₆ ^ 2, by
      rw [w416330, h₂, h₄, h₆]
      ring⟩
  have w220781 : (p : ℤ_[p]) ^ 7 ∣ W.Δ - 16 * w416330 W :=
    ⟨-c₁ ^ 6 * c₆ * p ^ 2 + c₁ ^ 5 * c₃ * c₄ * p ^ 2 - c₁ ^ 4 * c₂ * c₃ ^ 2 * p ^ 2
      - 12 * c₁ ^ 4 * c₂ * c₆ * p + c₁ ^ 4 * c₄ ^ 2 * p + 8 * c₁ ^ 3 * c₂ * c₃ * c₄ * p
      + c₁ ^ 3 * c₃ ^ 3 * p ^ 2 + 36 * c₁ ^ 3 * c₃ * c₆ * p - 8 * c₁ ^ 2 * c₂ ^ 2 * c₃ ^ 2 * p
      - 48 * c₁ ^ 2 * c₂ ^ 2 * c₆ + 8 * c₁ ^ 2 * c₂ * c₄ ^ 2 - 30 * c₁ ^ 2 * c₃ ^ 2 * c₄ * p
      + 72 * c₁ ^ 2 * c₄ * c₆ + 16 * c₁ * c₂ ^ 2 * c₃ * c₄ + 36 * c₁ * c₂ * c₃ ^ 3 * p
      + 144 * c₁ * c₂ * c₃ * c₆ - 96 * c₁ * c₃ * c₄ ^ 2 - 16 * c₂ ^ 3 * c₃ ^ 2
      + 72 * c₂ * c₃ ^ 2 * c₄ - 27 * c₃ ^ 4 * p - 216 * c₃ ^ 2 * c₆, by
      rw [Δ, b₂, b₄, b₆, b₈, w416330, h₁, h₂, h₃, h₄, h₆]
      ring⟩
  obtain ⟨hx, hx'⟩ := w376482 (w264335 hp 4 0 (by norm_num) : IsUnit (16 : ℤ_[p]))
    hcd hd 1
  rw [one_mul, pow_one] at hx hx'
  rw [← add_sub_cancel (16 * w416330 W) W.Δ]
  exact ⟨w896934 hb₂ w207071, w834149 hx hx' w220781⟩

private lemma w219885 (hp : 5 ≤ p) (hW : w727919 W .w164508) :
    (p : ℤ_[p]) ∣ W.c₄ ∧ W.Δ.valuation = 8 := by
  obtain ⟨h, w596228⟩ := hW
  have hb₂ : (p : ℤ_[p]) ^ 2 ∣ W.b₂ := w914336 h (by norm_num) (by norm_num)
  have w207071 : (p : ℤ_[p]) ^ 3 ∣ W.b₄ := w644397 h (by norm_num) (by norm_num)
  have w788767 : (p : ℤ_[p]) ^ 4 ∣ W.b₆ := w664759 h (by norm_num) (by norm_num)
  have w960011 : (p : ℤ_[p]) ^ 6 ∣ W.b₈ :=
    w590493 h (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  exact ⟨w896934 hb₂ w207071, w478287 hp (j := 4) hb₂ w207071 w960011 w788767 w596228
    (by norm_num) (by norm_num) (by norm_num)⟩

private lemma w331295 (hp : 5 ≤ p) (hW : w727919 W .w254273) :
    (p : ℤ_[p]) ∣ W.c₄ ∧ W.Δ.valuation = 9 := by
  obtain ⟨h, w098079⟩ := hW
  have hb₂ : (p : ℤ_[p]) ^ 2 ∣ W.b₂ := w914336 h (by norm_num) (by norm_num)
  have w207071 : (p : ℤ_[p]) ^ 3 ∣ W.b₄ := w644397 h (by norm_num) (by norm_num)
  have w788767 : (p : ℤ_[p]) ^ 5 ∣ W.b₆ := w664759 h (by norm_num) (by norm_num)
  have w960011 : (p : ℤ_[p]) ^ 6 ∣ W.b₈ :=
    w590493 h (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have w924085 : ¬ (p : ℤ_[p]) ^ 4 ∣ W.b₄ := by
    rw [b₄]
    refine w045721 ?_ (w396556 h.1 h.2.2.1)
    rwa [(w264335 hp 1 0 (by norm_num) : IsUnit (2 : ℤ_[p])).dvd_mul_left]
  exact ⟨w896934 hb₂ w207071, w034646 hp (j := 3) hb₂ w788767 w960011 w207071 w924085
    (by norm_num) (by norm_num) (by norm_num)⟩

private lemma w291061 (hp : 5 ≤ p) (hW : w727919 W .w977806) :
    (p : ℤ_[p]) ∣ W.c₄ ∧ W.Δ.valuation = 10 := by
  obtain ⟨h, w009951⟩ := hW
  have hb₂ : (p : ℤ_[p]) ^ 2 ∣ W.b₂ := w914336 h (by norm_num) (by norm_num)
  have w207071 : (p : ℤ_[p]) ^ 4 ∣ W.b₄ := w644397 h (by norm_num) (by norm_num)
  have w788767 : (p : ℤ_[p]) ^ 5 ∣ W.b₆ := w664759 h (by norm_num) (by norm_num)
  have w960011 : (p : ℤ_[p]) ^ 7 ∣ W.b₈ :=
    w590493 h (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have w596228 : ¬ (p : ℤ_[p]) ^ 6 ∣ W.b₆ := by
    rw [b₆, add_comm]
    refine w045721 ?_ (w565274 h.2.2.1 2)
    rwa [(w264335 hp 2 0 (by norm_num) : IsUnit (4 : ℤ_[p])).dvd_mul_left]
  exact ⟨w896934 hb₂ w207071, w478287 hp (j := 5) hb₂ w207071 w960011 w788767 w596228
    (by norm_num) (by norm_num) (by norm_num)⟩

end Symbols

theorem w903856 : w129317 := by
  intro p _ hp W κ hI w591648 _ hW
  cases κ with
  | w316087 n => exact absurd rfl (hI n)
  | w795114 => exact w054819 hp hW
  | w832021 => exact w213976 hp hW
  | w312668 => exact w922294 hp hW
  | w401001 n =>
    cases n with
    | zero => exact w354590 hp hW
    | succ n => exact absurd rfl (w591648 n)
  | w164508 => exact w219885 hp hW
  | w254273 => exact w331295 hp hW
  | w977806 => exact w291061 hp hW

end w387988.w007212
