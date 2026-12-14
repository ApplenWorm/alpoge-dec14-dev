module
public import P.M60503

@[expose] public section

namespace w387988

open w007212 WeierstrassCurve

section w466295

variable {R : Type*} [CommRing R] {q x y c : R} {i j k l m : ℕ}

private lemma w542461 (h : k ≤ m + l) (hx : q ^ m ∣ x) (hy : q ^ l ∣ y) :
    q ^ k ∣ x * y :=
  (pow_dvd_pow q h).trans (pow_add q m l ▸ mul_dvd_mul hx hy)

private lemma w516197 (hx : q ^ m ∣ x ∧ ¬ q ^ (m + 1) ∣ x) (hy : q ^ (m + 1) ∣ y) :
    q ^ m ∣ x + y ∧ ¬ q ^ (m + 1) ∣ x + y :=
  ⟨dvd_add hx.1 ((pow_dvd_pow q m.le_succ).trans hy),
    fun h ↦ hx.2 (by simpa using dvd_sub h hy)⟩

private lemma w045721 (hk : m < k) (hx : q ^ m ∣ x ∧ ¬ q ^ (m + 1) ∣ x)
    (hy : q ^ (m + 1) ∣ y) : ¬ q ^ k ∣ x + y :=
  fun h ↦ (w516197 hx hy).2 ((pow_dvd_pow q hk).trans h)

private lemma w480928 (hc : IsUnit c) :
    (q ^ m ∣ c * x ∧ ¬ q ^ (m + 1) ∣ c * x) ↔ (q ^ m ∣ x ∧ ¬ q ^ (m + 1) ∣ x) := by
  rw [hc.dvd_mul_left, hc.dvd_mul_left]

private lemma w391913 :
    (q ^ m ∣ -x ∧ ¬ q ^ (m + 1) ∣ -x) ↔ (q ^ m ∣ x ∧ ¬ q ^ (m + 1) ∣ x) := by
  rw [dvd_neg, dvd_neg]

variable (W : WeierstrassCurve R)

private lemma w914336 (h₁ : q ^ i ∣ W.a₁) (h₂ : q ^ j ∣ W.a₂) (hi : k ≤ i + i) (hj : k ≤ j) :
    q ^ k ∣ W.b₂ := by
  rw [b₂, sq]
  exact dvd_add (w542461 hi h₁ h₁) (dvd_mul_of_dvd_right ((pow_dvd_pow q hj).trans h₂) 4)

private lemma w644397 (h₁ : q ^ i ∣ W.a₁) (h₃ : q ^ j ∣ W.a₃) (h₄ : q ^ l ∣ W.a₄)
    (hij : k ≤ i + j) (hl : k ≤ l) : q ^ k ∣ W.b₄ :=
  dvd_add (dvd_mul_of_dvd_right ((pow_dvd_pow q hl).trans h₄) 2) (w542461 hij h₁ h₃)

private lemma w664759 (h₃ : q ^ i ∣ W.a₃) (h₆ : q ^ j ∣ W.a₆) (hi : k ≤ i + i) (hj : k ≤ j) :
    q ^ k ∣ W.b₆ := by
  rw [b₆, sq]
  exact dvd_add (w542461 hi h₃ h₃) (dvd_mul_of_dvd_right ((pow_dvd_pow q hj).trans h₆) 4)

private lemma w590493 (hu : IsUnit (4 : R)) (h₂ : q ^ i ∣ W.b₂) (h₆ : q ^ j ∣ W.b₆)
    (h₄ : q ^ l ∣ W.b₄) (hij : k ≤ i + j) (hl : k ≤ l + l) : q ^ k ∣ W.b₈ := by
  rw [← hu.dvd_mul_left, b_relation, sq]
  exact dvd_sub (w542461 hij h₂ h₆) (w542461 hl h₄ h₄)

private lemma w650948 (hu : IsUnit (4 : R))
    (h : q ^ k ∣ W.b₂ * W.b₆ - W.b₄ ^ 2 ∧ ¬ q ^ (k + 1) ∣ W.b₂ * W.b₆ - W.b₄ ^ 2) :
    q ^ k ∣ W.b₈ ∧ ¬ q ^ (k + 1) ∣ W.b₈ := by
  rwa [← b_relation, w480928 hu] at h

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

private lemma w435749 (hq : Prime q) (hx : q ^ m ∣ x ∧ ¬ q ^ (m + 1) ∣ x) :
    q ^ (m + (m + m)) ∣ x * (x * x) ∧ ¬ q ^ (m + (m + m) + 1) ∣ x * (x * x) :=
  w056488 hq hx (w056488 hq hx hx)

end w466295

private lemma v306964 : Prime ((3 : ℕ) : ℤ_[3]) := PadicInt.prime_p

private lemma w217001 : IsUnit (2 : ℤ_[3]) := by
  have h : ¬ ((3 : ℕ) : ℤ) ∣ 2 := by norm_num
  have hu := PadicInt.isUnit_iff.2 <| le_antisymm (PadicInt.norm_le_one ((2 : ℤ) : ℤ_[3]))
    (not_lt.1 fun h' ↦ h ((PadicInt.norm_int_lt_one_iff_dvd 2).1 h'))
  simpa using hu

private lemma w935467 : IsUnit (4 : ℤ_[3]) := by
  simpa [show (4 : ℤ_[3]) = 2 ^ 2 by norm_num] using w217001.pow 2

private lemma w305393 : IsUnit (8 : ℤ_[3]) := by
  simpa [show (8 : ℤ_[3]) = 2 ^ 3 by norm_num] using w217001.pow 3

private lemma w357669 : ((3 : ℕ) : ℤ_[3]) ^ 2 ∣ 9 := ⟨1, by norm_num⟩

private lemma w067152 :
    ((3 : ℕ) : ℤ_[3]) ^ 3 ∣ 27 ∧ ¬ ((3 : ℕ) : ℤ_[3]) ^ (3 + 1) ∣ 27 := by
  rw [show (27 : ℤ_[3]) = ((3 : ℕ) : ℤ_[3]) ^ 3 * 1 by norm_num,
    w341648 v306964]
  exact ⟨dvd_mul_right _ _, v306964.not_dvd_one⟩

private lemma w234009 {x : ℤ_[3]} {m : ℕ}
    (hx : ((3 : ℕ) : ℤ_[3]) ^ m ∣ x ∧ ¬ ((3 : ℕ) : ℤ_[3]) ^ (m + 1) ∣ x) :
    ((3 : ℕ) : ℤ_[3]) ^ (3 + (m + m)) ∣ -(27 * (x * x)) ∧
      ¬ ((3 : ℕ) : ℤ_[3]) ^ (3 + (m + m) + 1) ∣ -(27 * (x * x)) :=
  w391913.2 <|
    w056488 v306964 w067152 (w056488 v306964 hx hx)

private lemma w204388 {x : ℤ_[3]} {m : ℕ}
    (hx : ((3 : ℕ) : ℤ_[3]) ^ m ∣ x ∧ ¬ ((3 : ℕ) : ℤ_[3]) ^ (m + 1) ∣ x) :
    ((3 : ℕ) : ℤ_[3]) ^ (m + (m + m)) ∣ -(8 * (x * (x * x))) ∧
      ¬ ((3 : ℕ) : ℤ_[3]) ^ (m + (m + m) + 1) ∣ -(8 * (x * (x * x))) :=
  w391913.2 <|
    (w480928 w305393).2 (w435749 v306964 hx)

private lemma w861229 {x y : ℤ_[3]} {m n : ℕ}
    (hx : ((3 : ℕ) : ℤ_[3]) ^ m ∣ x ∧ ¬ ((3 : ℕ) : ℤ_[3]) ^ (m + 1) ∣ x)
    (hy : ((3 : ℕ) : ℤ_[3]) ^ n ∣ y ∧ ¬ ((3 : ℕ) : ℤ_[3]) ^ (n + 1) ∣ y) :
    ((3 : ℕ) : ℤ_[3]) ^ (m + m + n) ∣ -(x * x * y) ∧
      ¬ ((3 : ℕ) : ℤ_[3]) ^ (m + m + n + 1) ∣ -(x * x * y) :=
  w391913.2 <|
    w056488 v306964 (w056488 v306964 hx hx) hy

private lemma w236237 {x y z : ℤ_[3]} {i j l k : ℕ} (hx : ((3 : ℕ) : ℤ_[3]) ^ i ∣ x)
    (hy : ((3 : ℕ) : ℤ_[3]) ^ j ∣ y) (hz : ((3 : ℕ) : ℤ_[3]) ^ l ∣ z) (hk : k ≤ 2 + (i + j + l)) :
    ((3 : ℕ) : ℤ_[3]) ^ k ∣ 9 * (x * y * z) :=
  w542461 hk w357669
    (w542461 le_rfl (w542461 le_rfl hx hy) hz)

private lemma w620711 {x y : ℤ_[3]} {i j k : ℕ} (hx : ((3 : ℕ) : ℤ_[3]) ^ i ∣ x)
    (hy : ((3 : ℕ) : ℤ_[3]) ^ j ∣ y) (hk : k ≤ i + i + j) :
    ((3 : ℕ) : ℤ_[3]) ^ k ∣ -(x * x * y) :=
  dvd_neg.2 (w542461 hk (w542461 le_rfl hx hx) hy)

private lemma w736477 {x : ℤ_[3]} {i k : ℕ} (hx : ((3 : ℕ) : ℤ_[3]) ^ i ∣ x)
    (hk : k ≤ i + (i + i)) : ((3 : ℕ) : ℤ_[3]) ^ k ∣ -(8 * (x * (x * x))) :=
  dvd_neg.2 (dvd_mul_of_dvd_right (w542461 hk hx (w542461 le_rfl hx hx)) 8)

private lemma w417516 {x : ℤ_[3]} {i k : ℕ} (hx : ((3 : ℕ) : ℤ_[3]) ^ i ∣ x)
    (hk : k ≤ 3 + (i + i)) : ((3 : ℕ) : ℤ_[3]) ^ k ∣ -(27 * (x * x)) :=
  dvd_neg.2 (w542461 hk w067152.1 (w542461 le_rfl hx hx))

section Discriminant

variable {R : Type*} [CommRing R] (W : WeierstrassCurve R)

private lemma w979500 : W.Δ = -(W.b₂ * W.b₂ * W.b₈) +
    (-(8 * (W.b₄ * (W.b₄ * W.b₄))) + -(27 * (W.b₆ * W.b₆)) + 9 * (W.b₂ * W.b₄ * W.b₆)) := by
  rw [Δ]
  ring

private lemma w744636 : W.Δ = -(8 * (W.b₄ * (W.b₄ * W.b₄))) +
    (-(W.b₂ * W.b₂ * W.b₈) + -(27 * (W.b₆ * W.b₆)) + 9 * (W.b₂ * W.b₄ * W.b₆)) := by
  rw [Δ]
  ring

private lemma w159295 : W.Δ = -(27 * (W.b₆ * W.b₆)) +
    (-(W.b₂ * W.b₂ * W.b₈) + -(8 * (W.b₄ * (W.b₄ * W.b₄))) + 9 * (W.b₂ * W.b₄ * W.b₆)) := by
  rw [Δ]
  ring

end Discriminant

private lemma w914105 : w638671 3 .w164508 12 := by
  rintro W ⟨⟨h₁, h₂, h₃, h₄, h₆⟩, w158747⟩
  have hb₂ := w914336 W (k := 2) h₁ h₂ (by norm_num) le_rfl
  have w207071 := w644397 W (k := 3) h₁ h₃ h₄ (by norm_num) le_rfl
  have w788767 : ((3 : ℕ) : ℤ_[3]) ^ 4 ∣ W.b₆ ∧ ¬ ((3 : ℕ) : ℤ_[3]) ^ (4 + 1) ∣ W.b₆ :=
    ⟨w664759 W h₃ h₆ (by norm_num) le_rfl, w158747⟩
  by_cases w565975 : ((3 : ℕ) : ℤ_[3]) ^ (3 + 1) ∣ W.b₄
  · by_cases h₂' : ((3 : ℕ) : ℤ_[3]) ^ (2 + 1) ∣ W.b₂
    · have w960011 := w590493 W (k := 7) w935467 h₂' w788767.1 w565975 (by norm_num) (by norm_num)
      rw [w159295]
      refine w045721 (by norm_num) (w234009 w788767)
        (dvd_add (dvd_add (w620711 h₂' w960011 ?_) (w736477 w565975 ?_))
          (w236237 h₂' w565975 w788767.1 ?_)) <;> norm_num
    · have w960011 : ((3 : ℕ) : ℤ_[3]) ^ (2 + 4) ∣ W.b₈ ∧ ¬ ((3 : ℕ) : ℤ_[3]) ^ (2 + 4 + 1) ∣ W.b₈ := by
        refine w650948 W w935467 ?_
        rw [sub_eq_add_neg, sq]
        exact w516197 (w056488 v306964 ⟨hb₂, h₂'⟩ w788767)
          (dvd_neg.2 (w542461 (by norm_num) w565975 w565975))
      rw [w979500]
      refine w045721 (by norm_num) (w861229 ⟨hb₂, h₂'⟩ w960011)
        (dvd_add (dvd_add (w736477 w565975 ?_) (w417516 w788767.1 ?_))
          (w236237 hb₂ w565975 w788767.1 ?_)) <;> norm_num
  · have w960011 := w590493 W (k := 6) w935467 hb₂ w788767.1 w207071 (by norm_num) (by norm_num)
    rw [w744636]
    refine w045721 (by norm_num) (w204388 ⟨w207071, w565975⟩)
      (dvd_add (dvd_add (w620711 hb₂ w960011 ?_) (w417516 w788767.1 ?_))
        (w236237 hb₂ w207071 w788767.1 ?_)) <;> norm_num

private lemma w134174 : w638671 3 .w254273 13 := by
  rintro W ⟨⟨h₁, h₂, h₃, h₄, h₆⟩, w565975⟩
  have hb₂ := w914336 W (k := 2) h₁ h₂ (by norm_num) le_rfl
  have w207071 : ((3 : ℕ) : ℤ_[3]) ^ 3 ∣ W.b₄ ∧ ¬ ((3 : ℕ) : ℤ_[3]) ^ (3 + 1) ∣ W.b₄ := by
    rw [b₄]
    exact w516197 ((w480928 w217001).2 ⟨h₄, w565975⟩)
      (w542461 (by norm_num) h₁ h₃)
  have w788767 := w664759 W (k := 5) h₃ h₆ (by norm_num) le_rfl
  have w960011 := w590493 W (k := 6) w935467 hb₂ w788767 w207071.1 (by norm_num) (by norm_num)
  rw [w744636]
  refine w045721 (by norm_num) (w204388 w207071)
    (dvd_add (dvd_add (w620711 hb₂ w960011 ?_) (w417516 w788767 ?_))
      (w236237 hb₂ w207071.1 w788767 ?_)) <;> norm_num

private lemma w084947 : w638671 3 .w977806 14 := by
  rintro W ⟨⟨h₁, h₂, h₃, h₄, h₆⟩, w158747⟩
  have hb₂ := w914336 W (k := 2) h₁ h₂ (by norm_num) le_rfl
  have w207071 := w644397 W (k := 4) h₁ h₃ h₄ (by norm_num) le_rfl
  have w788767 : ((3 : ℕ) : ℤ_[3]) ^ 5 ∣ W.b₆ ∧ ¬ ((3 : ℕ) : ℤ_[3]) ^ (5 + 1) ∣ W.b₆ := by
    rw [b₆, add_comm, sq]
    exact w516197 ((w480928 w935467).2 ⟨h₆, w158747⟩)
      (w542461 (by norm_num) h₃ h₃)
  by_cases h₂' : ((3 : ℕ) : ℤ_[3]) ^ (2 + 1) ∣ W.b₂
  · have w960011 := w590493 W (k := 8) w935467 h₂' w788767.1 w207071 (by norm_num) (by norm_num)
    by_cases w565975 : ((3 : ℕ) : ℤ_[3]) ^ (4 + 1) ∣ W.b₄
    · rw [w159295]
      refine w045721 (by norm_num) (w234009 w788767)
        (dvd_add (dvd_add (w620711 h₂' w960011 ?_) (w736477 w565975 ?_))
          (w236237 h₂' w565975 w788767.1 ?_)) <;> norm_num
    · rw [w744636]
      refine w045721 (by norm_num) (w204388 ⟨w207071, w565975⟩)
        (dvd_add (dvd_add (w620711 h₂' w960011 ?_) (w417516 w788767.1 ?_))
          (w236237 h₂' w207071 w788767.1 ?_)) <;> norm_num
  · have w960011 : ((3 : ℕ) : ℤ_[3]) ^ (2 + 5) ∣ W.b₈ ∧ ¬ ((3 : ℕ) : ℤ_[3]) ^ (2 + 5 + 1) ∣ W.b₈ := by
      refine w650948 W w935467 ?_
      rw [sub_eq_add_neg, sq]
      exact w516197 (w056488 v306964 ⟨hb₂, h₂'⟩ w788767)
        (dvd_neg.2 (w542461 (by norm_num) w207071 w207071))
    rw [w979500]
    refine w045721 (by norm_num) (w861229 ⟨hb₂, h₂'⟩ w960011)
      (dvd_add (dvd_add (w736477 w207071 ?_) (w417516 w788767.1 ?_))
        (w236237 hb₂ w207071 w788767.1 ?_)) <;> norm_num

theorem w256419 : w513078 :=
  ⟨w914105, w134174, w084947⟩

end w387988
