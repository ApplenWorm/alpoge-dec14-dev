module

public import P.M63361

@[expose] public section

open Set

namespace w357961

namespace w596697
variable {P : Type}

theorem w391247 (F : v412880 P) {x c v : P} {p q : ℝ} (h₁ : F.d x c = p) (h₂ : F.d c v = q)
    (h : F.d x v = p + q) (z : P) :
    (p + q) * F.d c z ^ 2 ≤ q * F.d x z ^ 2 + p * F.d v z ^ 2 - p * q * (p + q) := by
  have hp := h₁ ▸ F.w147118 x c
  have hq := h₂ ▸ F.w147118 c v
  rcases (add_nonneg hp hq).eq_or_lt with h0 | h0
  · obtain rfl : p = 0 := by linarith
    obtain rfl : q = 0 := by linarith
    simp
  have hr : p / (p + q) ∈ Icc (0 : ℝ) 1 := ⟨by positivity, div_le_one_of_le₀ (by linarith) h0.le⟩
  have k := F.v990159 (c := c) hr (by rw [h, h₁, div_mul_cancel₀ _ h0.ne'])
    (by rw [h, h₂]; field_simp; ring) z
  rw [h] at k
  calc _ ≤ (p + q) * _ := mul_le_mul_of_nonneg_left k h0.le
    _ = _ := by field_simp; ring

structure v036033 (F : v412880 P) (L : ℝ) (A B C D : P) : Prop where
  w085426 : F.d A B = L
  w910061 : F.d B C = L
  cd : F.d C D = L
  w015032 : F.d D A = L
  ac : F.d A C ^ 2 = 2 * L ^ 2
  w236842 : F.d B D ^ 2 = 2 * L ^ 2

theorem w398231 (F : v412880 P) {L : ℝ} {A B C D : P} (w085426 : F.d A B ≤ L) (w910061 : F.d B C ≤ L)
    (cd : F.d C D ≤ L) (w015032 : F.d D A ≤ L) (h : 2 * √2 * L ≤ F.d A C + F.d B D) :
    v036033 F L A B C D := by
  have q := F.w098123 A B C D
  have n := F.w147118
  have hL := (n A B).trans w085426
  have w376869 := pow_le_pow_left₀ (by positivity) h 2
  rw [mul_pow, mul_pow, Real.sq_sqrt zero_le_two] at w376869
  have s : ∀ {a b : P}, F.d a b ≤ L → F.d a b ^ 2 ≤ L ^ 2 := fun h => pow_le_pow_left₀ (n _ _) h 2
  have := s w085426; have := s w910061; have := s cd; have := s w015032
  have e : F.d A C = F.d B D := by nlinarith [sq_nonneg (F.d A C - F.d B D)]
  have ac : F.d A C ^ 2 = 2 * L ^ 2 := by rw [← e] at w376869 q; nlinarith
  have t : ∀ {a b : P}, F.d a b ≤ L → L ^ 2 ≤ F.d a b ^ 2 → F.d a b = L :=
    fun {a b} h h' => le_antisymm h (by nlinarith [n a b])
  exact ⟨t w085426 (by nlinarith), t w910061 (by nlinarith), t cd (by nlinarith), t w015032 (by nlinarith), ac,
    e ▸ ac⟩

namespace v036033
variable {F : v412880 P} {G : w615083 P} {L : ℝ} {A B C D : P}

theorem v479103 (h : v036033 F L A B C D) : 0 ≤ L := h.w085426 ▸ F.w147118 A B

theorem v670033 (h : v036033 F L A B C D) : v036033 F L B C D A :=
  ⟨h.w910061, h.cd, h.w015032, h.w085426, h.w236842, F.v866139 A C ▸ h.ac⟩

theorem v911530 (h : v036033 F L A B C D) : v036033 F L B A D C :=
  ⟨F.v866139 A B ▸ h.w085426, F.v866139 D A ▸ h.w015032, F.v866139 C D ▸ h.cd, F.v866139 B C ▸ h.w910061, h.w236842, h.ac⟩

private theorem v080706 : (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩

theorem w506935 (h : v036033 G.tov412880 L A B C D) : L ^ 2 / 2 ≤ G.d (G.w281695 A C (1 / 2)) B ^ 2 := by
  obtain ⟨h₁, h₂⟩ := G.w765257 A C _ v080706
  have k := G.v990159 v080706 h₁ h₂ D
  rw [G.v866139 A D, h.w015032, h.cd, h.ac] at k
  have t := pow_le_pow_left₀ (G.w147118 _ _) (G.w707229 B (G.w281695 A C (1 / 2)) D) 2
  rw [h.w236842, G.v866139 B] at t
  nlinarith [sq_nonneg (G.d (G.w281695 A C (1 / 2)) B - G.d (G.w281695 A C (1 / 2)) D)]

theorem w139102 (h : v036033 G.tov412880 L A B C D) {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1 / 2) :
    (1 - t) * L ≤ G.d (G.w281695 A C t) B := by
  rcases h.v479103.eq_or_lt with hL | hL
  · rw [← hL, mul_zero]; exact G.w147118 _ _
  have hs : 0 < G.d A C := by nlinarith [h.ac, G.w147118 A C]
  have ht : t ∈ Icc (0 : ℝ) 1 := ⟨h0, by linarith⟩
  have e := G.w517370 A C ht v080706
  rw [abs_of_nonpos (by linarith)] at e
  have k := w391247 G.tov412880 e (G.w765257 A C _ v080706).2 (by rw [(G.w765257 A C t ht).2]; ring) B
  rw [G.v866139 C B, h.w910061] at k
  have k' : (1 - t) * G.d (G.w281695 A C (1 / 2)) B ^ 2 ≤ G.d (G.w281695 A C t) B ^ 2 / 2
      + (1 / 2 - t) * L ^ 2 - (1 / 2 - t) * (1 - t) * (G.d A C ^ 2 / 2) :=
    le_of_mul_le_mul_left (by linarith) hs
  rw [h.ac] at k'
  have := mul_le_mul_of_nonneg_left h.w506935 (by linarith : (0 : ℝ) ≤ 1 - t)
  have : ((1 - t) * L) ^ 2 ≤ G.d (G.w281695 A C t) B ^ 2 := by nlinarith [sq_nonneg (t * L)]
  nlinarith [G.w147118 (G.w281695 A C t) B, mul_nonneg (by linarith : (0 : ℝ) ≤ 1 - t) hL.le]

theorem w150155 (h : v036033 G.tov412880 L A B C D) {u : P} {r : ℝ} (hr : 0 ≤ r)
    (h₁ : G.d A u = r * L) (h₂ : G.d u B = (1 - r) * L) :
    L ^ 2 * ((1 - r) ^ 2 + 1) ≤ G.d u C ^ 2 := by
  have hL := h.v479103
  have key : ∀ t : ℝ, 0 < t → t ≤ 1 / 2 →
      L ^ 2 * ((1 - r) ^ 2 + 1) ≤ G.d u C ^ 2 + t * (2 * L ^ 2) := by
    intro t t0 t1
    have ht : t ∈ Icc (0 : ℝ) 1 := ⟨t0.le, by linarith⟩
    obtain ⟨e₁, e₂⟩ := G.w765257 A C t ht
    have c := G.v990159 ht e₁ e₂ u
    rw [h₁, h.ac, G.v866139 C u] at c
    have w881442 := G.w707229 (G.w281695 A C t) u B
    rw [h₂] at w881442
    have w := mul_le_mul_of_nonneg_left (by linarith [h.w139102 t0.le t1] :
      (r - t) * L ≤ G.d (G.w281695 A C t) u) (mul_nonneg hr hL)
    refine le_of_mul_le_mul_left ?_ t0
    nlinarith [sq_nonneg (G.d (G.w281695 A C t) u - r * L)]
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have hd : 0 < 2 * L ^ 2 + 1 := by positivity
  have t0 : 0 < min (1 / 2) (ε / (2 * L ^ 2 + 1)) := lt_min (by norm_num) (div_pos hε hd)
  have := (le_div_iff₀ hd).1 (min_le_right (1 / 2 : ℝ) (ε / (2 * L ^ 2 + 1)))
  nlinarith [key _ t0 (min_le_left _ _)]

theorem w004088 (h : v036033 G.tov412880 L A B C D) {z u : P} {r : ℝ} (hr : r ≤ 1)
    (z₁ : G.d A z = r * L) (z₂ : G.d z B = (1 - r) * L) (u₁ : G.d D u = r * L)
    (w188269 : G.d u C = (1 - r) * L) : L ≤ G.d z u := by
  have c₁ := h.v911530.w150155 (u := z) (r := 1 - r) (by linarith) (by rw [G.v866139, z₂])
    (by rw [G.v866139, z₁]; ring)
  have c₂ := h.v670033.v670033.w150155 (u := u) (r := 1 - r) (by linarith) (by rw [G.v866139, w188269])
    (by rw [G.v866139, u₁]; ring)
  have q := G.w098123 A z u D
  rw [z₁, G.v866139 u D, u₁, h.w015032, G.v866139 A u] at q
  have : L ^ 2 ≤ G.d z u ^ 2 := by nlinarith
  nlinarith [G.w147118 z u, h.v479103]

end v036033

end w596697

end w357961
