module

public import P.M63361

@[expose] public section

open Set

namespace w357961

namespace w596697
variable {P : Type}

theorem w391247 (F : v412880 P) {x c v : P} {p q : ℝ} (h₁ : F.d x c = p) (h₂ : F.d c v = q) (h : F.d x v = p + q)
    (z : P) : (p + q) * F.d c z ^ 2 ≤ q * F.d x z ^ 2 + p * F.d v z ^ 2 - p * q * (p + q) := by
  have hp : 0 ≤ p := h₁ ▸ F.w147118 _ _
  have hq : 0 ≤ q := h₂ ▸ F.w147118 _ _
  rcases (add_nonneg hp hq).eq_or_lt with h0 | h0
  · obtain rfl : p = 0 := by linarith
    obtain rfl : q = 0 := by linarith
    simp
  have hr : p / (p + q) ∈ Icc (0 : ℝ) 1 := ⟨by positivity, (div_le_one h0).2 (by linarith)⟩
  have key := F.v990159 (x := x) (v := v) (c := c) hr (by rw [h₁, h]; field_simp)
    (by rw [h₂, h]; field_simp; ring) z
  have := mul_le_mul_of_nonneg_left key h0.le
  refine this.trans_eq ?_
  rw [h]
  field_simp
  ring

structure v036033 (F : v412880 P) (L : ℝ) (A B C D : P) : Prop where
  w085426 : F.d A B = L
  w910061 : F.d B C = L
  cd : F.d C D = L
  w015032 : F.d D A = L
  ac : F.d A C ^ 2 = 2 * L ^ 2
  w236842 : F.d B D ^ 2 = 2 * L ^ 2

theorem w398231 (F : v412880 P) {L : ℝ} {A B C D : P} (w085426 : F.d A B ≤ L) (w910061 : F.d B C ≤ L)
    (cd : F.d C D ≤ L) (w015032 : F.d D A ≤ L) (h : 2 * √2 * L ≤ F.d A C + F.d B D) : v036033 F L A B C D := by
  have hL : 0 ≤ L := (F.w147118 _ _).trans w085426
  have hq := F.w098123 A B C D
  have hs : 8 * L ^ 2 ≤ (F.d A C + F.d B D) ^ 2 := by
    have := pow_le_pow_left₀ (by positivity) h 2
    rwa [mul_pow, mul_pow, Real.sq_sqrt zero_le_two, show (2 : ℝ) ^ 2 * 2 = 8 by norm_num] at this
  have h1 := pow_le_pow_left₀ (F.w147118 _ _) w085426 2
  have h2 := pow_le_pow_left₀ (F.w147118 _ _) w910061 2
  have h3 := pow_le_pow_left₀ (F.w147118 _ _) cd 2
  have h4 := pow_le_pow_left₀ (F.w147118 _ _) w015032 2
  have hd : (F.d A C - F.d B D) ^ 2 ≤ 0 := by nlinarith
  have he : F.d A C = F.d B D := sub_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm hd (sq_nonneg _)))
  rw [he] at hq hs
  have side : ∀ {s : ℝ}, 0 ≤ s → s ≤ L → L ^ 2 ≤ s ^ 2 → s = L := fun h0 h1 h2 =>
    le_antisymm h1 (le_of_sq_le_sq h2 h0)
  refine ⟨side (F.w147118 _ _) w085426 ?_, side (F.w147118 _ _) w910061 ?_, side (F.w147118 _ _) cd ?_,
    side (F.w147118 _ _) w015032 ?_, ?_, ?_⟩
  all_goals try rw [he]
  all_goals nlinarith

namespace v036033
variable {F : v412880 P} {G : w615083 P} {L : ℝ} {A B C D : P}

theorem v479103 (h : v036033 F L A B C D) : 0 ≤ L := h.w085426 ▸ F.w147118 _ _

theorem v670033 (h : v036033 F L A B C D) : v036033 F L B C D A :=
  ⟨h.w910061, h.cd, h.w015032, h.w085426, h.w236842, F.v866139 A C ▸ h.ac⟩

theorem v911530 (h : v036033 F L A B C D) : v036033 F L B A D C :=
  ⟨F.v866139 A B ▸ h.w085426, F.v866139 D A ▸ h.w015032, F.v866139 C D ▸ h.cd, F.v866139 B C ▸ h.w910061, h.w236842, h.ac⟩

theorem w506935 (h : v036033 G.tov412880 L A B C D) : L ^ 2 / 2 ≤ G.d (G.w281695 A C (1 / 2)) B ^ 2 := by
  have hr : (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  obtain ⟨h₁, h₂⟩ := G.w765257 A C _ hr
  have hD := G.v990159 hr h₁ h₂ D
  have ht := G.w707229 B (G.w281695 A C (1 / 2)) D
  rw [G.v866139 A D, h.w015032, h.cd, h.ac] at hD
  rw [G.v866139 B (G.w281695 A C (1 / 2))] at ht
  have := pow_le_pow_left₀ (G.w147118 _ _) ht 2
  rw [h.w236842] at this
  nlinarith [sq_nonneg (G.d (G.w281695 A C (1 / 2)) B - G.d (G.w281695 A C (1 / 2)) D)]

theorem w139102 (h : v036033 G.tov412880 L A B C D) {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1 / 2) :
    (1 - t) * L ≤ G.d (G.w281695 A C t) B := by
  have hr : (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have ht : t ∈ Icc (0 : ℝ) 1 := ⟨h0, by linarith⟩
  have hL := h.v479103
  rcases hL.eq_or_lt with rfl | hL'
  · simpa using G.w147118 _ _
  have he : 0 < G.d A C := by
    refine (G.w147118 _ _).lt_of_ne' fun h0 => ?_
    have := h.ac
    rw [h0] at this
    nlinarith
  have e₁ : G.d (G.w281695 A C t) (G.w281695 A C (1 / 2)) = (1 / 2 - t) * G.d A C := by
    rw [G.w517370 A C ht hr, abs_of_nonpos (by linarith), neg_sub]
  have key := w391247 G.tov412880 e₁ (G.w765257 A C _ hr).2 (by rw [(G.w765257 A C t ht).2]; ring) B
  rw [G.v866139 C B, h.w910061] at key
  have hm := mul_le_mul_of_nonneg_left h.w506935 (show 0 ≤ 1 - t by linarith)
  have w415429 : (1 - t) * G.d (G.w281695 A C (1 / 2)) B ^ 2 ≤ G.d (G.w281695 A C t) B ^ 2 / 2 + (1 / 2 - t) * L ^ 2 -
      (1 / 2 - t) * (1 - t) * G.d A C ^ 2 / 2 := le_of_mul_le_mul_left (by linarith) he
  rw [h.ac] at w415429
  refine le_of_sq_le_sq ?_ (G.w147118 _ _)
  nlinarith [sq_nonneg (t * L)]

theorem w150155 (h : v036033 G.tov412880 L A B C D) {u : P} {r : ℝ} (hr : 0 ≤ r) (h₁ : G.d A u = r * L)
    (h₂ : G.d u B = (1 - r) * L) : L ^ 2 * ((1 - r) ^ 2 + 1) ≤ G.d u C ^ 2 := by
  have hL := h.v479103
  have key : ∀ t, 0 < t → t ≤ 1 / 2 → L ^ 2 * ((1 - r) ^ 2 + 1) ≤ G.d u C ^ 2 + t * (2 * L ^ 2) := fun t h0 h1 => by
    have ht : t ∈ Icc (0 : ℝ) 1 := ⟨h0.le, by linarith⟩
    have w621878 := G.v990159 ht (G.w765257 A C t ht).1 (G.w765257 A C t ht).2 u
    have w592256 := G.w707229 (G.w281695 A C t) u B
    have hB := h.w139102 h0.le h1
    rw [h₁, h.ac, G.v866139 C u] at w621878
    have hu : (r - t) * L ≤ G.d (G.w281695 A C t) u := by linarith
    have := mul_le_mul_of_nonneg_left hu (mul_nonneg hr hL)
    refine le_of_mul_le_mul_left ?_ h0
    nlinarith [sq_nonneg (G.d (G.w281695 A C t) u - r * L)]
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have hp : 0 < 2 * L ^ 2 + 1 := by positivity
  refine (key (min (1 / 2) (ε / (2 * L ^ 2 + 1))) (by positivity) (min_le_left ..)).trans (add_le_add le_rfl ?_)
  refine (mul_le_mul_of_nonneg_right (min_le_right ..) (by positivity)).trans ?_
  rw [div_mul_eq_mul_div, div_le_iff₀ hp]
  nlinarith

theorem w004088 (h : v036033 G.tov412880 L A B C D) {z u : P} {r : ℝ} (hr : r ≤ 1) (z₁ : G.d A z = r * L)
    (z₂ : G.d z B = (1 - r) * L) (u₁ : G.d D u = r * L) (w188269 : G.d u C = (1 - r) * L) : L ≤ G.d z u := by
  have hz := h.v911530.w150155 (u := z) (r := 1 - r) (by linarith) (G.v866139 z B ▸ z₂)
    (by rw [G.v866139, z₁]; ring)
  have hu := h.v670033.v670033.w150155 (u := u) (r := 1 - r) (by linarith) (G.v866139 u C ▸ w188269)
    (by rw [G.v866139, u₁]; ring)
  have hq := G.w098123 A z u D
  rw [z₁, G.v866139 u D, u₁, h.w015032, G.v866139 A u] at hq
  refine le_of_sq_le_sq ?_ (G.w147118 _ _)
  nlinarith

end v036033

end w596697

end w357961
