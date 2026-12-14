module

public import P.M94712

@[expose] public section

open Set

namespace w357961

namespace w596697
variable {P : Type} {F : v412880 P} {G : w615083 P} {L : ℝ} {A B C D : P}

def w232456 (G : w615083 P) (A B C D : P) (x y : ℝ) : P := G.w281695 (G.w281695 A B x) (G.w281695 D C x) y

theorem w551310 (w910061 : G.d B C ≤ L) (w015032 : G.d D A ≤ L) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    G.d (G.w281695 A B x) (G.w281695 D C x) ≤ L := by
  have h := G.w510065 A B D C hx
  rw [G.v866139 A D] at h
  nlinarith [hx.1, hx.2]

theorem w681369 (w085426 : G.d A B ≤ L) (w910061 : G.d B C ≤ L) (cd : G.d C D ≤ L) (w015032 : G.d D A ≤ L)
    {x y x' y' : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) (hy : y ∈ Icc (0 : ℝ) 1) (hx' : x' ∈ Icc (0 : ℝ) 1)
    (hy' : y' ∈ Icc (0 : ℝ) 1) :
    G.d (w232456 G A B C D x y) (w232456 G A B C D x' y') ≤ |x - x'| * L + |y - y'| * L := by
  refine (G.w707229 _ (w232456 G A B C D x' y) _).trans (add_le_add ?_ ?_)
  · have h := G.w510065 (G.w281695 A B x) (G.w281695 D C x) (G.w281695 A B x') (G.w281695 D C x') hy
    rw [G.w517370 A B hx hx', G.w517370 D C hx hx', G.v866139 D C] at h
    have h₁ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left w085426 (abs_nonneg (x - x'))) (sub_nonneg.2 hy.2)
    have h₂ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left cd (abs_nonneg (x - x'))) hy.1
    unfold w232456
    linarith
  · rw [w232456, w232456, G.w517370 _ _ hy hy']
    exact mul_le_mul_of_nonneg_left (w551310 w910061 w015032 hx') (abs_nonneg _)

theorem w557447 {u v p : P} {r s h : ℝ} (hL : 0 ≤ L) (huv : L ≤ G.d u v) (hr : r ∈ Icc (0 : ℝ) 1)
    (hu : G.d u p ^ 2 ≤ L ^ 2 * (s ^ 2 + h)) (w573381 : G.d v p ^ 2 ≤ L ^ 2 * ((1 - s) ^ 2 + h)) :
    G.d (G.w281695 u v r) p ^ 2 ≤ L ^ 2 * ((r - s) ^ 2 + h) := by
  have w621878 := G.v990159 hr (G.w765257 u v r hr).1 (G.w765257 u v r hr).2 p
  have h₁ := mul_le_mul_of_nonneg_left hu (sub_nonneg.2 hr.2)
  have h₂ := mul_le_mul_of_nonneg_left w573381 hr.1
  have h₃ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hL huv 2) (mul_nonneg hr.1 (sub_nonneg.2 hr.2))
  linarith

structure w623087 (F : v412880 P) (L : ℝ) (A B C D p : P) (ξ η : ℝ) : Prop where
  a : F.d A p ^ 2 ≤ L ^ 2 * (ξ ^ 2 + η ^ 2)
  b : F.d B p ^ 2 ≤ L ^ 2 * ((1 - ξ) ^ 2 + η ^ 2)
  c : F.d C p ^ 2 ≤ L ^ 2 * ((1 - ξ) ^ 2 + (1 - η) ^ 2)
  d : F.d D p ^ 2 ≤ L ^ 2 * (ξ ^ 2 + (1 - η) ^ 2)

namespace v036033

theorem w914816 (h : v036033 G.tov412880 L A B C D) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    G.d (G.w281695 A B x) (G.w281695 D C x) = L := by
  have w685942 : G.d D C = L := G.v866139 C D ▸ h.cd
  refine le_antisymm (w551310 h.w910061.le h.w015032.le hx) (h.w004088 hx.2 ?_ ?_ ?_ ?_)
  exacts [h.w085426 ▸ (G.w765257 A B x hx).1, h.w085426 ▸ (G.w765257 A B x hx).2, w685942 ▸ (G.w765257 D C x hx).1,
    w685942 ▸ (G.w765257 D C x hx).2]

theorem w901683 (h : v036033 G.tov412880 L A B C D) {p : P} {ξ η x y : ℝ} (hp : w623087 G.tov412880 L A B C D p ξ η)
    (hx : x ∈ Icc (0 : ℝ) 1) (hy : y ∈ Icc (0 : ℝ) 1) :
    G.d (w232456 G A B C D x y) p ^ 2 ≤ L ^ 2 * ((x - ξ) ^ 2 + (y - η) ^ 2) := by
  have h₁ := w557447 h.v479103 h.w085426.ge hx hp.a hp.b
  have h₂ := w557447 h.v479103 (G.v866139 C D ▸ h.cd.ge) hx hp.d hp.c
  rw [add_comm] at h₁ h₂ ⊢
  exact w557447 h.v479103 (h.w914816 hx).ge hy h₁ h₂

theorem w803657 (h : v036033 F L A B C D) : w623087 F L A B C D A 0 0 :=
  ⟨by simp [F.w471543], by simp [F.v866139 B A, h.w085426], by rw [F.v866139, h.ac]; linarith, by simp [h.w015032]⟩

theorem w568409 (h : v036033 F L A B C D) : w623087 F L A B C D B 1 0 :=
  ⟨by simp [h.w085426], by simp [F.w471543], by simp [F.v866139 C B, h.w910061], by rw [F.v866139, h.w236842]; linarith⟩

theorem w514344 (h : v036033 F L A B C D) : w623087 F L A B C D C 1 1 :=
  ⟨by rw [h.ac]; linarith, by simp [h.w910061], by simp [F.w471543], by simp [F.v866139 D C, h.cd]⟩

theorem w679064 (h : v036033 F L A B C D) : w623087 F L A B C D D 0 1 :=
  ⟨by simp [F.v866139 A D, h.w015032], by rw [h.w236842]; linarith, by simp [h.cd], by simp [F.w471543]⟩

theorem w702219 (h : v036033 G.tov412880 L A B C D) {x y : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) (hy : y ∈ Icc (0 : ℝ) 1) :
    w623087 G.tov412880 L A B C D (w232456 G A B C D x y) x y := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> rw [G.v866139]
  · exact (h.w901683 h.w803657 hx hy).trans_eq (by ring)
  · exact (h.w901683 h.w568409 hx hy).trans_eq (by ring)
  · exact (h.w901683 h.w514344 hx hy).trans_eq (by ring)
  · exact (h.w901683 h.w679064 hx hy).trans_eq (by ring)

theorem w302415 (h : v036033 G.tov412880 L A B C D) :
    L ≤ G.d (w232456 G A B C D 0 (1 / 2)) (w232456 G A B C D 1 (1 / 2)) := by
  have hL := h.v479103
  have hm : (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hl := h.w702219 (left_mem_Icc.2 zero_le_one) hm
  have hr := h.w702219 (right_mem_Icc.2 zero_le_one) hm
  have w755921 : ∀ {u v m : P}, G.d u v = L → G.d u m ^ 2 ≤ (L / 2) ^ 2 → G.d v m ^ 2 ≤ (L / 2) ^ 2 →
      G.d u m = 1 / 2 * L ∧ G.d m v = (1 - 1 / 2) * L := fun {u v m} huv hu w573381 => by
    have h₁ := le_of_sq_le_sq hu (by positivity)
    have h₂ := le_of_sq_le_sq w573381 (by positivity)
    have h₃ := G.w707229 u m v
    rw [G.v866139 v m] at h₂
    constructor <;> linarith
  obtain ⟨l₁, l₂⟩ := w755921 h.w015032 (hl.d.trans_eq (by ring)) (hl.a.trans_eq (by ring))
  obtain ⟨r₁, r₂⟩ := w755921 (G.v866139 B C ▸ h.w910061) (hr.c.trans_eq (by ring)) (hr.b.trans_eq (by ring))
  exact h.v670033.v670033.v670033.w004088 (by norm_num) l₁ l₂ r₁ r₂

theorem w050154 (h : v036033 G.tov412880 L A B C D) {x x' : ℝ} (hx : x ∈ Icc (0 : ℝ) 1)
    (hx' : x' ∈ Icc (0 : ℝ) 1) :
    L ^ 2 * (x - x') ^ 2 ≤ G.d (w232456 G A B C D x (1 / 2)) (w232456 G A B C D x' (1 / 2)) ^ 2 := by
  wlog hle : x ≤ x' generalizing x x'
  · rw [G.v866139, ← neg_sub, neg_sq]
    exact this hx' hx (not_le.1 hle).le
  have hm : (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have h₀ := w681369 h.w085426.le h.w910061.le h.cd.le h.w015032.le (left_mem_Icc.2 zero_le_one) hm hx hm
  have h₁ := w681369 h.w085426.le h.w910061.le h.cd.le h.w015032.le hx' hm (right_mem_Icc.2 zero_le_one) hm
  rw [sub_self, abs_zero, abs_of_nonpos (by linarith [hx.1])] at h₀
  rw [sub_self, abs_zero, abs_of_nonpos (by linarith [hx'.2])] at h₁
  have t₁ := G.w707229 (w232456 G A B C D 0 (1 / 2)) (w232456 G A B C D x (1 / 2)) (w232456 G A B C D 1 (1 / 2))
  have t₂ := G.w707229 (w232456 G A B C D x (1 / 2)) (w232456 G A B C D x' (1 / 2)) (w232456 G A B C D 1 (1 / 2))
  have := pow_le_pow_left₀ (mul_nonneg h.v479103 (sub_nonneg.2 hle))
    (show L * (x' - x) ≤ G.d (w232456 G A B C D x (1 / 2)) (w232456 G A B C D x' (1 / 2)) by linarith [h.w302415]) 2
  linarith

theorem w397350 (h : v036033 G.tov412880 L A B C D) {p : P} {ξ η x y : ℝ} (hp : w623087 G.tov412880 L A B C D p ξ η)
    (hx : x ∈ Icc (0 : ℝ) 1) (hy : y ∈ Icc (0 : ℝ) 1)
    (hmid : L ^ 2 * ((x - ξ) ^ 2 + (1 / 2 - η) ^ 2) ≤ G.d (w232456 G A B C D x (1 / 2)) p ^ 2) :
    L ^ 2 * ((x - ξ) ^ 2 + (y - η) ^ 2) ≤ G.d (w232456 G A B C D x y) p ^ 2 := by
  have hm : (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have col : ∀ {s t : ℝ}, s ∈ Icc (0 : ℝ) 1 → t ∈ Icc (0 : ℝ) 1 →
      G.d (w232456 G A B C D x s) (w232456 G A B C D x t) = |s - t| * L := fun hs ht => by
    rw [w232456, w232456, G.w517370 _ _ hs ht, h.w914816 hx]
  rcases h.v479103.eq_or_lt with rfl | hL
  · simpa using sq_nonneg _
  obtain ⟨e, he, s, hs, h₁, h₂, h₃, w759487⟩ : ∃ e ∈ Icc (0 : ℝ) 1, ∃ s ≥ 0, |y - 1 / 2| = s ∧ |1 / 2 - e| = 1 / 2 ∧
      |y - e| = s + 1 / 2 ∧
      (s + 1 / 2) * (1 / 2 - η) ^ 2 = (y - η) ^ 2 / 2 + s * (e - η) ^ 2 - s * (s + 1 / 2) / 2 := by
    rcases le_total y (1 / 2) with hle | hle
    · refine ⟨1, right_mem_Icc.2 zero_le_one, 1 / 2 - y, by linarith, ?_, by norm_num, ?_, by ring⟩
      · rw [abs_of_nonpos (by linarith), neg_sub]
      · rw [abs_of_nonpos (by linarith [hy.2])]; ring
    · refine ⟨0, left_mem_Icc.2 zero_le_one, y - 1 / 2, by linarith, abs_of_nonneg (by linarith), by norm_num, ?_,
        by ring⟩
      rw [abs_of_nonneg (by linarith [hy.1])]; ring
  have key := w391247 G.tov412880 (col hy hm) (col hm he) (by rw [col hy he, h₁, h₂, h₃]; ring) p
  rw [h₁, h₂] at key
  have w415429 : (s + 1 / 2) * G.d (w232456 G A B C D x (1 / 2)) p ^ 2 ≤ G.d (w232456 G A B C D x y) p ^ 2 / 2 +
      s * G.d (w232456 G A B C D x e) p ^ 2 - s * (s + 1 / 2) * L ^ 2 / 2 := le_of_mul_le_mul_left (by linarith) hL
  have h₄ := mul_le_mul_of_nonneg_left (h.w901683 hp hx he) hs
  have h₅ := mul_le_mul_of_nonneg_left hmid (show 0 ≤ s + 1 / 2 by linarith)
  have h₆ := congrArg (L ^ 2 * ·) w759487
  beta_reduce at h₆
  linarith

theorem w874231 (h : v036033 G.tov412880 L A B C D) {x y x' y' : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) (hy : y ∈ Icc (0 : ℝ) 1)
    (hx' : x' ∈ Icc (0 : ℝ) 1) (hy' : y' ∈ Icc (0 : ℝ) 1) :
    L ^ 2 * ((x - x') ^ 2 + (y - y') ^ 2) ≤ G.d (w232456 G A B C D x y) (w232456 G A B C D x' y') ^ 2 := by
  have hm : (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  refine h.w397350 (h.w702219 hx' hy') hx hy ?_
  have := h.w397350 (h.w702219 hx hm) hx' hy' (by simpa using h.w050154 hx' hx)
  rw [G.v866139]
  linarith

theorem w786596 (h : v036033 G.tov412880 L A B C D) {p : P} {ξ η x y : ℝ} (hp : w623087 G.tov412880 L A B C D p ξ η)
    (hξ : ξ ∈ Icc (0 : ℝ) 1) (hη : η ∈ Icc (0 : ℝ) 1) (hx : x ∈ Icc (0 : ℝ) 1) (hy : y ∈ Icc (0 : ℝ) 1) :
    G.d (w232456 G A B C D x y) p ^ 2 = L ^ 2 * ((x - ξ) ^ 2 + (y - η) ^ 2) := by
  refine le_antisymm (h.w901683 hp hx hy) ((h.w874231 hx hy hξ hη).trans (pow_le_pow_left₀ (G.w147118 _ _) ?_ 2))
  have h0 : G.d (w232456 G A B C D ξ η) p = 0 :=
    pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm (by simpa using h.w901683 hp hξ hη) (sq_nonneg _))
  have := G.w707229 (w232456 G A B C D x y) p (w232456 G A B C D ξ η)
  rwa [G.v866139 p, h0, add_zero] at this

end v036033

end w596697

end w357961
