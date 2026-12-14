module

public import P.M94712

@[expose] public section

open Set

namespace w357961

namespace w596697
variable {P : Type} {F : v412880 P} {G : w615083 P} {L : ℝ} {A B C D : P}

def w232456 (G : w615083 P) (A B C D : P) (x y : ℝ) : P := G.w281695 (G.w281695 A B x) (G.w281695 D C x) y

private theorem w325004 : (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩

theorem w551310 (w910061 : G.d B C ≤ L) (w015032 : G.d D A ≤ L) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    G.d (G.w281695 A B x) (G.w281695 D C x) ≤ L := by
  have := G.w510065 A B D C hx
  rw [G.v866139 A D] at this
  nlinarith [hx.1, hx.2]

theorem w681369 (w085426 : G.d A B ≤ L) (w910061 : G.d B C ≤ L) (cd : G.d C D ≤ L)
    (w015032 : G.d D A ≤ L) {x y x' y' : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) (hy : y ∈ Icc (0 : ℝ) 1)
    (hx' : x' ∈ Icc (0 : ℝ) 1) (hy' : y' ∈ Icc (0 : ℝ) 1) :
    G.d (w232456 G A B C D x y) (w232456 G A B C D x' y') ≤ |x - x'| * L + |y - y'| * L := by
  have h1 := G.w510065 (G.w281695 A B x) (G.w281695 D C x) (G.w281695 A B x') (G.w281695 D C x') hy
  rw [G.w517370 A B hx hx', G.w517370 D C hx hx', G.v866139 D C] at h1
  have := G.w707229 (w232456 G A B C D x y) (w232456 G A B C D x' y) (w232456 G A B C D x' y')
  simp only [w232456] at this ⊢
  have a0 := abs_nonneg (x - x')
  nlinarith [mul_le_mul_of_nonneg_left w085426 a0, mul_le_mul_of_nonneg_left cd a0, hy.1, hy.2,
    mul_le_mul_of_nonneg_left (w551310 w910061 w015032 hx') (abs_nonneg (y - y')),
    G.w517370 (G.w281695 A B x') (G.w281695 D C x') hy hy']

theorem w557447 {u v p : P} {r s h : ℝ} (hL : 0 ≤ L) (huv : L ≤ G.d u v)
    (hr : r ∈ Icc (0 : ℝ) 1) (hu : G.d u p ^ 2 ≤ L ^ 2 * (s ^ 2 + h))
    (w573381 : G.d v p ^ 2 ≤ L ^ 2 * ((1 - s) ^ 2 + h)) :
    G.d (G.w281695 u v r) p ^ 2 ≤ L ^ 2 * ((r - s) ^ 2 + h) := by
  have hc := G.v990159 hr (G.w765257 u v r hr).1 (G.w765257 u v r hr).2 p
  have h1 := sub_nonneg.2 hr.2
  nlinarith [mul_le_mul_of_nonneg_left hu h1, mul_le_mul_of_nonneg_left w573381 hr.1,
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hL huv 2) (mul_nonneg hr.1 h1)]

structure w623087 (F : v412880 P) (L : ℝ) (A B C D p : P) (ξ η : ℝ) : Prop where
  a : F.d A p ^ 2 ≤ L ^ 2 * (ξ ^ 2 + η ^ 2)
  b : F.d B p ^ 2 ≤ L ^ 2 * ((1 - ξ) ^ 2 + η ^ 2)
  c : F.d C p ^ 2 ≤ L ^ 2 * ((1 - ξ) ^ 2 + (1 - η) ^ 2)
  d : F.d D p ^ 2 ≤ L ^ 2 * (ξ ^ 2 + (1 - η) ^ 2)

private theorem w697876 {X M E z : P} {s a b c : ℝ} (hL : 0 < L) (hs : 0 ≤ s)
    (h₁ : F.d X M = s * L) (h₂ : F.d M E = 1 / 2 * L) (h₃ : F.d X E = s * L + 1 / 2 * L)
    (hM : L ^ 2 * a ≤ F.d M z ^ 2) (hE : F.d E z ^ 2 ≤ L ^ 2 * b)
    (hc : c = (2 * s + 1) * a - 2 * s * b + s * (s + 1 / 2)) : L ^ 2 * c ≤ F.d X z ^ 2 := by
  have := w391247 F h₁ h₂ h₃ z
  have : (s + 1 / 2) * F.d M z ^ 2 ≤
      1 / 2 * F.d X z ^ 2 + s * F.d E z ^ 2 - s / 2 * (s + 1 / 2) * L ^ 2 :=
    le_of_mul_le_mul_left (by linarith) hL
  subst hc
  linarith [mul_le_mul_of_nonneg_left hM (by linarith : (0 : ℝ) ≤ 2 * s + 1),
    mul_le_mul_of_nonneg_left hE hs]

namespace v036033

theorem w914816 (h : v036033 G.tov412880 L A B C D) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    G.d (G.w281695 A B x) (G.w281695 D C x) = L := by
  have h1 := G.w765257 A B x hx
  have h2 := G.w765257 D C x hx
  rw [h.w085426] at h1
  rw [G.v866139 D C, h.cd] at h2
  exact le_antisymm (w551310 h.w910061.le h.w015032.le hx) (h.w004088 hx.2 h1.1 h1.2 h2.1 h2.2)

theorem w901683 (h : v036033 G.tov412880 L A B C D) {p : P} {ξ η x y : ℝ}
    (hp : w623087 G.tov412880 L A B C D p ξ η) (hx : x ∈ Icc (0 : ℝ) 1) (hy : y ∈ Icc (0 : ℝ) 1) :
    G.d (w232456 G A B C D x y) p ^ 2 ≤ L ^ 2 * ((x - ξ) ^ 2 + (y - η) ^ 2) := by
  have hL := h.v479103
  have e1 := w557447 hL h.w085426.ge hx hp.a hp.b
  have e2 := w557447 hL (by rw [G.v866139]; exact h.cd.ge) hx hp.d hp.c
  have w694113 := w557447 (p := p) (s := η) (h := (x - ξ) ^ 2) hL (h.w914816 hx).ge hy
    (by linarith) (by linarith)
  unfold w232456
  linarith

theorem w803657 (h : v036033 F L A B C D) : w623087 F L A B C D A 0 0 := by
  constructor <;> simp [F.w471543, F.v866139 B A, F.v866139 C A, h.w085426, h.ac, h.w015032] <;> linarith

theorem w568409 (h : v036033 F L A B C D) : w623087 F L A B C D B 1 0 := by
  constructor <;> simp [F.w471543, F.v866139 C B, F.v866139 D B, h.w085426, h.w910061, h.w236842] <;> linarith

theorem w514344 (h : v036033 F L A B C D) : w623087 F L A B C D C 1 1 := by
  constructor <;> simp [F.w471543, F.v866139 D C, h.ac, h.w910061, h.cd] <;> linarith

theorem w679064 (h : v036033 F L A B C D) : w623087 F L A B C D D 0 1 := by
  constructor <;> simp [F.w471543, F.v866139 A D, h.w015032, h.w236842, h.cd] <;> linarith

theorem w702219 (h : v036033 G.tov412880 L A B C D) {x y : ℝ} (hx : x ∈ Icc (0 : ℝ) 1)
    (hy : y ∈ Icc (0 : ℝ) 1) : w623087 G.tov412880 L A B C D (w232456 G A B C D x y) x y :=
  ⟨by rw [G.v866139]; linarith [h.w901683 h.w803657 hx hy],
    by rw [G.v866139]; linarith [h.w901683 h.w568409 hx hy],
    by rw [G.v866139]; linarith [h.w901683 h.w514344 hx hy],
    by rw [G.v866139]; linarith [h.w901683 h.w679064 hx hy]⟩

private theorem w124642 {p q m : P} (hpq : F.d p q = L) (hp : F.d p m ^ 2 ≤ L ^ 2 / 4)
    (hq : F.d q m ^ 2 ≤ L ^ 2 / 4) : F.d p m = 1 / 2 * L ∧ F.d m q = (1 - 1 / 2) * L := by
  have hL : 0 ≤ L := hpq ▸ F.w147118 p q
  have h1 : F.d p m ≤ L / 2 := by nlinarith [F.w147118 p m]
  have h2 : F.d q m ≤ L / 2 := by nlinarith [F.w147118 q m]
  have := F.w707229 p m q
  rw [F.v866139 m q] at this ⊢
  constructor <;> linarith

theorem w302415 (h : v036033 G.tov412880 L A B C D) :
    L ≤ G.d (w232456 G A B C D 0 (1 / 2)) (w232456 G A B C D 1 (1 / 2)) := by
  have h0 := h.w702219 (x := 0) ⟨le_rfl, zero_le_one⟩ w325004
  have h1 := h.w702219 (x := 1) ⟨zero_le_one, le_rfl⟩ w325004
  obtain ⟨z₁, z₂⟩ := w124642 (m := w232456 G A B C D 0 (1 / 2)) h.w015032 (by linarith [h0.d])
    (by linarith [h0.a])
  obtain ⟨u₁, w188269⟩ := w124642 (m := w232456 G A B C D 1 (1 / 2)) ((G.v866139 C B).trans h.w910061)
    (by linarith [h1.c]) (by linarith [h1.b])
  exact h.v670033.v670033.v670033.w004088 (by norm_num) z₁ z₂ u₁ w188269

theorem w050154 (h : v036033 G.tov412880 L A B C D) {x x' : ℝ} (hx : x ∈ Icc (0 : ℝ) 1)
    (hx' : x' ∈ Icc (0 : ℝ) 1) :
    L ^ 2 * (x - x') ^ 2 ≤ G.d (w232456 G A B C D x (1 / 2)) (w232456 G A B C D x' (1 / 2)) ^ 2 := by
  wlog hxx : x ≤ x' generalizing x x'
  · have := this hx' hx (by linarith)
    rw [G.v866139]
    linarith
  have l1 := w681369 h.w085426.le h.w910061.le h.cd.le h.w015032.le ⟨le_rfl, zero_le_one⟩ w325004 hx
    w325004
  have w079641 := w681369 h.w085426.le h.w910061.le h.cd.le h.w015032.le hx' w325004 ⟨zero_le_one, le_rfl⟩
    w325004
  rw [abs_of_nonpos (by linarith [hx.1]), sub_self, abs_zero] at l1
  rw [abs_of_nonpos (by linarith [hx'.2]), sub_self, abs_zero] at w079641
  set S := w232456 G A B C D
  have key : (x' - x) * L ≤ G.d (S x (1 / 2)) (S x' (1 / 2)) := by
    linarith [h.w302415, G.w707229 (S 0 (1 / 2)) (S x (1 / 2)) (S 1 (1 / 2)),
      G.w707229 (S x (1 / 2)) (S x' (1 / 2)) (S 1 (1 / 2))]
  linarith [pow_le_pow_left₀ (mul_nonneg (sub_nonneg.2 hxx) h.v479103) key 2]

theorem w397350 (h : v036033 G.tov412880 L A B C D) {p : P} {ξ η x y : ℝ}
    (hp : w623087 G.tov412880 L A B C D p ξ η) (hx : x ∈ Icc (0 : ℝ) 1) (hy : y ∈ Icc (0 : ℝ) 1)
    (hmid : L ^ 2 * ((x - ξ) ^ 2 + (1 / 2 - η) ^ 2) ≤ G.d (w232456 G A B C D x (1 / 2)) p ^ 2) :
    L ^ 2 * ((x - ξ) ^ 2 + (y - η) ^ 2) ≤ G.d (w232456 G A B C D x y) p ^ 2 := by
  rcases h.v479103.eq_or_lt with hL | hL
  · rw [← hL]
    linarith [sq_nonneg (G.d (w232456 G A B C D x y) p)]
  have hd : ∀ {t t'}, t ∈ Icc (0 : ℝ) 1 → t' ∈ Icc (0 : ℝ) 1 →
      G.d (w232456 G A B C D x t) (w232456 G A B C D x t') = |t - t'| * L := fun ht ht' => by
    simp only [w232456, G.w517370 _ _ ht ht', h.w914816 hx]
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  rcases le_total y (1 / 2) with h' | h'
  · exact w697876 (s := 1 / 2 - y) hL (by linarith)
      ((hd hy w325004).trans (by rw [abs_of_nonpos (by linarith)]; ring))
      ((hd w325004 h1).trans (by rw [abs_of_nonpos (by norm_num)]; ring))
      ((hd hy h1).trans (by rw [abs_of_nonpos (by linarith)]; ring)) hmid (h.w901683 hp hx h1)
      (by ring)
  · exact w697876 (s := y - 1 / 2) hL (by linarith)
      ((hd hy w325004).trans (by rw [abs_of_nonneg (by linarith)]))
      ((hd w325004 h0).trans (by rw [abs_of_nonneg (by norm_num)]; ring))
      ((hd hy h0).trans (by rw [abs_of_nonneg (by linarith)]; ring)) hmid (h.w901683 hp hx h0)
      (by ring)

theorem w874231 (h : v036033 G.tov412880 L A B C D) {x y x' y' : ℝ} (hx : x ∈ Icc (0 : ℝ) 1)
    (hy : y ∈ Icc (0 : ℝ) 1) (hx' : x' ∈ Icc (0 : ℝ) 1) (hy' : y' ∈ Icc (0 : ℝ) 1) :
    L ^ 2 * ((x - x') ^ 2 + (y - y') ^ 2) ≤
      G.d (w232456 G A B C D x y) (w232456 G A B C D x' y') ^ 2 := by
  have h1 := h.w397350 (h.w702219 hx w325004) hx' hy'
    (by linarith [h.w050154 hx' hx])
  exact h.w397350 (h.w702219 hx' hy') hx hy (by rw [G.v866139]; linarith)

theorem w786596 (h : v036033 G.tov412880 L A B C D) {p : P} {ξ η x y : ℝ}
    (hp : w623087 G.tov412880 L A B C D p ξ η) (hξ : ξ ∈ Icc (0 : ℝ) 1) (hη : η ∈ Icc (0 : ℝ) 1)
    (hx : x ∈ Icc (0 : ℝ) 1) (hy : y ∈ Icc (0 : ℝ) 1) :
    G.d (w232456 G A B C D x y) p ^ 2 = L ^ 2 * ((x - ξ) ^ 2 + (y - η) ^ 2) := by
  refine le_antisymm (h.w901683 hp hx hy) ?_
  have hb : G.d (w232456 G A B C D ξ η) p = 0 := by
    nlinarith [G.w147118 (w232456 G A B C D ξ η) p, h.w901683 hp hξ hη]
  have t := G.w707229 (w232456 G A B C D x y) p (w232456 G A B C D ξ η)
  rw [G.v866139 p, hb] at t
  linarith [pow_le_pow_left₀ (G.w147118 _ _) t 2, h.w874231 hx hy hξ hη]

end v036033

end w596697

end w357961
