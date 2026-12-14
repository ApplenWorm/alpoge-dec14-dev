import P.M42535

noncomputable section
namespace w439130.w165290
open Classical w439130.w469703 w439130.w057554 w439130.w559789 w208215

variable {K F : Type} [Field K] [Field F] [CharZero F] [Algebra K F] {E : Derivation K F F} {u θ η : Fin 4 → F} {δ : F → F}
variable (E u θ η δ) in
def w344057 : List F := [1, v387176 u 0, v387176 u 1, v387176 u 2, w902096 E u, v387176 u 0 * v413562 E u ^ 7, w174216 u * w101007 E u ^ 4, w174216 u * w065886 E u θ ^ 4,
  w829584 E u θ η δ, w617383 E u θ η δ 1, v387176 u 0 * w459300 E u θ η δ ^ 4, v387176 u 0 * w215611 E u 0 3 ^ 8, v387176 u 0 * w153466 E u δ ^ 8,
  w215611 E u 1 3 * w215611 E u 0 3 ^ 2 / 56, w065886 E u θ - w215611 E u 1 3 * w215611 E u 0 3 ^ 2 / 56,
  -w866551 E u θ η δ * w215611 E u 0 3 ^ 2 / 56, w459300 E u θ η δ - -w866551 E u θ η δ * w215611 E u 0 3 ^ 2 / 56,
  δ (v387176 u 0) / v387176 u 0 * w215611 E u 1 3, δ (v387176 u 1) / v387176 u 1 * w215611 E u 0 3, δ (v387176 u 1) / v387176 u 1,
  w866551 E u θ η δ / w902096 E u * w215611 E u 1 3, w215611 E u 1 3]
section
variable {σ : Type} [SetLike σ F] [SubringClass σ F] {O : σ}
variable (E u θ η δ O) in
structure w799124 : Prop extends w063846 E u θ η where
  w544493 : ∀ g ∈ O, E g ∈ O
  w396367 : ∀ g ∈ O, δ g ∈ O
  g : ∀ i, i ≠ 0 → v387176 u i ∈ O ∧ (v387176 u i)⁻¹ ∈ O
  c : ∀ i, θ i ∈ O ∧ η i ∈ O
  w550863 : (7 : F)⁻¹ ∈ O
variable (h : w799124 E u θ η δ O)
include h
omit [CharZero F] in
theorem w799124.all : ∀ i, i ≠ 0 → w215611 E u i 3 ∈ O ∧ E (w215611 E u i 3) ∈ O ∧ w398810 E u θ η δ i 3 ∈ O ∧ δ (v387176 u i) / v387176 u i ∈ O :=
  fun i hi => by
    have a : w215611 E u i 3 ∈ O := by
      rw [← h.tow063846.w330596, v407895, div_eq_mul_inv]; exact mul_mem (h.w544493 _ (h.g i hi).1) (h.g i hi).2
    exact ⟨a, h.w544493 _ a, add_mem (sub_mem (h.c i).2 (h.c 3).2) (h.w396367 _ (sub_mem a (sub_mem (h.c i).1 (h.c 3).1))),
      by rw [div_eq_mul_inv]; exact mul_mem (h.w396367 _ (h.g i hi).1) (h.g i hi).2⟩
omit [CharZero F] in
theorem w799124.w174216 : ∃ r ∈ O, w174216 u = v387176 u 0 * r :=
  ⟨_, mul_mem (h.g 1 (by decide)).1 (pow_mem (h.g 2 (by decide)).2 3), by rw [w165290.w174216]; ring⟩
theorem w799124.v930430 : ∃ β ∈ O, ∃ β' ∈ O, w065886 E u θ = w215611 E u 1 3 * (E (w215611 E u 0 3) + w215611 E u 0 3 ^ 2 / 7) + β * w215611 E u 0 3 + β' := by
  obtain ⟨_, _, -⟩ := h.all 1 (by decide)
  have := (h.c 0).1; have := (h.c 3).1; have := h.w550863
  exact ⟨12 * 7⁻¹ * w215611 E u 1 3 * (θ 0 - θ 3) - E (w215611 E u 1 3) - w215611 E u 1 3 ^ 2, by vr,
    -(6 * 7⁻¹ * w215611 E u 1 3 * (θ 0 - θ 3) ^ 2), by vr, by simp only [w065886, w101007, w059037, w603763]; ring⟩
omit [CharZero F] in
theorem w799124.v153280 : w902096 E u ∈ O ∧ w866551 E u θ η δ ∈ O ∧ ((w902096 E u)⁻¹ ∈ O → w617383 E u θ η δ 1 ∈ O) := by
  obtain ⟨_, _, _, _⟩ := h.all 1 (by decide)
  obtain ⟨_, _, _, -⟩ := h.all 2 (by decide)
  have : w866551 E u θ η δ ∈ O := by rw [w866551]; vr
  exact ⟨by rw [w902096, w059037]; vr, this, fun _ => by rw [w617383, div_eq_mul_inv (w866551 E u θ η δ)]; vr⟩
theorem w799124.w281531 (M0 : w902096 E u ≠ 0) {r r' : F} (hr : r ∈ O) (hr' : r' ∈ O) (e : δ (v413562 E u) = v413562 E u * r + r')
    (h0 : δ (v387176 u 0) / v387176 u 0 ∈ O) : ∃ β ∈ O, ∃ β' ∈ O,
      w459300 E u θ η δ = -w866551 E u θ η δ * (E (w215611 E u 0 3) + w215611 E u 0 3 ^ 2 / 7) + β * w215611 E u 0 3 + β' := by
  obtain ⟨_, _, _, -⟩ := h.all 1 (by decide)
  obtain ⟨_, _, _, -⟩ := h.all 2 (by decide)
  obtain ⟨_, _, -⟩ := h.v153280
  have := h.w550863
  obtain ⟨n, hn⟩ : ∃ n, n = r * w902096 E u - (w398810 E u θ η δ 1 3 * E (w215611 E u 2 3) - w398810 E u θ η δ 2 3 * E (w215611 E u 1 3)) +
    w902096 E u * (δ (v387176 u 0) / v387176 u 0) * 7⁻¹ := ⟨_, rfl⟩
  have : n ∈ O := by rw [hn]; vr
  refine ⟨n - w866551 E u θ η δ * (w215611 E u 2 3 - w215611 E u 1 3) * 7⁻¹, by vr, (w215611 E u 2 3 - w215611 E u 1 3) * n +
    w866551 E u θ η δ * (E (w215611 E u 1 3) - E (w215611 E u 2 3)) + r' * w902096 E u, by vr, ?_⟩
  have e1 := mul_div_cancel₀ (w866551 E u θ η δ) M0
  rw [w459300, w617383, w829584, e, hn]
  generalize w866551 E u θ η δ / w902096 E u = ρ at e1
  simp only [w866551, w059037, v413562, map_add, map_sub] at e1 ⊢
  linear_combination -(w215611 E u 0 3 - w215611 E u 1 3 + w215611 E u 2 3) * w215611 E u 0 3 / 7 * e1
theorem w799124.v456095 (h0 : v387176 u 0 ∈ O ∧ (v387176 u 0)⁻¹ ∈ O) : v387176 u 0 * v413562 E u ^ 7 ∈ O ∧ w165290.w174216 u * w101007 E u ^ 4 ∈ O ∧
    w165290.w174216 u * w065886 E u θ ^ 4 ∈ O ∧ w829584 E u θ η δ ∈ O ∧ (w902096 E u ≠ 0 → v387176 u 0 * w459300 E u θ η δ ^ 4 ∈ O) ∧
    v387176 u 0 * w215611 E u 0 3 ^ 8 ∈ O ∧ v387176 u 0 * w153466 E u δ ^ 8 ∈ O := by
  obtain ⟨_, _, _, _⟩ := h.all 1 (by decide)
  obtain ⟨_, _, _, -⟩ := h.all 2 (by decide)
  obtain ⟨_, _, -⟩ := h.v153280
  obtain ⟨r, _, e⟩ := h.w174216
  obtain ⟨b, _, b', _, e'⟩ := h.v930430
  have := h.w550863; have := h0.1
  have c : w215611 E u 0 3 ∈ O := by rw [← h.tow063846.w330596, v407895, div_eq_mul_inv]; exact mul_mem (h.w544493 _ h0.1) h0.2
  have x : δ (v387176 u 0) / v387176 u 0 ∈ O := by rw [div_eq_mul_inv]; exact mul_mem (h.w396367 _ h0.1) h0.2
  have g : v413562 E u ∈ O := by rw [v413562]; vr
  have := h.w544493 _ c; have := h.w544493 _ g; have dg := h.w396367 _ g
  refine ⟨by vr, by rw [e, w101007, w059037]; vr, by rw [e, e', div_eq_mul_inv]; vr, by rw [w829584, w059037, w059037]; vr, fun M0 => ?_, by vr,
    by rw [w153466]; vr⟩
  obtain ⟨b, _, b', _, e⟩ := h.w281531 M0 (zero_mem _) dg (by ring) x
  rw [e, div_eq_mul_inv]; vr
end

theorem v761359 {w v : Valuation F Γ} {t : F} {Y : Γ} (w573381 : w877358 K v) (ht : w875373 (v t) = 1)
    (h : w799124 E u θ η δ v.valuationSubring) (hd : ∀ g, v (δ g) ≤ v g) (hm : w875373 (v (v387176 u 0)) = (8 : ℕ))
    (w345994 : ∀ x ∈ w344057 E u θ η δ, ∀ y ∈ w344057 E u θ η δ, v y < v x → w y < w x) (w910977 : v (w902096 E u) = 1) (va : v (w215611 E u 1 3) = 1)
    (w280421 : v (v387176 u 0 * w459300 E u θ η δ ^ 4) = 1) (h2 : w 2 < 1) (w488140 : w (w902096 E u) = 1) (w354588 : w (w215611 E u 1 3) = 1)
    (hY : w 2 ≤ Y) (hz : w (v387176 u 0 * w065886 E u θ ^ 4) ≤ w 2 ^ 12) (hA : w (w617383 E u θ η δ 1) ≤ Y)
    (w513829 : w (v387176 u 0 * w153466 E u δ ^ 8) < w 2 ^ 8) : w (v387176 u 0 * w459300 E u θ η δ ^ 4) < Y ^ 4 := by
  have w586492 := h.tow063846.w586492 0
  have M0 : w902096 E u ≠ 0 := fun z => by simpa [z] using w910977
  have x0 : δ (v387176 u 0) / v387176 u 0 ∈ v.valuationSubring := by
    show v _ ≤ 1
    rw [map_div₀, div_le_one₀ (zero_lt_iff.2 (v.ne_zero_iff.2 w586492))]; exact hd _
  obtain ⟨r, hr, e⟩ := w377413 (hd (v413562 E u))
  obtain ⟨b, w747348, b', w583709, e1⟩ := h.w281531 M0 hr (zero_mem _) (by linear_combination e) x0
  obtain ⟨c, c1, c', w915672, e2⟩ := h.v930430
  have l1 := (lead w573381 ht h.w544493 w586492 hm (neg_mem h.v153280.2.1) w747348 w583709 (by rwa [h.tow063846.w330596]) (by omega)).2.2 rfl (Or.inr w280421)
  have w079641 := (lead (X := w065886 E u θ) w573381 ht h.w544493 w586492 hm va.le c1 w915672 (by rwa [h.tow063846.w330596]) (by omega)).2.2 rfl
  rw [h.tow063846.w330596] at l1 w079641
  replace w079641 := w079641 (Or.inl (by
    rw [← w280421, map_mul, map_mul, map_pow, map_pow, v.map_eq_of_sub_lt l1.1]
    simp only [map_div₀, map_mul, va, l1.2.1]))
  have w247127 := w.map_eq_of_sub_lt (w345994 _ (by simp [w344057]) _ (by simp [w344057]) l1.1)
  have w187560 := w.map_eq_of_sub_lt (w345994 _ (by simp [w344057]) _ (by simp [w344057]) w079641.1)
  have p2 : 0 < w 2 := zero_lt_iff.2 (w.ne_zero_iff.2 two_ne_zero)
  have w435855 : w 56 = w 2 ^ 3 := by
    rw [show (56 : F) = 2 ^ 3 * 7 by norm_num, map_mul, map_pow,
      w481035 (x := 7) h2 w.map_one (w741303 (r := 3) (ofNat_mem _ _) (by norm_num)), mul_one]
  have sz : ∀ α X, w X = w (α * w215611 E u 0 3 ^ 2 / 56) → w (v387176 u 0 * X ^ 4) * w 2 ^ 12 =
      w (v387176 u 0 * w215611 E u 0 3 ^ 8) * w α ^ 4 := fun α X e => by
    rw [map_mul, map_pow, e, show 12 = 3 * 4 from rfl, pow_mul, ← w435855]
    simp only [← map_pow, ← map_mul]
    congr 1; ring
  have s1 := sz _ _ w247127
  have s2 := (sz _ _ w187560).ge.trans (mul_le_mul' hz le_rfl)
  rw [w354588, one_pow, mul_one] at s2
  have w316332 : w (-w866551 E u θ η δ) = w (w866551 E u θ η δ / w902096 E u * w215611 E u 1 3) := by
    rw [Valuation.map_neg, map_mul, map_div₀, w488140, w354588, div_one, mul_one]
  have w279962 : 0 < Y ^ 4 := pow_pos (p2.trans_le hY) 4
  refine lt_of_mul_lt_mul_right (a := w 2 ^ 12) ?_ zero_le'
  rw [s1]
  rcases le_or_gt (w (-w866551 E u θ η δ)) Y with k | k
  · refine (mul_le_mul' s2 (pow_le_pow_left' k 4)).trans_lt ?_
    rw [mul_right_comm]
    exact mul_lt_mul_of_pos_right (mul_lt_of_lt_one_left w279962 (pow_lt_one₀ zero_le' h2 (by norm_num))) (pow_pos p2 12)
  · have w456038 : w (δ (v387176 u 1) / v387176 u 1) = w (w866551 E u θ η δ / w902096 E u * w215611 E u 1 3) :=
      w.map_eq_of_sub_lt (hA.trans_lt (k.trans_eq w316332))
    have w475049 : v (δ (v387176 u 1) / v387176 u 1) = 1 := le_antisymm (h.all 1 (by decide)).2.2.2 (le_of_not_gt fun z =>
      (w345994 _ (by simp [w344057]) _ (by simp [w344057]) (by
        rwa [map_mul, map_div₀ v (w866551 E u θ η δ), w910977, va, ← Valuation.map_neg v (w866551 E u θ η δ), l1.2.1, div_one, mul_one])).ne w456038)
    have w303567 : w (w153466 E u δ) = w (δ (v387176 u 1) / v387176 u 1 * w215611 E u 0 3) :=
      w.map_sub_eq_of_lt_right (w345994 _ (by simp [w344057]) _ (by simp [w344057]) (by
        rw [map_mul, map_mul, va, w475049, mul_one, one_mul]; exact lt_of_le_of_lt x0 l1.2.2))
    rw [map_mul, map_pow, w303567, map_mul, w456038, ← w316332, mul_pow, mul_left_comm, ← map_pow w (w215611 E u 0 3), ← map_mul] at w513829
    refine lt_of_lt_of_le (lt_of_pow_lt_pow_left₀ 2 zero_le' ?_) (mul_le_mul' (pow_le_pow_left' hY 4) le_rfl)
    rw [mul_pow, ← pow_mul, pow_two, mul_assoc, mul_comm _ (w _ ^ (4 * 2))]
    refine (mul_le_mul' s2 le_rfl).trans_lt ((mul_lt_mul_of_pos_left w513829 (mul_pos (pow_pos p2 12) (pow_pos p2 12))).trans_eq ?_)
    simp only [← pow_add, ← pow_mul]

theorem w656587 {κ : Type} [Field κ] {G : w265480 κ} {z P a b : κ} {t : Fin 3 → κ} (hz : z ∉ G.C) (ht : ∀ i, t i ∈ G.C ∧ t i ≠ 0)
    (e : t 0 = t 1 + t 2) (ha : a ∈ G.C) (hb : b ∈ G.C) (hP : G.H z 4 P) (h0 : b ≠ 0 ∨ a = 0 ∧ P ≠ 0)
    (h : ∀ d, G.v d z < 1 → G.v d (P + a * ((1 + t 0 * z) * (1 + t 1 * z) * (1 + t 2 * z)) + b ^ 2 * z ^ 2) ≤ G.v d z ^ 4) :
    ∃ d i, G.v d (1 + t i * z) < 1 ∧ G.v d P = 1 := by
  have two := G.two
  have c0 := (ht 0).1; have c1 := (ht 1).1; have w915672 := (ht 2).1
  have z0 := w265480.w108912 hz
  have hN : G.H z 4 (P + a * ((1 + t 0 * z) * (1 + t 1 * z) * (1 + t 2 * z)) + b ^ 2 * z ^ 2) := by hh
  obtain ⟨k, hk, w568829⟩ : ∃ k ∈ G.C, P + a * ((1 + t 0 * z) * (1 + t 1 * z) * (1 + t 2 * z)) + b ^ 2 * z ^ 2 = k * z ^ 4 := by
    refine ⟨_, G.reg _ fun d => ?_, (div_mul_cancel₀ _ (pow_ne_zero 4 z0)).symm⟩
    rw [map_div₀, map_pow, div_le_one₀ (pow_pos (zero_lt_iff.2 ((G.v d).ne_zero_iff.2 z0)) 4)]
    exact (lt_or_ge (G.v d z) 1).elim (h d) fun c => by simpa [max_eq_right c] using hN d
  by_contra no
  have key : ∀ i, k + b ^ 2 * t i ^ 2 = 0 := fun i => by
    obtain ⟨d, hd⟩ : ∃ d, G.v d (1 + t i * z) < 1 := by_contra fun c => hz (by
      have := G.C.inv_mem (G.reg (1 + t i * z)⁻¹ fun d => by
        rw [map_inv₀]; exact inv_le_one_of_one_le₀ (le_of_not_gt fun y => c ⟨d, y⟩))
      rw [inv_inv] at this
      have := mul_mem (G.C.inv_mem (ht i).1) (sub_mem this (one_mem _))
      rwa [add_sub_cancel_left, inv_mul_cancel_left₀ (ht i).2] at this)
    have w617143 : G.v d z = 1 := by
      have := (G.v d).map_one_add_of_lt hd
      rwa [show 1 + (1 + t i * z) = t i * z by c2 two, two, map_mul, w265480.v791575 (ht i).1 (ht i).2, one_mul] at this
    have r : ∀ {n x}, G.H z n x → G.v d x ≤ 1 := fun c => by simpa [w617143] using c d
    obtain ⟨y, hy, w445233⟩ : ∃ y, G.H z 2 y ∧ (1 + t 0 * z) * (1 + t 1 * z) * (1 + t 2 * z) = (1 + t i * z) * y := by
      fin_cases i
      exacts [⟨(1 + t 1 * z) * (1 + t 2 * z), by hh, mul_assoc _ _ _⟩, ⟨(1 + t 0 * z) * (1 + t 2 * z), by hh,
        show _ = (1 + t 1 * z) * _ by ring⟩, ⟨(1 + t 0 * z) * (1 + t 1 * z), by hh, mul_comm _ _⟩]
    have ci := (ht i).1
    have s1 := mul_lt_one_of_lt_of_le hd (r (show G.H z 3 (a * y + b ^ 2 * z ^ 2 * (1 + t i * z)) by hh))
    rw [← map_mul] at s1
    have s2 := (G.v d).map_add_lt ((r hP).lt_of_ne fun c => no ⟨d, i, hd, c⟩) s1
    rw [show P + (1 + t i * z) * (a * y + b ^ 2 * z ^ 2 * (1 + t i * z)) = (k + b ^ 2 * t i ^ 2) * z ^ 4 by
      c2 two, w568829 + a * w445233, map_mul, map_pow, w617143, one_pow, mul_one] at s2
    exact by_contra fun c => s2.ne (w265480.v791575 (add_mem hk (mul_mem (pow_mem hb 2) (pow_mem ci 2))) c d)
  have w277002 : b = 0 := (mul_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (show (b * t 0) ^ 2 = 0 by
    rw [e]; c2 two, key 1 + key 2))).resolve_right (ht 0).2
  obtain ⟨a0, P0⟩ := h0.resolve_left fun c => c w277002
  have := key 0
  rw [w277002] at this w568829
  rw [a0] at w568829
  exact P0 (by linear_combination w568829 + z ^ 4 * this)

end w439130.w165290
