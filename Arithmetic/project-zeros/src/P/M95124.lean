module

public import P.M71440
public import P.M04769

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace w920300.v599355

open w883580 w357961 w357961.w080701 w903466 w920300.v477383 w920300.w502244 w920300.w771498

open Classical

theorem w195532 {M : Type*} [AddCommMonoid M] (F : ℕ → M) {G m : ℕ} (hG : G ≤ m)
    (h : ∀ j, G ≤ j → F j = 0) : ∑ j ∈ Finset.range m, F j = ∑ j ∈ Finset.range G, F j := by
  rw [← Finset.sum_range_add_sum_Ico F hG, Finset.sum_eq_zero (fun j hj => h j (Finset.mem_Ico.1 hj).1), add_zero]

theorem w338314 (r G : ℕ) :
    ∑ j ∈ Finset.range G, ∑ l ∈ Finset.range (r + 1), (r - (l + j)) =
      ∑ j ∈ Finset.range G, ∑ l ∈ Finset.range (r + 1), (l + j + 1 - G) := by
  rw [← Finset.sum_range_reflect (fun j => ∑ l ∈ Finset.range (r + 1), (r - (l + j))) G]
  refine Finset.sum_congr rfl fun j hj => ?_
  try dsimp only
  rw [← Finset.sum_range_reflect (fun l => r - (l + (G - 1 - j))) (r + 1)]
  refine Finset.sum_congr rfl fun l hl => ?_
  simp only [Finset.mem_range] at hj hl
  try dsimp only
  omega

theorem w541081 (r G m : ℕ) (hG : G ≤ m) :
    ∑ j ∈ Finset.range m, ∑ l ∈ Finset.range (r + 1),
      (if j < G then 5 * r + (r - (l + j)) - (l + j + 1 - G) else 0) = 5 * r * (r + 1) * G := by
  rw [w195532 _ hG]
  · have h1 : ∀ j ∈ Finset.range G, ∑ l ∈ Finset.range (r + 1),
        (if j < G then 5 * r + (r - (l + j)) - (l + j + 1 - G) else 0) =
        ∑ l ∈ Finset.range (r + 1), (5 * r + (r - (l + j)) - (l + j + 1 - G)) :=
      fun j hj => Finset.sum_congr rfl fun l _ => if_pos (Finset.mem_range.1 hj)
    rw [Finset.sum_congr rfl h1]
    have h2 : ∑ j ∈ Finset.range G, ∑ l ∈ Finset.range (r + 1), (5 * r + (r - (l + j)) - (l + j + 1 - G)) +
        ∑ j ∈ Finset.range G, ∑ l ∈ Finset.range (r + 1), (l + j + 1 - G) =
        ∑ j ∈ Finset.range G, ∑ l ∈ Finset.range (r + 1), 5 * r +
        ∑ j ∈ Finset.range G, ∑ l ∈ Finset.range (r + 1), (r - (l + j)) := by
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun l hl => ?_
      simp only [Finset.mem_range] at hj hl
      omega
    rw [w338314 r G] at h2
    have h3 : ∑ j ∈ Finset.range G, ∑ l ∈ Finset.range (r + 1), 5 * r = 5 * r * (r + 1) * G := by
      simp only [Finset.sum_const, Finset.card_range, smul_eq_mul]
      ring
    rw [h3] at h2
    exact Nat.add_right_cancel h2
  · intro j hj
    exact Finset.sum_eq_zero fun l _ => if_neg (by omega)

theorem w833490 (r : ℕ) (g : ℤ → ℕ) (l j : ℕ) (k : ℤ) :
    ((w476590 r g l j k : ℝ≥0) : ℝ) =
      ((if j < g k then 5 * r + (r - (l + j)) - (l + j + 1 - g k) else 0 : ℕ) : ℝ) / (10 * (r : ℝ)) := by
  unfold w476590
  split_ifs
  · rw [← NNReal.coe_natCast (5 * r + (r - (l + j)) - (l + j + 1 - g k))]
    congr 2
  · simp

theorem w123603 (g : ℤ → ℕ) (j : ℕ) (k : ℤ) :
    ((w189047.w225257 g j k : ℝ≥0) : ℝ) = if j < g k then 1 else 0 := by
  unfold w189047.w225257
  split_ifs <;> simp

theorem w596805 (m r : ℕ) (hr : 1 ≤ r) (g : ℤ → ℕ) (hg : ∀ k, g k ≤ m) (k : ℤ) :
    ∑ j ∈ Finset.range m, ∑ l : Fin (r + 1), ((w476590 r g l j k : ℝ≥0) : ℝ) =
      ((r : ℝ) + 1) / 2 * ∑ j ∈ Finset.range m, ((w189047.w225257 g j k : ℝ≥0) : ℝ) := by
  have hr0 : (r : ℝ) ≠ 0 := by exact_mod_cast (show r ≠ 0 by omega)
  have e1 : ∀ j, ∑ l : Fin (r + 1), ((w476590 r g l j k : ℝ≥0) : ℝ) =
      ((∑ l ∈ Finset.range (r + 1), (if j < g k then 5 * r + (r - (l + j)) - (l + j + 1 - g k) else 0) : ℕ) : ℝ) /
        (10 * (r : ℝ)) := by
    intro j
    rw [Fin.sum_univ_eq_sum_range (fun l => ((w476590 r g l j k : ℝ≥0) : ℝ)) (r + 1), Nat.cast_sum,
      Finset.sum_div]
    exact Finset.sum_congr rfl fun l _ => w833490 r g l j k
  have hA : ∑ j ∈ Finset.range m, ∑ l : Fin (r + 1), ((w476590 r g l j k : ℝ≥0) : ℝ) =
      ((5 * r * (r + 1) * g k : ℕ) : ℝ) / (10 * (r : ℝ)) := by
    rw [Finset.sum_congr rfl fun j _ => e1 j, ← Finset.sum_div, ← Nat.cast_sum, w541081 r (g k) m (hg k)]
  have hB : ∑ j ∈ Finset.range m, ((w189047.w225257 g j k : ℝ≥0) : ℝ) = (g k : ℝ) := by
    rw [w195532 _ (hg k)]
    · have h1 : ∀ j ∈ Finset.range (g k), ((w189047.w225257 g j k : ℝ≥0) : ℝ) = 1 :=
        fun j hj => by rw [w123603, if_pos (Finset.mem_range.1 hj)]
      rw [Finset.sum_congr rfl h1]
      simp
    · intro j hj
      rw [w123603, if_neg (by omega)]
  rw [hA, hB]
  push_cast
  field_simp
  ring

theorem w322896 (η : ℝ) (m r : ℕ) (hr : 1 ≤ r) (g : ℤ → ℕ) (hg : ∀ k, g k ≤ m) (k₀ k₁ : ℤ) :
    ∑ l : Fin (r + 1), w189047.wt (w476590 r g l) η m k₀ k₁ = ((r : ℝ) + 1) / 2 * w189047.wt (w189047.w225257 g) η m k₀ k₁ := by
  simp only [w189047.wt]
  calc _ = ∑ j ∈ Finset.range m, ∑ l : Fin (r + 1), ∑ k ∈ Finset.Ico k₀ k₁,
        ((w476590 r g l j k : ℝ≥0) : ℝ) * (Real.exp ((k + 1) * η) - Real.exp (k * η)) := Finset.sum_comm
    _ = ∑ j ∈ Finset.range m, ∑ k ∈ Finset.Ico k₀ k₁, ∑ l : Fin (r + 1),
        ((w476590 r g l j k : ℝ≥0) : ℝ) * (Real.exp ((k + 1) * η) - Real.exp (k * η)) :=
      Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ k ∈ Finset.Ico k₀ k₁, ∑ j ∈ Finset.range m, ∑ l : Fin (r + 1),
        ((w476590 r g l j k : ℝ≥0) : ℝ) * (Real.exp ((k + 1) * η) - Real.exp (k * η)) := Finset.sum_comm
    _ = ∑ k ∈ Finset.Ico k₀ k₁, (∑ j ∈ Finset.range m, ∑ l : Fin (r + 1), ((w476590 r g l j k : ℝ≥0) : ℝ)) *
        (Real.exp ((k + 1) * η) - Real.exp (k * η)) := by simp only [Finset.sum_mul]
    _ = ∑ k ∈ Finset.Ico k₀ k₁, (((r : ℝ) + 1) / 2 * ∑ j ∈ Finset.range m, ((w189047.w225257 g j k : ℝ≥0) : ℝ)) *
        (Real.exp ((k + 1) * η) - Real.exp (k * η)) :=
      Finset.sum_congr rfl fun k _ => by rw [w596805 m r hr g hg k]
    _ = _ := by
      simp only [Finset.mul_sum, Finset.sum_mul, mul_assoc]
      exact Finset.sum_comm

theorem w639648 (r ν b A : ℝ) (hr : 0 < r) (hA : A = max (r - ν) 0) (hb : 0 ≤ b) :
    10 * max ((5 * r + A - b) / (10 * r) - 1 / 2) 0 = max ((r - ν - b) / r) 0 := by
  have key : ∀ X : ℝ, (5 * r + X) / (10 * r) - 1 / 2 = X / (10 * r) := by
    intro X; field_simp; ring
  rcases le_total ν r with h | h
  · have hA' : A = r - ν := by rw [hA]; exact max_eq_left (by linarith)
    rw [hA', show 5 * r + (r - ν) - b = 5 * r + (r - ν - b) by ring, key]
    rcases le_total 0 (r - ν - b) with hX | hX
    · rw [max_eq_left (div_nonneg hX (by positivity)), max_eq_left (div_nonneg hX hr.le)]
      field_simp
    · rw [max_eq_right (div_nonpos_of_nonpos_of_nonneg hX (by positivity)),
        max_eq_right (div_nonpos_of_nonpos_of_nonneg hX hr.le)]
      norm_num
  · have hA' : A = 0 := by rw [hA]; exact max_eq_right (by linarith)
    rw [hA', show 5 * r + 0 - b = 5 * r + (-b) by ring, key,
      max_eq_right (div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)),
      max_eq_right (div_nonpos_of_nonpos_of_nonneg (by linarith) hr.le)]
    norm_num

theorem w939566 (a b : ℕ) : ((a - b : ℕ) : ℝ) = max ((a : ℝ) - b) 0 := by
  rcases le_total b a with h | h
  · have h' : (b : ℝ) ≤ a := by exact_mod_cast h
    rw [Nat.cast_sub h, max_eq_left (by linarith)]
  · have h' : (a : ℝ) ≤ b := by exact_mod_cast h
    rw [Nat.sub_eq_zero_of_le h, max_eq_right (by linarith)]
    simp

theorem w099911 (r : ℕ) (hr : 1 ≤ r) (g : ℤ → ℕ) (l : ℕ) (hl : l ≤ r) :
    w503295 10 (w620148 (w476590 r g l) (1 / 2)) = w515581 r g l := by
  funext j k
  simp only [w503295, w620148, w476590, w515581]
  split_ifs with hj
  · apply NNReal.eq
    have hr' : (0 : ℝ) < r := by exact_mod_cast hr
    have hb : l + j + 1 - g k ≤ 5 * r + (r - (l + j)) := by omega
    simp only [NNReal.coe_mul, NNReal.coe_sub_def, NNReal.coe_div, NNReal.coe_natCast, NNReal.coe_ofNat,
      NNReal.coe_one, Real.coe_toNNReal']
    rw [Nat.cast_sub hb]
    push_cast
    rw [w939566 r (l + j), w939566 (l + j + 1) (g k)]
    push_cast
    have := w639648 (r : ℝ) ((l : ℝ) + j) (max ((l : ℝ) + j + 1 - g k) 0) (max ((r : ℝ) - (l + j)) 0) hr'
      rfl (le_max_right _ _)
    rw [max_comm 0 ((l : ℝ) + j + 1 - g k)]
    convert this using 3 <;> ring
  · simp

end w920300.v599355
