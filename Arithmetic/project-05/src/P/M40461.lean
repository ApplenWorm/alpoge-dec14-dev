module
public import P.M70210

@[expose] public section

open scoped BigOperators
noncomputable section
namespace w439130.w000119
open Finset

private theorem w954958 (d : ℝ) (hd : 1 ≤ d) (n : ℕ) :
    (d - 1) * ∑ i ∈ range (n + 1), (8 * d) ^ (i + 1) ≤ (d - 7 / 8) * (8 * d) ^ (n + 1) := by
  induction n with
  | zero => simp; nlinarith
  | succ n ih =>
    rw [sum_range_succ, mul_add]
    have hx : 0 ≤ (8 * d) ^ (n + 1) := by positivity
    have w462571 : (8 * d) ^ (n + 1 + 1) = (8 * d) ^ (n + 1) * (8 * d) := pow_succ _ _
    rw [w462571]
    nlinarith

private theorem w940624 (d K κ : ℝ) (hd : 1 ≤ d) (hK : 0 ≤ K) (hκ : 0 ≤ κ) (n : ℕ) :
    d * (K + κ) + (d - 1) * ∑ i ∈ range (n + 1), (8 * d) ^ (i + 1) * (K + κ + 1) ≤
      (8 * d) ^ (n + 1) * (K + κ + 1) * (d - 3 / 4) := by
  rw [← sum_mul]
  have hg := w954958 d hd n
  have hE : 0 ≤ K + κ + 1 := by linarith
  have hx : 8 * d ≤ (8 * d) ^ (n + 1) := le_self_pow₀ (by linarith) (by omega)
  nlinarith [mul_le_mul_of_nonneg_right hg hE, mul_le_mul_of_nonneg_right hx hE]

private theorem w354625 (s m κ d q t : ℕ) (hd : 1 ≤ d) (hq : 3 ≤ q) :
    10 * d * (2 * w182598 q m + 9 * d * q) ≤ w160667 s m κ d q t := by
  have hr : 1 ≤ w265872 q t ^ 4 := Nat.one_le_pow _ _ (by unfold w265872; positivity)
  have hE : 1 ≤ w649541 q s (w246861 s q t) m κ := by unfold w649541; omega
  have hx : 8 * d ≤ (8 * d) ^ (d + 1) := Nat.le_self_pow (by omega) _
  have hG : d ≤ w318563 d q s (w246861 s q t) m κ (d + 1) := by
    simp only [w318563]; nlinarith
  unfold w160667 w336478
  set X := w839360 s (w246861 s q t) m + w701306 q s (w246861 s q t) m
  set K' := w182598 q m
  set G := w318563 d q s (w246861 s q t) m κ (d + 1)
  set R := w265872 q t ^ 4
  have h1 : 2 * K' + 9 * d * q ≤ 10 * q * (K' + X + G) := by nlinarith
  calc 10 * d * (2 * K' + 9 * d * q) ≤ 10 * d * (10 * q * (K' + X + G)) := by gcongr
    _ = 100 * d * q * 1 * (K' + X + G) := by ring
    _ ≤ 100 * d * q * R * (K' + X + G) := by gcongr
    _ = _ := by simp only [X]; ring

private theorem w484654 (q t : ℕ) (hq : 3 ≤ q) (h o A J : ℝ) (w : w667447 (w265872 q t) → ℝ)
    (w513829 : 0 < J) (hh : 0 < h) (ho : 0 ≤ o) :
    0 ≤ w191924 q (w265872 q t) (w726179 q (w265872 q t) h o A J w) ∧
      w191924 q (w265872 q t) (w726179 q (w265872 q t) h o A J w) ≤ (h + o) / J := by
  have hr : (0 : ℝ) < w265872 q t := by unfold w265872; push_cast; positivity
  have hq' : (3 : ℝ) ≤ q := by exact_mod_cast hq
  simp only [w191924, w726179]
  simp
  refine ⟨?_, ?_⟩
  · exact Or.inl (by positivity)
  have hβ : (w265872 q t : ℝ) * ((q * h - A + o) / (w265872 q t * J)) = (q * h - A + o) / J := by
    field_simp
  rw [hβ, ← add_div, div_div, div_le_div_iff₀ (by positivity) w513829]
  nlinarith [mul_nonneg (mul_nonneg ho w513829.le) (by linarith : (0 : ℝ) ≤ q - 2)]

theorem w237917 : w876514 := by
  intro d q t s m κ h o A w hd hq hh ho w227239 _ _ j hj1 w080892
  obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have w513829 : 0 < w618599 d q m h := by unfold w618599; positivity
  obtain ⟨w187776, w683248⟩ := w484654 q t hq h o A (w618599 d q m h) w w513829 hh ho
  have hk : 10 * (d : ℝ) * (2 * (w182598 q m : ℝ) + 9 * d * q) ≤ (w160667 s m κ d q t : ℝ) := by
    exact_mod_cast w354625 s m κ d q t hd hq
  simp only [w911179, w318563, w649541]
  push_cast
  set J := w618599 d q m h with w094489
  set χ := w191924 q (w265872 q t) (w726179 q (w265872 q t) h o A J w)
  set K := (w701306 q s (w246861 s q t) m : ℝ)
  set k := (w160667 s m κ d q t : ℝ)
  have hK : 0 ≤ K := Nat.cast_nonneg _
  have hκ : (0 : ℝ) ≤ κ := Nat.cast_nonneg _
  set G := (8 * (d : ℝ)) ^ (i + 1) * (K + κ + 1)
  have hC := w940624 d K κ hd' hK hκ i
  have w819175 : 0 ≤ d * (K + κ) + (d - 1) * ∑ x ∈ range (i + 1), (8 * (d : ℝ)) ^ (x + 1) * (K + κ + 1) := by
    have : 0 ≤ ∑ x ∈ range (i + 1), (8 * (d : ℝ)) ^ (x + 1) * (K + κ + 1) :=
      sum_nonneg fun x _ => by positivity
    have : (0 : ℝ) ≤ d - 1 := by linarith
    positivity
  refine ⟨mul_nonneg w819175 w187776, ?_⟩
  have hG : 8 ≤ G := by
    have w376869 : 8 * (d : ℝ) ≤ (8 * d) ^ (i + 1) := le_self_pow₀ (by linarith) (by omega)
    have : 1 ≤ K + κ + 1 := by linarith
    nlinarith
  have w506181 : J ≤ h * k := by
    rw [w094489, w618599]
    nlinarith [mul_le_mul_of_nonneg_right hk hh.le]
  have w532320 : 0 < k := by
    have : 0 < 10 * (d : ℝ) * (2 * (w182598 q m : ℝ) + 9 * d * q) := by
      have : (3 : ℝ) ≤ q := by exact_mod_cast hq
      positivity
    linarith
  have w492424 : 1 / k ≤ h / J := by
    rw [div_le_div_iff₀ w532320 w513829]
    linarith
  have hsize : (d * (K + κ) + (d - 1) * ∑ x ∈ range (i + 1), (8 * (d : ℝ)) ^ (x + 1) * (K + κ + 1)) * χ ≤
      G * (d - 3 / 4) * ((h + o) / J) :=
    mul_le_mul hC w683248 w187776 (by nlinarith)
  have key : G * (d - 3 / 4) * (h + o) + h ≤ G * (d * (h - o)) := by
    nlinarith [mul_le_mul_of_nonneg_left w227239 (by linarith : (0 : ℝ) ≤ G), mul_nonneg (by linarith : (0 : ℝ) ≤ G) ho,
      mul_nonneg (by linarith : (0 : ℝ) ≤ G - 2) hh.le]
  calc _ ≤ G * (d - 3 / 4) * ((h + o) / J) + h / J := add_le_add hsize w492424
    _ = (G * (d - 3 / 4) * (h + o) + h) / J := by ring
    _ ≤ G * (d * (h - o)) / J := div_le_div_of_nonneg_right key w513829.le
    _ = G * (d * (h - o) / J) := by ring

end w439130.w000119
