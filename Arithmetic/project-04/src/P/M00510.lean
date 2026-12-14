module
public import P.M36332

@[expose] public section

namespace w387988.v622112

open w351061 IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix Polynomial
open scoped MatrixGroups Classical NNReal

variable {A K : Type*} [AddCommGroup A] [Field K] {N : AddSubgroup A} {g₂ g₃ : K} {X Y : A → K}

private theorem w814102 (g h x : K) :
    g ^ 3 - 27 * h ^ 2 = (27 * h - 18 * g * x) * (4 * x ^ 3 - g * x - h) +
      (6 * g * x ^ 2 - 9 * h * x - g ^ 2) * (12 * x ^ 2 - g) := by
  ring

private theorem w797202 {v : Valuation K ℝ≥0} {x : K} (hx : v (x ^ 2) ≤ 1) :
    v x ≤ 1 := by
  rwa [map_pow, pow_le_one_iff_of_nonneg zero_le two_ne_zero] at hx

private theorem w431697 (v : Valuation K ℝ≥0) (n : ℕ) : v (n : K) ≤ 1 := by
  induction n with
  | zero => simp
  | succ n ih => rw [Nat.cast_succ]; exact v.map_add_le ih (by rw [map_one])

private theorem w779807 (v : Valuation K ℝ≥0) (n : ℕ) [n.AtLeastTwo] :
    v (OfNat.ofNat n : K) ≤ 1 := by
  rw [← Nat.cast_ofNat]; exact w431697 v n

private theorem w038659 {v : Valuation K ℝ≥0} {x y : K} (hx : v x ≤ 1)
    (hy : v y ≤ 1) : v (x * y) ≤ 1 := by
  rw [map_mul]; exact mul_le_one' hx hy

private theorem w713248 {v : Valuation K ℝ≥0} {x : K} (hx : v x ≤ 1) (n : ℕ) :
    v (x ^ n) ≤ 1 := by
  rw [map_pow]; exact pow_le_one₀ zero_le hx

theorem w812824.w928725 (h : w812824 N g₂ g₃ X Y) (v : Valuation K ℝ≥0)
    (h2 : v 2 = 1) (hg₂ : v g₂ ≤ 1) (hg₃ : v g₃ ≤ 1)
    (hΔ : v (g₂ ^ 3 - 27 * g₃ ^ 2) = 1) {a : A} (ha : a ∉ N) (w536068 : a + a ∈ N) :
    v (12 * X a ^ 2 - g₂) = 1 := by
  have hx : v (X a) ≤ 1 :=
    h.v959814 v h2 hg₂ hg₃ (m := 2) (by simpa using h2) ha (by rwa [two_nsmul])
  have hP : 4 * X a ^ 3 - g₂ * X a - g₃ = 0 := by
    rw [← h.w482450 a ha, (h.w755921 a ha).2 w536068]; ring
  have hB : v (6 * g₂ * X a ^ 2 - 9 * g₃ * X a - g₂ ^ 2) ≤ 1 := by
    apply_rules [Valuation.map_add_le, Valuation.map_sub_le, w038659,
      w713248, w779807]
  have hD : v (12 * X a ^ 2 - g₂) ≤ 1 := by
    apply_rules [Valuation.map_add_le, Valuation.map_sub_le, w038659,
      w713248, w779807]
  have key := w814102 g₂ g₃ (X a)
  rw [hP, mul_zero, zero_add] at key
  refine le_antisymm hD ?_
  calc 1 = v (g₂ ^ 3 - 27 * g₃ ^ 2) := hΔ.symm
    _ = v (6 * g₂ * X a ^ 2 - 9 * g₃ * X a - g₂ ^ 2) * v (12 * X a ^ 2 - g₂) := by
      rw [key, map_mul]
    _ ≤ 1 * v (12 * X a ^ 2 - g₂) := mul_le_mul_left hB _
    _ = v (12 * X a ^ 2 - g₂) := one_mul _

theorem w812824.w520921 (h : w812824 N g₂ g₃ X Y) (v : Valuation K ℝ≥0)
    (h2 : v 2 = 1) (hg₂ : v g₂ ≤ 1) (hg₃ : v g₃ ≤ 1)
    (hΔ : v (g₂ ^ 3 - 27 * g₃ ^ 2) = 1) {m : ℕ} (hm : v (m : K) = 1) {a : A}
    (ha : a ∉ N) (w960052 : m • a ∈ N) (w536068 : a + a ∉ N) : v (Y a) = 1 := by
  have hx : v (X a) ≤ 1 := h.v959814 v h2 hg₂ hg₃ hm ha w960052
  have hx2 : v (X (a + a)) ≤ 1 :=
    h.v959814 v h2 hg₂ hg₃ hm w536068 (by rw [nsmul_add]; exact N.add_mem w960052 w960052)
  have w739633 : (2 : K) ≠ 0 := fun h0 => by simp [h0] at h2
  have h4 : (4 : K) ≠ 0 := fun h0 => by
    have : v 4 = 1 := by rw [show (4 : K) = 2 * 2 by norm_num, map_mul, h2, one_mul]
    simp [h0] at this
  have w597482 : Y a ≠ 0 := fun h0 => w536068 ((h.w755921 a ha).1 h0)
  have w459568 := h.w482450 a ha
  have w651264 : v (Y a) ≤ 1 := w797202 (by
    rw [w459568]
    apply_rules [Valuation.map_add_le, Valuation.map_sub_le, w038659,
      w713248, w779807])
  refine le_antisymm w651264 (not_lt.1 fun hlt => ?_)
  have hq : v ((12 * X a ^ 2 - g₂) / (2 * Y a)) ≤ 1 := w797202 (by
    have hsq : ((12 * X a ^ 2 - g₂) / (2 * Y a)) ^ 2 = 4 * (X (a + a) + 2 * X a) := by
      rw [(h.double a ha w536068).1]
      field_simp
      ring
    rw [hsq]
    apply_rules [Valuation.map_add_le, Valuation.map_sub_le, w038659,
      w713248, w779807])
  have w348618 : v (12 * X a ^ 2 - g₂) ≤ v (Y a) := by
    have hD : 12 * X a ^ 2 - g₂ = (12 * X a ^ 2 - g₂) / (2 * Y a) * (2 * Y a) := by
      field_simp
    rw [hD, map_mul, map_mul, h2, one_mul]
    exact mul_le_of_le_one_left zero_le hq
  have hA : v (27 * g₃ - 18 * g₂ * X a) ≤ 1 := by
    apply_rules [Valuation.map_add_le, Valuation.map_sub_le, w038659,
      w713248, w779807]
  have hB : v (6 * g₂ * X a ^ 2 - 9 * g₃ * X a - g₂ ^ 2) ≤ 1 := by
    apply_rules [Valuation.map_add_le, Valuation.map_sub_le, w038659,
      w713248, w779807]
  have h1 : v ((27 * g₃ - 18 * g₂ * X a) * (4 * X a ^ 3 - g₂ * X a - g₃)) < 1 := by
    rw [← w459568, map_mul, map_pow]
    exact lt_of_le_of_lt (mul_le_of_le_one_left zero_le hA)
      (pow_lt_one₀ zero_le hlt two_ne_zero)
  have w860464 : v ((6 * g₂ * X a ^ 2 - 9 * g₃ * X a - g₂ ^ 2) * (12 * X a ^ 2 - g₂)) < 1 := by
    rw [map_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_left zero_le hB) (lt_of_le_of_lt w348618 hlt)
  have := v.map_add_lt h1 w860464
  rw [← w814102, hΔ] at this
  exact lt_irrefl _ this

private theorem w812824.w320874 (h : w812824 N g₂ g₃ X Y) (v : Valuation K ℝ≥0)
    (h2 : v 2 = 1) (hg₂ : v g₂ ≤ 1) (hg₃ : v g₃ ≤ 1) {m : ℕ} (hm : v (m : K) = 1) {a b : A}
    (ha : a ∉ N) (hb : b ∉ N) (w960052 : m • a ∈ N) (hmb : m • b ∈ N) (hab' : a + b ∉ N)
    (w713276 : X a ≠ X b) : v (Y a - Y b) ≤ v (X a - X b) := by
  have hxa : v (X a) ≤ 1 := h.v959814 v h2 hg₂ hg₃ hm ha w960052
  have hxb : v (X b) ≤ 1 := h.v959814 v h2 hg₂ hg₃ hm hb hmb
  have hxab : v (X (a + b)) ≤ 1 :=
    h.v959814 v h2 hg₂ hg₃ hm hab' (by rw [nsmul_add]; exact N.add_mem w960052 hmb)
  have h4 : (4 : K) ≠ 0 := fun h0 => by
    have : v 4 = 1 := by rw [show (4 : K) = 2 * 2 by norm_num, map_mul, h2, one_mul]
    simp [h0] at this
  have hq : v ((Y a - Y b) / (X a - X b)) ≤ 1 := w797202 (by
    have hsq : ((Y a - Y b) / (X a - X b)) ^ 2 = 4 * (X (a + b) + X a + X b) := by
      rw [(h.add a b ha hb hab' w713276).1]
      field_simp
      ring
    rw [hsq]
    apply_rules [Valuation.map_add_le, Valuation.map_sub_le, w038659,
      w713248, w779807])
  have hD : Y a - Y b = (Y a - Y b) / (X a - X b) * (X a - X b) := by
    rw [div_mul_cancel₀ _ (sub_ne_zero.2 w713276)]
  rw [hD, map_mul]
  exact mul_le_of_le_one_left zero_le hq

theorem w812824.w649966 (h : w812824 N g₂ g₃ X Y) (v : Valuation K ℝ≥0)
    (h2 : v 2 = 1) (hg₂ : v g₂ ≤ 1) (hg₃ : v g₃ ≤ 1)
    (hΔ : v (g₂ ^ 3 - 27 * g₃ ^ 2) = 1) {m : ℕ} (hm : v (m : K) = 1) {a b : A}
    (ha : a ∉ N) (hb : b ∉ N) (w960052 : m • a ∈ N) (hmb : m • b ∈ N) (hab : a - b ∉ N)
    (hab' : a + b ∉ N) : v (X a - X b) = 1 := by
  have hxa : v (X a) ≤ 1 := h.v959814 v h2 hg₂ hg₃ hm ha w960052
  have hxb : v (X b) ≤ 1 := h.v959814 v h2 hg₂ hg₃ hm hb hmb
  have w713276 : X a ≠ X b := fun he => (h.fibre a b ha hb he).elim hab hab'
  refine le_antisymm (v.map_sub_le hxa hxb) (not_lt.1 fun hlt => ?_)
  have hnb : -b ∉ N := fun hn => hb (by simpa using N.neg_mem hn)
  obtain ⟨w876650, w515559⟩ := h.neg b hb
  have w298152 := h.w320874 v h2 hg₂ hg₃ hm ha hb w960052 hmb hab' w713276
  have w243587 := h.w320874 v h2 hg₂ hg₃ hm ha hnb w960052
    (by rw [smul_neg]; exact N.neg_mem hmb) (by rwa [← sub_eq_add_neg]) (by rwa [w876650])
  rw [w876650, w515559, sub_neg_eq_add] at w243587
  have hsum : v (Y a - Y b + (Y a + Y b)) < 1 :=
    v.map_add_lt (lt_of_le_of_lt w298152 hlt) (lt_of_le_of_lt w243587 hlt)
  have hdiff : v (Y a + Y b + (Y b - Y a)) < 1 := by
    refine v.map_add_lt (lt_of_le_of_lt w243587 hlt) ?_
    rw [v.map_sub_swap]; exact lt_of_le_of_lt w298152 hlt
  have hsum' : Y a - Y b + (Y a + Y b) = 2 * Y a := by ring
  have w380158 : Y a + Y b + (Y b - Y a) = 2 * Y b := by ring
  rw [hsum', map_mul, h2, one_mul] at hsum
  rw [w380158, map_mul, h2, one_mul] at hdiff
  have w536068 : a + a ∈ N := by
    by_contra w536068
    exact (h.w520921 v h2 hg₂ hg₃ hΔ hm ha w960052 w536068).not_lt hsum
  have h2b : b + b ∈ N := by
    by_contra h2b
    exact (h.w520921 v h2 hg₂ hg₃ hΔ hm hb hmb h2b).not_lt hdiff
  have hPa := h.w482450 a ha
  have hPb := h.w482450 b hb
  rw [(h.w755921 a ha).2 w536068] at hPa
  rw [(h.w755921 b hb).2 h2b] at hPb
  have hg : (X a - X b) * (4 * (X a ^ 2 + X a * X b + X b ^ 2) - g₂) = 0 := by
    linear_combination hPb - hPa
  have hg' := (mul_eq_zero.1 hg).resolve_left (sub_ne_zero.2 w713276)
  have hD : 12 * X a ^ 2 - g₂ = 2 * (2 * ((X a - X b) * (2 * X a + X b))) := by
    linear_combination hg'
  have hE : v (2 * X a + X b) ≤ 1 := by
    apply_rules [Valuation.map_add_le, Valuation.map_sub_le, w038659,
      w713248, w779807]
  have w313712 := h.w928725 v h2 hg₂ hg₃ hΔ ha w536068
  rw [hD, map_mul, map_mul, map_mul, h2, one_mul, one_mul] at w313712
  exact (lt_of_le_of_lt (mul_le_of_le_one_right zero_le hE) hlt).ne w313712

end w387988.v622112
