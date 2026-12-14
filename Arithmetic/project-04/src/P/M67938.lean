module
public import P.M81398

@[expose] public section

namespace w387988.v622112

open w351061 IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix Polynomial
open scoped MatrixGroups Classical NNReal

variable {A K : Type*} [AddCommGroup A] [Field K] {N : AddSubgroup A} {g₂ g₃ : K} {X Y : A → K}

private theorem w378201 {xa w698452 w862646 lam nu α β : K}
    (hQ : 4 * xa ^ 3 - g₂ * xa - g₃ = (lam * xa + nu) ^ 2)
    (hq : 4 * (xa ^ 2 + xa * w698452 + w698452 ^ 2) - lam ^ 2 * (xa + w698452) - (g₂ + 2 * lam * nu) = 0)
    (hx3 : 4 * (xa + w698452 + w862646) = lam ^ 2) (hαβ : α + β * lam = 0) (w947932 : β * nu = 1) :
    4 - g₂ * α ^ 2 - g₃ * α ^ 3 =
        4 * (β * (lam * xa + nu)) * (β * (lam * w698452 + nu)) * (β * (lam * w862646 + nu)) ∧
      -2 * g₂ * α * β - 3 * g₃ * α ^ 2 * β =
        -4 * β * (xa * (β * (lam * w698452 + nu)) * (β * (lam * w862646 + nu)) +
          (β * (lam * xa + nu)) * w698452 * (β * (lam * w862646 + nu)) +
          (β * (lam * xa + nu)) * (β * (lam * w698452 + nu)) * w862646) := by
  have h2 : g₂ + 2 * lam * nu = -4 * (xa * w698452 + xa * w862646 + w698452 * w862646) := by
    linear_combination (-1) * hq + (xa + w698452) * hx3
  have h3 : g₃ + nu ^ 2 = 4 * xa * w698452 * w862646 := by linear_combination xa ^ 2 * hx3 - xa * h2 - hQ
  have hl : lam + nu * α = 0 := by linear_combination nu * hαβ - lam * w947932
  have hy : ∀ x, β * (lam * x + nu) = 1 - α * x := fun x => by linear_combination x * hαβ + w947932
  rw [hy, hy, hy]
  constructor
  · linear_combination α * hx3 - α ^ 2 * h2 - α ^ 3 * h3 + α * (lam + nu * α) * hl
  · linear_combination β * hx3 - 2 * α * β * h2 - 3 * α ^ 2 * β * h3 + β * (lam + 3 * nu * α) * hl

private theorem w232968 (v : Valuation K ℝ≥0) (h2 : v 2 = 1)
    (hg₂ : v g₂ ≤ 1) (hg₃ : v g₃ ≤ 1) {x y : K} (hc : y ^ 2 = 4 * x ^ 3 - g₂ * x - g₃)
    (hx : 1 < v x) : y ≠ 0 ∧ 0 < v (x / y) ∧ v (x / y) < 1 ∧ v (1 / y) = v (x / y) ^ 3 := by
  have h4 : v 4 = 1 := by
    rw [show (4 : K) = 2 * 2 by norm_num, map_mul, h2, one_mul]
  have hx3 : v x < v x ^ 3 := lt_self_pow₀ hx (by norm_num)
  have w740289 : v (g₂ * x + g₃) < v (4 * x ^ 3) := by
    rw [map_mul, map_pow, h4, one_mul]
    refine lt_of_le_of_lt (v.map_add_le ?_ ?_) hx3
    · rw [map_mul]; exact mul_le_of_le_one_left (by positivity) hg₂
    · exact hg₃.trans hx.le
  have hy2 : v y ^ 2 = v x ^ 3 := by
    rw [← map_pow, hc, show 4 * x ^ 3 - g₂ * x - g₃ = 4 * x ^ 3 - (g₂ * x + g₃) by ring,
      v.map_sub_eq_of_lt_left w740289, map_mul, map_pow, h4, one_mul]
  have hx0 : 0 < v x := zero_lt_one.trans hx
  have hw : 0 < v y := by
    rcases (show (0 : ℝ≥0) ≤ v y by positivity).lt_or_eq with h | h
    · exact h
    · rw [← h] at hy2; rw [zero_pow two_ne_zero] at hy2; exact absurd hy2.symm (pow_pos hx0 3).ne'
  have hy0 : y ≠ 0 := (v.ne_zero_iff).1 hw.ne'
  refine ⟨hy0, ?_, ?_, ?_⟩
  · rw [map_div₀]; exact div_pos hx0 hw
  · rw [map_div₀, div_lt_one hw]
    have : v x ^ 2 < v y ^ 2 := by rw [hy2]; exact pow_lt_pow_right₀ hx (by norm_num)
    exact lt_of_pow_lt_pow_left₀ 2 (by positivity) this
  · rw [map_div₀, map_div₀, map_one, div_pow, ← hy2]
    field_simp

private theorem w699350 (v : Valuation K ℝ≥0) (h2 : v 2 = 1)
    (hg₂ : v g₂ ≤ 1) (hg₃ : v g₃ ≤ 1) {w537118 w026888 w582664 ub : K} {m : ℝ≥0} (hm : m < 1)
    (hsa : v w537118 ≤ m) (w718680 : v w582664 ≤ m) (hua : v w026888 ≤ m ^ 3) (w108786 : v ub ≤ m ^ 3) :
    v (1 + g₂ * w582664 * (w026888 + ub) + g₃ * (w026888 ^ 2 + w026888 * ub + ub ^ 2)) = 1 ∧
      v (4 * (w537118 ^ 2 + w537118 * w582664 + w582664 ^ 2) - g₂ * w026888 ^ 2) ≤ m ^ 2 := by
  have hm1 : m ≤ 1 := hm.le
  have w078760 : m ^ 3 ≤ m := pow_le_of_le_one (by positivity) hm1 (by norm_num)
  have w110145 : v w026888 ≤ m := hua.trans w078760
  have w122337 : v ub ≤ m := w108786.trans w078760
  have h4 : v 4 = 1 := by
    rw [show (4 : K) = 2 * 2 by norm_num, map_mul, h2, one_mul]
  have hmm : m * m ≤ m := mul_le_of_le_one_left (by positivity) hm1
  have prod : ∀ x y, v x ≤ m → v y ≤ m → v (x * y) ≤ m * m := fun x y hx hy => by
    rw [map_mul]; exact mul_le_mul' hx hy
  constructor
  · rw [add_assoc]
    apply v.map_one_add_of_lt
    refine lt_of_le_of_lt (v.map_add_le ?_ ?_) hm
    · rw [map_mul, map_mul]
      calc v g₂ * v w582664 * v (w026888 + ub) ≤ 1 * m * m := by
            gcongr
            exact v.map_add_le w110145 w122337
        _ ≤ m := by rw [one_mul]; exact hmm
    · rw [map_mul]
      calc v g₃ * v (w026888 ^ 2 + w026888 * ub + ub ^ 2) ≤ 1 * m := by
            gcongr
            rw [sq, sq]
            exact v.map_add_le (v.map_add_le ((prod _ _ w110145 w110145).trans hmm)
              ((prod _ _ w110145 w122337).trans hmm)) ((prod _ _ w122337 w122337).trans hmm)
        _ = m := one_mul m
  · refine v.map_sub_le ?_ ?_
    · rw [map_mul, h4, one_mul, sq w537118, sq w582664, sq m]
      exact v.map_add_le (v.map_add_le (prod _ _ hsa hsa) (prod _ _ hsa w718680)) (prod _ _ w718680 w718680)
    · rw [map_mul, map_pow]
      calc v g₂ * v w026888 ^ 2 ≤ 1 * (m ^ 3) ^ 2 := by gcongr
        _ ≤ m ^ 2 := by
          rw [one_mul, ← pow_mul]
          exact pow_le_pow_of_le_one (by positivity)     hm1 (by norm_num)

private theorem w885773 (v : Valuation K ℝ≥0) (h2 : v 2 = 1)
    (hg₂ : v g₂ ≤ 1) (hg₃ : v g₃ ≤ 1) {xa w680947 w698452 yb w862646 w501625 lam nu α β : K} {m : ℝ≥0} (hm0 : 0 < m)
    (hm : m < 1) (hα : v α ≤ m ^ 2) (hβ : v β ≤ m ^ 3) (hya : w680947 ≠ 0) (hyb : yb ≠ 0)
    (hca : w680947 ^ 2 = 4 * xa ^ 3 - g₂ * xa - g₃) (hc3 : w501625 ^ 2 = 4 * w862646 ^ 3 - g₂ * w862646 - g₃)
    (w817816 : w680947 = lam * xa + nu) (w099323 : yb = lam * w698452 + nu) (w625366 : w501625 = -(lam * w862646 + nu))
    (hq : 4 * (xa ^ 2 + xa * w698452 + w698452 ^ 2) - lam ^ 2 * (xa + w698452) - (g₂ + 2 * lam * nu) = 0)
    (hx3 : w862646 = lam ^ 2 / 4 - xa - w698452) (hαβ : α + β * lam = 0) (w947932 : β * nu = 1) :
    1 < v w862646 ∧ v (w862646 / w501625 - xa / w680947 - w698452 / yb) < m := by
  have h4 : v 4 = 1 := by
    rw [show (4 : K) = 2 * 2 by norm_num, map_mul, h2, one_mul]
  have w560937 : (4 : K) ≠ 0 := fun h => by rw [h, map_zero] at h4; exact zero_ne_one h4
  have hQ : 4 * xa ^ 3 - g₂ * xa - g₃ = (lam * xa + nu) ^ 2 := by rw [← w817816, hca]
  have w462001 : 4 * (xa + w698452 + w862646) = lam ^ 2 := by rw [hx3]; field_simp; ring
  obtain ⟨hA, hB⟩ := w378201 hQ hq w462001 hαβ w947932
  rw [← w817816, ← w099323] at hA hB
  have hm1 : m ≤ 1 := hm.le
  have hα1 : v α < 1 := hα.trans_lt (pow_lt_one₀ (by positivity) hm (by norm_num))
  have w195375 : v β < 1 := hβ.trans_lt (pow_lt_one₀ (by positivity) hm (by norm_num))
  have w057364 : v (4 - g₂ * α ^ 2 - g₃ * α ^ 3) = 1 := by
    rw [show 4 - g₂ * α ^ 2 - g₃ * α ^ 3 = 4 - (g₂ * α ^ 2 + g₃ * α ^ 3) by ring,
      v.map_sub_eq_of_lt_left, h4]
    rw [h4]
    refine v.map_add_lt ?_ ?_ <;> rw [map_mul, map_pow]
    · exact lt_of_le_of_lt (mul_le_of_le_one_left (by positivity) hg₂)
        (pow_lt_one₀ (by positivity) hα1 (by norm_num))
    · exact lt_of_le_of_lt (mul_le_of_le_one_left (by positivity) hg₃)
        (pow_lt_one₀ (by positivity) hα1 (by norm_num))
  have w671926 : 4 - g₂ * α ^ 2 - g₃ * α ^ 3 ≠ 0 := fun h => by
    rw [h, map_zero] at w057364; exact zero_ne_one w057364
  have w722886 : lam * w862646 + nu ≠ 0 := fun h => by rw [h, mul_zero, mul_zero] at hA; exact w671926 hA
  have w814361 : β ≠ 0 := fun h => by rw [h, zero_mul] at w947932; exact zero_ne_one w947932
  have w706694 : β * (lam * w862646 + nu) = 1 - α * w862646 := by linear_combination w862646 * hαβ + w947932
  constructor
  · by_contra hle
    push Not at hle
    have hv1 : v (β * (lam * w862646 + nu)) = 1 := by
      rw [w706694]
      apply v.map_one_sub_of_lt
      rw [map_mul]
      exact lt_of_le_of_lt (mul_le_of_le_one_right (by positivity) hle) hα1
    have hvy : v (lam * w862646 + nu) ≤ 1 := by
      rw [← sq_le_one_iff₀ (by positivity), ← map_pow, ← neg_sq, ← w625366, hc3]
      refine v.map_sub_le (v.map_sub_le ?_ ?_) hg₃
      · rw [map_mul, map_pow, h4, one_mul]; exact pow_le_one₀ (by positivity) hle
      · rw [map_mul]; exact mul_le_one' hg₂ hle
    rw [map_mul] at hv1
    have : v β * v (lam * w862646 + nu) < 1 :=
      lt_of_le_of_lt (mul_le_of_le_one_right (by positivity) hvy) w195375
    exact this.ne hv1
  · have key : w862646 / w501625 - xa / w680947 - w698452 / yb = (-2 * g₂ * α * β - 3 * g₃ * α ^ 2 * β) /
        (4 - g₂ * α ^ 2 - g₃ * α ^ 3) := by
      rw [eq_div_iff w671926, hA, hB, w625366]
      generalize lam * w862646 + nu = y at w722886 ⊢
      field_simp
      ring
    rw [key, map_div₀, w057364, div_one]
    have h3 : v 3 ≤ 1 := by
      rw [show (3 : K) = 2 + 1 by norm_num]
      exact v.map_add_le h2.le (map_one v).le
    calc v (-2 * g₂ * α * β - 3 * g₃ * α ^ 2 * β) = v (β * α * (-(2 * g₂) - 3 * g₃ * α)) := by
          congr 1; ring
      _ ≤ m ^ 3 * m ^ 2 * 1 := by
          rw [map_mul, map_mul]
          gcongr
          refine v.map_sub_le ?_ ?_
          · rw [v.map_neg, map_mul, h2, one_mul]; exact hg₂
          · rw [map_mul, map_mul]
            exact mul_le_one' (mul_le_one' h3 hg₃) hα1.le
      _ = m ^ 5 := by ring
      _ < m := pow_lt_self_of_lt_one₀ hm0 hm (by norm_num)

private theorem w968679 (v : Valuation K ℝ≥0) (h2 : v 2 = 1)
    (hg₂ : v g₂ ≤ 1) (hg₃ : v g₃ ≤ 1) {xa w680947 w698452 yb : K} {m : ℝ≥0} (hm : m < 1) (hya : w680947 ≠ 0)
    (hyb : yb ≠ 0) (hca : w680947 ^ 2 = 4 * xa ^ 3 - g₂ * xa - g₃)
    (hcb : yb ^ 2 = 4 * w698452 ^ 3 - g₂ * w698452 - g₃)
    (hsa : v (xa / w680947) ≤ m) (w718680 : v (w698452 / yb) ≤ m) (hua : v (1 / w680947) ≤ m ^ 3)
    (w108786 : v (1 / yb) ≤ m ^ 3) :
    ∃ α β, v α ≤ m ^ 2 ∧ v β ≤ m ^ 3 ∧ α * xa + β * w680947 = 1 ∧ α * w698452 + β * yb = 1 ∧
      (xa = w698452 → w680947 = yb → α + β * ((12 * xa ^ 2 - g₂) / (2 * w680947)) = 0) := by
  obtain ⟨w537118, w163346⟩ : ∃ s, s = xa / w680947 := ⟨_, rfl⟩
  obtain ⟨w582664, w330606⟩ : ∃ s, s = w698452 / yb := ⟨_, rfl⟩
  obtain ⟨w026888, w020251⟩ : ∃ u, u = 1 / w680947 := ⟨_, rfl⟩
  obtain ⟨ub, w978320⟩ : ∃ u, u = 1 / yb := ⟨_, rfl⟩
  rw [← w163346] at hsa
  rw [← w330606] at w718680
  rw [← w020251] at hua
  rw [← w978320] at w108786
  obtain ⟨hD, hN⟩ := w699350 v h2 hg₂ hg₃ hm hsa w718680 hua w108786
  obtain ⟨D, w527052⟩ : ∃ D, D = 1 + g₂ * w582664 * (w026888 + ub) + g₃ * (w026888 ^ 2 + w026888 * ub + ub ^ 2) :=
    ⟨_, rfl⟩
  obtain ⟨N, w204067⟩ : ∃ N, N = 4 * (w537118 ^ 2 + w537118 * w582664 + w582664 ^ 2) - g₂ * w026888 ^ 2 := ⟨_, rfl⟩
  rw [← w527052] at hD
  rw [← w204067] at hN
  have w739633 : (2 : K) ≠ 0 := fun h => by rw [h, map_zero] at h2; exact zero_ne_one h2
  have hD0 : D ≠ 0 := fun h => by rw [h, map_zero] at hD; exact zero_ne_one hD
  have w533637 : N / D * D = N := div_mul_cancel₀ N hD0
  have w580794 : w026888 = 4 * w537118 ^ 3 - g₂ * w537118 * w026888 ^ 2 - g₃ * w026888 ^ 3 := by
    subst w163346 w020251
    field_simp
    linear_combination hca
  have hsub : ub = 4 * w582664 ^ 3 - g₂ * w582664 * ub ^ 2 - g₃ * ub ^ 3 := by
    subst w330606 w978320
    field_simp
    linear_combination hcb
  have w461813 : (N / D * (w537118 - w582664) - (w026888 - ub)) * D = 0 := by
    rw [w527052, w204067] at w533637 ⊢
    linear_combination (w537118 - w582664) * w533637 - w580794 + hsub
  have hla : N / D * xa + (w026888 - N / D * w537118) * w680947 = 1 := by
    subst w163346 w020251
    field_simp
    ring
  refine ⟨N / D, w026888 - N / D * w537118, ?_, ?_, hla, ?_, ?_⟩
  · rw [map_div₀, hD, div_one]; exact hN
  · refine v.map_sub_le hua ?_
    rw [map_mul, map_div₀, hD, div_one]
    exact (mul_le_mul' hN hsa).trans_eq (by ring)
  · have hc := (mul_eq_zero.1 w461813).resolve_right hD0
    have w122337 : ub = N / D * w582664 + (w026888 - N / D * w537118) := by linear_combination hc
    rw [w330606, w978320] at w122337
    calc N / D * w698452 + (w026888 - N / D * w537118) * yb = (N / D * (w698452 / yb) + (w026888 - N / D * w537118)) * yb := by
          field_simp
      _ = 1 := by rw [← w122337]; field_simp
  · intro hx hy
    subst hx hy
    have e1 : (N / D + (w026888 - N / D * w537118) * ((12 * xa ^ 2 - g₂) / (2 * w680947))) * D =
        N * (1 - w537118 * ((12 * xa ^ 2 - g₂) / (2 * w680947))) +
          D * w026888 * ((12 * xa ^ 2 - g₂) / (2 * w680947)) := by
      linear_combination (1 - w537118 * ((12 * xa ^ 2 - g₂) / (2 * w680947))) * w533637
    have e2 : N * (1 - w537118 * ((12 * xa ^ 2 - g₂) / (2 * w680947))) +
        D * w026888 * ((12 * xa ^ 2 - g₂) / (2 * w680947)) = 0 := by
      subst w204067 w527052 w163346 w330606 w020251 w978320
      field_simp
      linear_combination (36 * xa ^ 2 - 3 * g₂) * hca
    rw [e2] at e1
    exact (mul_eq_zero.1 e1).resolve_right hD0

theorem w812824.w518956 (h : w812824 N g₂ g₃ X Y) (v : Valuation K ℝ≥0) (h2 : v 2 = 1)
    (hg₂ : v g₂ ≤ 1) (hg₃ : v g₃ ≤ 1) {a b : A} (ha : a ∉ N) (hb : b ∉ N) (hab : a + b ∉ N)
    (w093696 : 1 < v (X a)) (w755456 : 1 < v (X b)) :
    1 < v (X (a + b)) ∧ v (X (a + b) / Y (a + b) - X a / Y a - X b / Y b) <
      max (v (X a / Y a)) (v (X b / Y b)) := by
  have hca := h.w482450 a ha
  have hcb := h.w482450 b hb
  obtain ⟨hya, w388943, w583986, hua⟩ := w232968 v h2 hg₂ hg₃ hca w093696
  obtain ⟨hyb, w990466, w898209, w108786⟩ := w232968 v h2 hg₂ hg₃ hcb w755456
  have hm0 : 0 < max (v (X a / Y a)) (v (X b / Y b)) := lt_max_of_lt_left w388943
  have hm1 : max (v (X a / Y a)) (v (X b / Y b)) < 1 := max_lt w583986 w898209
  have hsa := le_max_left (v (X a / Y a)) (v (X b / Y b))
  have w718680 := le_max_right (v (X a / Y a)) (v (X b / Y b))
  have w110145 : v (1 / Y a) ≤ (max (v (X a / Y a)) (v (X b / Y b))) ^ 3 := by
    rw [hua]; exact pow_le_pow_left₀ (by positivity) hsa 3
  have w122337 : v (1 / Y b) ≤ (max (v (X a / Y a)) (v (X b / Y b))) ^ 3 := by
    rw [w108786]; exact pow_le_pow_left₀ (by positivity) w718680 3
  obtain ⟨α, β, hα, hβ, hla, hlb, htan⟩ :=
    w968679 v h2 hg₂ hg₃ hm1 hya hyb hca hcb hsa w718680 w110145 w122337
  have w739633 : (2 : K) ≠ 0 := fun h => by rw [h, map_zero] at h2; exact zero_ne_one h2
  obtain ⟨lam, nu, w817816, w099323, w625366, hq, hx3, hαβ, w947932⟩ : ∃ lam nu, Y a = lam * X a + nu ∧
      Y b = lam * X b + nu ∧ Y (a + b) = -(lam * X (a + b) + nu) ∧
      4 * (X a ^ 2 + X a * X b + X b ^ 2) - lam ^ 2 * (X a + X b) - (g₂ + 2 * lam * nu) = 0 ∧
      X (a + b) = lam ^ 2 / 4 - X a - X b ∧ α + β * lam = 0 ∧ β * nu = 1 := by
    by_cases hx : X a = X b
    · have hN := (h.fibre a b ha hb hx).resolve_right hab
      have hy := (h.periodic a b hN).2
      have w824370 : a + a ∉ N := fun h' => hab (by
        have := N.sub_mem h' hN
        rwa [show a + a - (a - b) = a + b by abel] at this)
      obtain ⟨w480935, w783157⟩ := h.periodic (a + b) (a + a)
        (by rw [show a + b - (a + a) = -(a - b) by abel]; exact N.neg_mem hN)
      obtain ⟨hdx, hdy⟩ := h.double a ha w824370
      have w478308 := htan hx hy
      refine ⟨(12 * X a ^ 2 - g₂) / (2 * Y a), Y a - (12 * X a ^ 2 - g₂) / (2 * Y a) * X a, by ring,
        by rw [← hy, ← hx]; ring, by rw [w783157, hdy, w480935]; ring, ?_,
        by rw [w480935, hdx, ← hx]; ring, w478308, ?_⟩
      · rw [← hx]
        field_simp
        ring
      · linear_combination hla - X a * w478308
    · obtain ⟨w480935, w783157⟩ := h.add a b ha hb hab hx
      have hxx : X a - X b ≠ 0 := sub_ne_zero.2 hx
      obtain ⟨lam, w977992⟩ : ∃ l, l = (Y a - Y b) / (X a - X b) := ⟨_, rfl⟩
      rw [← w977992] at w480935 w783157
      have w605702 : lam * (X a - X b) = Y a - Y b := by rw [w977992]; field_simp
      have w099323 : Y b = lam * X b + (Y a - lam * X a) := by linear_combination w605702
      have hαβ : α + β * lam = 0 := by
        have : (α + β * lam) * (X a - X b) = 0 := by
          linear_combination hla - hlb + β * w099323
        exact (mul_eq_zero.1 this).resolve_right hxx
      refine ⟨lam, Y a - lam * X a, by ring, w099323, by rw [w783157]; ring, ?_, w480935, hαβ,
        by linear_combination hla - X a * hαβ⟩
      have : (4 * (X a ^ 2 + X a * X b + X b ^ 2) - lam ^ 2 * (X a + X b) -
          (g₂ + 2 * lam * (Y a - lam * X a))) * (X a - X b) = 0 := by
        linear_combination (-1) * hca + hcb + ((lam * (X a - X b) - (Y a - Y b)) - 2 * Y b) * w605702
      exact (mul_eq_zero.1 this).resolve_right hxx
  exact w885773 v h2 hg₂ hg₃ hm0 hm1 hα hβ hya hyb hca (h.w482450 _ hab) w817816 w099323 w625366 hq hx3
    hαβ w947932

end w387988.v622112
