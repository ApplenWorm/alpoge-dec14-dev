module
public import P.M84578

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace w920300.v599355.w148757.w361931

namespace w954902

theorem w477355 {x : ℝ} (hx : 0 ≤ x) (u : ℝ) (k : ℕ) : (x ^ u) ^ k = x ^ (u * k) := by
  rw [Real.rpow_mul hx, Real.rpow_natCast]

theorem mono {x : ℝ} (hx : 1 ≤ x) {p q : ℝ} (h : p ≤ q) : x ^ p ≤ x ^ q :=
  Real.rpow_le_rpow_of_exponent_le hx h

theorem v904578 {x A B p q : ℝ} (hx : 1 ≤ x) (w671926 : 0 ≤ A) (hB0 : 0 ≤ B) (hA : A ≤ x ^ p)
    (hB : B ≤ x ^ q) : A * B ≤ x ^ (p + q) := by
  have hx0 : 0 < x := by linarith
  rw [Real.rpow_add hx0]
  exact mul_le_mul hA hB hB0 (le_trans w671926 hA)

theorem w040872 {x c p : ℝ} (hx : 1 ≤ x) (hc : c ≤ x) : c * x ^ p ≤ x ^ (p + 1) := by
  have hx0 : 0 < x := by linarith
  rw [Real.rpow_add hx0, Real.rpow_one]
  have := Real.rpow_nonneg hx0.le p
  nlinarith

theorem w273941 {y : ℝ} (hy : 1 ≤ y) : ((⌈y⌉₊ : ℕ) : ℝ) ≤ 2 * y := by
  have := Nat.ceil_lt_add_one (show (0 : ℝ) ≤ y by linarith)
  linarith

theorem v198101 {y : ℝ} (hy : 0 < y) : 1 ≤ ⌈y⌉₊ :=
  Nat.succ_le_of_lt (Nat.ceil_pos.mpr hy)

theorem w506410 {x p : ℝ} (hx : 2 ≤ x) (hp : 0 ≤ p) : ((⌈x ^ p⌉₊ : ℕ) : ℝ) ≤ x ^ (p + 1) :=
  le_trans (w273941 (Real.one_le_rpow (by linarith) hp)) (w040872 (by linarith) hx)

end w954902

open w954902

theorem w624152 : ∀ K ϑ : ℝ, 0 < ϑ → ∃ x₁ : ℝ, ∀ x : ℝ, x₁ ≤ x →
    K * Real.log x ^ 6 ≤ x ^ ϑ ∧ K ≤ Real.log x ∧ K * x ^ (0.95 : ℝ) * Real.log x ^ 3 ≤ x := by
  intro K ϑ w370961
  have w911673 := isLittleO_log_rpow_rpow_atTop ((6 : ℕ) : ℝ) w370961
  have h3 := isLittleO_log_rpow_rpow_atTop ((3 : ℕ) : ℝ) (show (0 : ℝ) < 0.05 by norm_num)
  simp only [Real.rpow_natCast] at w911673 h3
  have hc : (0 : ℝ) < 1 / (|K| + 1) := by positivity
  have w727708 := w911673.bound hc
  have w694113 := h3.bound hc
  have eL := Real.tendsto_log_atTop.eventually_ge_atTop K
  have e1 := Filter.eventually_ge_atTop (1 : ℝ)
  obtain ⟨x₁, hx₁⟩ := Filter.eventually_atTop.mp (((w727708.and w694113).and eL).and e1)
  refine ⟨x₁, fun x hx => ?_⟩
  obtain ⟨⟨⟨w355749, w462446⟩, bL⟩, w747348⟩ := hx₁ x hx
  have hx0 : 0 < x := by linarith
  have hl : 0 ≤ Real.log x := Real.log_nonneg w747348
  have hK : |K| / (|K| + 1) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hl 6),
    abs_of_nonneg (Real.rpow_nonneg hx0.le ϑ)] at w355749
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hl 3),
    abs_of_nonneg (Real.rpow_nonneg hx0.le (0.05 : ℝ))] at w462446
  have key : ∀ (v w : ℝ), 0 ≤ v → 0 ≤ w → v ≤ 1 / (|K| + 1) * w → K * v ≤ w := by
    intro v w w573381 hw hvw
    calc K * v ≤ |K| * v := mul_le_mul_of_nonneg_right (le_abs_self K) w573381
      _ ≤ |K| * (1 / (|K| + 1) * w) := mul_le_mul_of_nonneg_left hvw (abs_nonneg K)
      _ = |K| / (|K| + 1) * w := by ring
      _ ≤ 1 * w := mul_le_mul_of_nonneg_right hK hw
      _ = w := one_mul w
  refine ⟨key _ _ (pow_nonneg hl 6) (Real.rpow_nonneg hx0.le ϑ) w355749, bL, ?_⟩
  have h5 := key _ _ (pow_nonneg hl 3) (Real.rpow_nonneg hx0.le _) w462446
  calc K * x ^ (0.95 : ℝ) * Real.log x ^ 3 = x ^ (0.95 : ℝ) * (K * Real.log x ^ 3) := by ring
    _ ≤ x ^ (0.95 : ℝ) * x ^ (0.05 : ℝ) := mul_le_mul_of_nonneg_left h5 (Real.rpow_nonneg hx0.le _)
    _ = x := by rw [← Real.rpow_add hx0]; norm_num

theorem w072787 {x T s k : ℝ} {w364621 : ℕ} (hT : x ^ w364621 ≤ T) (hx : 1 ≤ x) (hs : 0 < s) (hk : k ≤ w364621 * s) :
    x ^ k ≤ T ^ s := by
  have hx0 : 0 ≤ x := by linarith
  calc x ^ k ≤ x ^ ((w364621 : ℝ) * s) := Real.rpow_le_rpow_of_exponent_le hx hk
    _ = (x ^ w364621) ^ s := by rw [Real.rpow_mul hx0, Real.rpow_natCast]
    _ ≤ T ^ s := Real.rpow_le_rpow (pow_nonneg hx0 _) hT hs.le

namespace w954902

theorem w986759 {C A₁ u k : ℝ} (w821773 : 1 ≤ C) (hA : 20 ≤ A₁) (w911930 : 6 ≤ u) (w633647 : C + 2 * A₁ + 30 ≤ k) :
    1 ≤ u ∧ u ≤ u * k ∧ u * k ≤ u * k * k ∧ u * k * k ≤ u * k * k * (30 * k) ∧
    u * k * k * (30 * k) ≤ 200 * C * u * k ^ 3 + 2 * A₁ + 20 ∧
    u * 25 + 1 + (A₁ * 2 + 1) ≤ u * k ∧ u * k * k * C ≤ u * k * k * (30 * k) ∧
    u * k * k * (25 * C) + 1 ≤ u * k * k * (30 * k) ∧
    u * k * k * C + (u * k * k * (25 * C) + 1) ≤ u * k * k * (30 * k) * C ∧
    u * k * k * (30 * k) * C * 2 + 1 ≤ 200 * C * u * k ^ 3 + 2 * A₁ + 20 ∧
    u + 1 + (u * 25 + 1) + (A₁ * 2 + 1) + (u * k * k * (25 * C) + 1) + 1 ≤ u * k * k * (30 * k) ∧
    0 ≤ u * k * k ∧ 0 ≤ u * k * k * (25 * C) ∧ 0 ≤ u * k * k * (30 * k) * C * 2 := by
  have w346704 : 71 ≤ k := by linarith
  have hu0 : 0 ≤ u := by linarith
  have w532320 : 0 ≤ k := by linarith
  have w053627 : 71 * k ≤ k * k := mul_le_mul_of_nonneg_right w346704 w532320
  have w809222 : 71 * k ^ 2 ≤ k * k ^ 2 := mul_le_mul_of_nonneg_right w346704 (sq_nonneg k)
  have w471488 : 0 ≤ k ^ 3 := pow_nonneg w532320 3
  have h1 : u * (C + 2 * A₁ + 30) ≤ u * k := mul_le_mul_of_nonneg_left w633647 hu0
  have h2 : 6 * A₁ ≤ u * A₁ := mul_le_mul_of_nonneg_right w911930 (by linarith)
  have h3 : 0 ≤ u * C := mul_nonneg hu0 (by linarith)
  have w483340 : 0 ≤ u * k := mul_nonneg hu0 w532320
  have h4 : u * k * 1 ≤ u * k * k := mul_le_mul_of_nonneg_left (by linarith) w483340
  have hP : 0 ≤ u * k * k := mul_nonneg w483340 w532320
  have h5 : u * k * k * 1 ≤ u * k * k * (30 * k) := mul_le_mul_of_nonneg_left (by linarith) hP
  have h12 : 0 ≤ u * k ^ 3 := mul_nonneg hu0 w471488
  have w911673 : 1 * (u * k ^ 3) ≤ C * (u * k ^ 3) := mul_le_mul_of_nonneg_right w821773 h12
  have h7 : u * k * k * C ≤ u * k * k * k := mul_le_mul_of_nonneg_left (by linarith) hP
  have w376869 : u * 71 ≤ u * k ^ 3 := mul_le_mul_of_nonneg_left (by linarith) hu0
  have w004267 : 6 * k ^ 3 ≤ u * k ^ 3 := mul_le_mul_of_nonneg_right w911930 w471488
  have w754179 : 1 * 1 ≤ u * k * k * C := by
    have := mul_le_mul (show 1 ≤ u * k * k by linarith) w821773 zero_le_one hP
    linarith
  have w206190 : u * k * k * C * 27 ≤ u * k * k * C * (30 * k) :=
    mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  have w819175 : 0 ≤ u * k * k * C := by linarith
  have w428083 : 0 ≤ u * k * k * (25 * C) := mul_nonneg hP (by linarith)
  have hE : 0 ≤ u * k * k * (30 * k) * C := mul_nonneg (mul_nonneg hP (by linarith)) (by linarith)
  refine ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith, by linarith,
    by linarith, by linarith, by linarith, by linarith, hP, w428083, by linarith⟩

theorem small {C cp ϑ A₁ a x η : ℝ} {n m L side r : ℕ} (H : w535905 C cp ϑ A₁ a x η n m L side)
    (w749036 : r = ⌊cp * m / 2⌋₊) (w368646 : 1000 ≤ x) (w913212 : 2 * ((w905775 C : ℝ) + 7) + 2 ≤ Real.log x)
    (w462571 : (2 * ((w905775 C : ℝ) + 7) + 2) * x ^ (0.95 : ℝ) * Real.log x ^ 3 ≤ x) :
    (side : ℝ) ≤ x ∧ (n : ℝ) + 1 ≤ x ∧ 2 * r ≤ n ∧ ((w905775 C : ℝ) + 7) * n ≤ side / 2 ∧
      ((m : ℝ) + 1) / (r + 1) ≤ 4 / cp := by
  have hx1 : 1 ≤ x := by linarith
  have hx0 : 0 < x := by linarith
  have w148024 : (0 : ℝ) ≤ w905775 C := Nat.cast_nonneg _
  have w239942 : 1 ≤ Real.log x := by linarith
  have w667311 : 1 * 1 ≤ Real.log x * Real.log x := mul_le_mul w239942 w239942 zero_le_one (by linarith)
  have w491648 : Real.log x * 1 ≤ Real.log x * Real.log x ^ 2 :=
    mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  have w958152 : 1 ≤ Real.log x ^ 3 := by linarith
  have w190203 : 0 ≤ x ^ (0.95 : ℝ) := Real.rpow_nonneg hx0.le _
  have w094685 : 1 ≤ x ^ (0.95 : ℝ) := Real.one_le_rpow hx1 (by norm_num)
  have hQ : 0 ≤ x ^ (0.95 : ℝ) * Real.log x ^ 3 := mul_nonneg w190203 (by linarith)
  have w969836 : 2 * x ^ (0.95 : ℝ) * Real.log x ^ 3 ≤ x := by
    have h' : 2 * x ^ (0.95 : ℝ) * Real.log x ^ 3 ≤
        (2 * ((w905775 C : ℝ) + 7) + 2) * x ^ (0.95 : ℝ) * Real.log x ^ 3 := by
      rw [mul_assoc, mul_assoc]; exact mul_le_mul_of_nonneg_right (by linarith) hQ
    linarith
  have w423175 : 2 * x ^ (0.95 : ℝ) ≤ x := by
    have h' := mul_le_mul_of_nonneg_left w958152 (show 0 ≤ 2 * x ^ (0.95 : ℝ) by linarith)
    linarith
  have hn_pos : (0 : ℝ) < n := lt_of_lt_of_le (Real.rpow_pos_of_pos hx0 ϑ) H.w917391
  have hm_pos : (0 : ℝ) < m := lt_of_lt_of_le (mul_pos H.w426881 hn_pos) H.m_ge
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast Nat.succ_le_of_lt (Nat.cast_pos.mp hm_pos)
  have hmn : (m : ℝ) ≤ n := by exact_mod_cast H.w206267
  have w512448 : cp ≤ 1 := by
    by_contra h
    push_neg at h
    have := mul_lt_mul_of_pos_right h hn_pos
    linarith [H.m_ge]
  have hr : (r : ℝ) ≤ cp * m / 2 := by
    rw [w749036]
    exact Nat.floor_le (div_nonneg (mul_nonneg H.w426881.le (Nat.cast_nonneg m)) (by norm_num))
  have hr' : cp * m / 2 < (r : ℝ) + 1 := by rw [w749036]; exact Nat.lt_floor_add_one _
  have w159927 : cp * m ≤ 1 * m := mul_le_mul_of_nonneg_right w512448 (Nat.cast_nonneg m)
  have w492960 : (2 * r : ℝ) ≤ n := by linarith
  refine ⟨?_, by linarith [H.w804391], by exact_mod_cast w492960, ?_, ?_⟩
  · have h' := mul_le_mul_of_nonneg_right
      (show 2 * (n : ℝ) ≤ 2 * x ^ (0.95 : ℝ) by linarith [H.w804391]) (show 0 ≤ Real.log x ^ 3 by linarith)
    linarith [H.w050013]
  · have h' := mul_le_mul_of_nonneg_left
      (show 2 * ((w905775 C : ℝ) + 7) ≤ Real.log x ^ 3 by linarith) (Nat.cast_nonneg n : (0 : ℝ) ≤ n)
    linarith [H.w512054]
  · rw [div_le_div_iff₀ (by positivity) H.w426881]
    linarith [mul_le_mul_of_nonneg_right hm1 H.w426881.le, hr']

set_option maxHeartbeats 800000 in
theorem v818318 {C A₁ a x : ℝ} {L r N₀ κ N' N'' : ℕ} {w700772 w938284 w172159 w750103 : ℝ} (w821773 : 1 ≤ C) (hA : 20 ≤ A₁)
    (w368646 : 1000 ≤ x) (hL : (L : ℝ) ≤ x ^ a) (hrx : (r : ℝ) + 1 ≤ x) (hN₀ : N₀ = v989661 a x)
    (hκ : κ = w927159 A₁ x) (hN' : N' = v551004 C A₁ a x) (w862039 : N'' = w570428 C A₁ a x) (w882960 : w700772 = w999873 a x)
    (w517743 : w938284 = w897044 C A₁ a x) (w069241 : w172159 = w545642 C A₁ a x) (w952190 : w750103 = w747401 C A₁ a x) :
    x ≤ w700772 ∧ w700772 ≤ w938284 ∧ w938284 ≤ w172159 ∧ w172159 ≤ w750103 ∧ w750103 ≤ x ^ w656684 C A₁ a ∧ ((N₀ * κ : ℕ) : ℝ) ≤ w938284 ∧
      w172159 ^ C ≤ w750103 ∧ 1 ≤ κ ∧ 1 ≤ N' ∧ 1 ≤ N'' ∧ (N' : ℝ) ≤ w750103 ∧ (N'' : ℝ) ≤ x ^ w656684 C A₁ a ∧
      ((L * (r + 1) * N₀ * κ * N' * (r + 1) : ℕ) : ℝ) ≤ w750103 := by
  have hx1 : 1 ≤ x := by linarith
  have hx2 : 2 ≤ x := by linarith
  have hx0 : 0 < x := by linarith
  obtain ⟨u, w955374⟩ : ∃ u, v799560 a = u := ⟨_, rfl⟩
  obtain ⟨k, w678268⟩ : ∃ k : ℝ, (w219224 C A₁ : ℝ) = k := ⟨_, rfl⟩
  have w911930 : 6 ≤ u := by rw [← w955374]; unfold v799560; linarith [le_max_right a 4]
  have hau : a ≤ u := by rw [← w955374]; unfold v799560; linarith [le_max_left a 4]
  have w633647 : C + 2 * A₁ + 30 ≤ k := by
    rw [← w678268]; unfold w219224; push_cast; linarith [Nat.le_ceil C, Nat.le_ceil A₁]
  obtain ⟨w926895, E2, w209888, w608183, w248003, E6, E7, E8, w670005, w135583, w458337, hP0, w428083, w076856⟩ := w986759 w821773 hA w911930 w633647
  have w745873 : w656684 C A₁ a = 200 * C * u * k ^ 3 + 2 * A₁ + 20 := by unfold w656684; rw [w955374, w678268]
  have e1 : w700772 = x ^ u := by rw [w882960, ← w955374]; rfl
  have e2 : w938284 = x ^ (u * k) := by
    rw [w517743]; unfold w897044 w999873; rw [w477355 hx0.le, w955374, w678268]
  have w694113 : w172159 = x ^ (u * k * k) := by
    rw [w069241]; unfold w545642 w897044 w999873; rw [w477355 hx0.le, w477355 hx0.le, w955374, w678268]
  have w033666 : w750103 = x ^ (u * k * k * (30 * k)) := by
    rw [w952190]; unfold w747401 w545642 w897044 w999873
    rw [w477355 hx0.le, w477355 hx0.le, w477355 hx0.le]
    simp only [Nat.cast_mul, Nat.cast_ofNat, w955374, w678268]
  have w594541 : N₀ = ⌈x ^ (u * 25)⌉₊ := by
    rw [hN₀]; unfold v989661 w999873; rw [w477355 hx0.le]; simp only [Nat.cast_ofNat, w955374]
  have w977435 : κ = ⌈x ^ (A₁ * 2)⌉₊ := by
    rw [hκ]; unfold w927159; rw [Real.rpow_neg hx0.le, inv_inv, w477355 hx0.le]
    simp only [Nat.cast_ofNat]
  have w156009 : N' = ⌈x ^ (u * k * k * (25 * C))⌉₊ := by
    rw [hN']; unfold v551004 w545642 w897044 w999873
    rw [w477355 hx0.le, w477355 hx0.le, ← Real.rpow_mul hx0.le, w955374, w678268]
  have w910406 : N'' = ⌈(10 * (x ^ (u * k * k * C) * N') + x ^ (u * k * k * (30 * k) * C)) ^ 2⌉₊ := by
    rw [w862039]; unfold w570428
    rw [← hN', ← w069241, ← w952190, w694113, w033666, ← Real.rpow_mul hx0.le, ← Real.rpow_mul hx0.le]
  have w062133 : (N₀ : ℝ) ≤ x ^ (u * 25 + 1) := by rw [w594541]; exact w506410 hx2 (by linarith)
  have w533077 : (κ : ℝ) ≤ x ^ (A₁ * 2 + 1) := by rw [w977435]; exact w506410 hx2 (by linarith)
  have w443128 : (N' : ℝ) ≤ x ^ (u * k * k * (25 * C) + 1) := by rw [w156009]; exact w506410 hx2 w428083
  have w671926 := Real.rpow_pos_of_pos hx0 (u * k * k * C)
  have hB0 := Real.rpow_pos_of_pos hx0 (u * k * k * (30 * k) * C)
  have w591987 : 0 ≤ x ^ (u * k * k * C) * N' := mul_nonneg w671926.le (Nat.cast_nonneg _)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [e1]
    calc x = x ^ (1 : ℝ) := (Real.rpow_one x).symm
      _ ≤ x ^ u := mono hx1 w926895
  · rw [e1, e2]; exact mono hx1 E2
  · rw [e2, w694113]; exact mono hx1 w209888
  · rw [w694113, w033666]; exact mono hx1 w608183
  · rw [w033666, w745873]; exact mono hx1 w248003
  · push_cast; rw [e2]
    exact le_trans (v904578 hx1 (Nat.cast_nonneg _) (Nat.cast_nonneg _) w062133 w533077) (mono hx1 E6)
  · rw [w694113, w033666, ← Real.rpow_mul hx0.le]; exact mono hx1 E7
  · rw [w977435]; exact v198101 (Real.rpow_pos_of_pos hx0 _)
  · rw [w156009]; exact v198101 (Real.rpow_pos_of_pos hx0 _)
  · rw [w910406]; exact v198101 (pow_pos (by linarith) 2)
  · rw [w033666]; exact le_trans w443128 (mono hx1 E8)
  · have hAN : x ^ (u * k * k * C) * N' ≤ x ^ (u * k * k * (30 * k) * C) :=
      le_trans (v904578 hx1 w671926.le (Nat.cast_nonneg _) le_rfl w443128) (mono hx1 w670005)
    have hB : 10 * (x ^ (u * k * k * C) * N') + x ^ (u * k * k * (30 * k) * C) ≤
        11 * x ^ (u * k * k * (30 * k) * C) := by linarith
    have hsq := pow_le_pow_left₀ (by linarith) hB 2
    have w530583 : (11 * x ^ (u * k * k * (30 * k) * C)) ^ 2 =
        121 * x ^ (u * k * k * (30 * k) * C * 2) := by
      rw [mul_pow, w477355 hx0.le]; norm_num
    have w400209 : 1 ≤ x ^ (u * k * k * (30 * k) * C * 2) := Real.one_le_rpow hx1 w076856
    have hc := Nat.ceil_lt_add_one
      (sq_nonneg (10 * (x ^ (u * k * k * C) * N') + x ^ (u * k * k * (30 * k) * C)))
    have w191841 := w040872 (c := 122) (p := u * k * k * (30 * k) * C * 2) hx1 (by linarith)
    rw [w910406, w745873]
    exact le_trans (by linarith) (le_trans w191841 (mono hx1 w135583))
  · push_cast
    rw [w033666]
    have w161208 : (L : ℝ) ≤ x ^ u := le_trans hL (mono hx1 hau)
    have hr1 : (r : ℝ) + 1 ≤ x ^ (1 : ℝ) := by rw [Real.rpow_one]; exact hrx
    have s1 := v904578 hx1 (Nat.cast_nonneg _) (by positivity) w161208 hr1
    have s2 := v904578 hx1 (by positivity) (Nat.cast_nonneg _) s1 w062133
    have w624511 := v904578 hx1 (by positivity) (Nat.cast_nonneg _) s2 w533077
    have w886459 := v904578 hx1 (by positivity) (Nat.cast_nonneg _) w624511 w443128
    have w407511 := v904578 hx1 (by positivity) (by positivity) w886459 hr1
    exact le_trans w407511 (mono hx1 w458337)

end w954902

theorem w560592 : ∀ (C cp ϑ A₁ a : ℝ), ∃ x₁ : ℝ, ∀ x : ℝ, x₁ ≤ x →
    ∀ (η : ℝ) (n m L side : ℕ), w535905 C cp ϑ A₁ a x η n m L side →
    ∀ (w201609 A : ℝ) (r : ℕ) (k₀ : ℤ) (N₀ κ N' N'' eq' e₁ e₁' eq₂ e₃ : ℕ) (w700772 w938284 w172159 w750103 : ℝ),
    w755983 C cp A₁ a x η n m side w201609 A r k₀ N₀ κ N' N'' eq' e₁ e₁' eq₂ e₃ w700772 w938284 w172159 w750103 →
      x ≤ w700772 ∧ w700772 ≤ w938284 ∧ w938284 ≤ w172159 ∧ w172159 ≤ w750103 ∧ w750103 ≤ x ^ w656684 C A₁ a ∧ ((N₀ * κ : ℕ) : ℝ) ≤ w938284 ∧
      w172159 ^ C ≤ w750103 ∧ 1 ≤ κ ∧ 1 ≤ N' ∧ 1 ≤ N'' ∧ (N' : ℝ) ≤ w750103 ∧ (N'' : ℝ) ≤ x ^ w656684 C A₁ a ∧
      ((L * (r + 1) * N₀ * κ * N' * (r + 1) : ℕ) : ℝ) ≤ w750103 ∧ (side : ℝ) ≤ x ∧ (n : ℝ) + 1 ≤ x ∧
      2 * r ≤ n ∧ ((w905775 C : ℝ) + 7) * n ≤ side / 2 ∧ ((m : ℝ) + 1) / (r + 1) ≤ 4 / cp ∧ C ≤ x ∧
      4 * C / cp ≤ x := by
  intro C cp ϑ A₁ a
  obtain ⟨w229205, hxL⟩ := w624152 (2 * ((w905775 C : ℝ) + 7) + 2) 1 one_pos
  refine ⟨max (max 1000 C) (max (4 * C / cp) w229205), ?_⟩
  intro x hx η n m L side H w201609 A r k₀ N₀ κ N' N'' eq' e₁ e₁' eq₂ e₃ w700772 w938284 w172159 w750103 W
  have w368646 : 1000 ≤ x := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hx
  have w153652 : C ≤ x := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hx
  have w078836 : 4 * C / cp ≤ x := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hx
  obtain ⟨-, w913212, w462571⟩ := hxL x (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hx)
  obtain ⟨w486537, w043647, w030037, w848836, w656176⟩ := w954902.small H W.r_eq w368646 w913212 w462571
  have hrx : (r : ℝ) + 1 ≤ x := by
    have h2 : ((2 * r : ℕ) : ℝ) ≤ n := by exact_mod_cast w030037
    push_cast at h2
    linarith [(Nat.cast_nonneg r : (0 : ℝ) ≤ r)]
  obtain ⟨g1, w776349, w438494, w878252, w934869, w594924, w014388, w239605, w880272, w332855, w418479, w664116, w900940⟩ :=
    w954902.v818318 H.w524779 H.w042738 w368646 H.w455080 hrx W.w026254 W.w219194 W.w771461 W.w522047 W.w234438 W.w014974
      W.w442499 W.w191272
  exact ⟨g1, w776349, w438494, w878252, w934869, w594924, w014388, w239605, w880272, w332855, w418479, w664116, w900940, w486537, w043647, w030037, w848836,
    w656176, w153652, w078836⟩

end w920300.v599355.w148757.w361931
