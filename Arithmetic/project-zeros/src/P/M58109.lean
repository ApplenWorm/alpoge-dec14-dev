module

public import P.M80458
public import P.M89077
public import P.M21962
public import P.M56492
public import P.M27767
public import P.M07387
public import P.M10674
public import P.M50574

@[expose] public section

noncomputable section

open scoped NNReal BigOperators NumberField

namespace w920300.w541013.w816355

open w357961 w357961.w080701 w903466 v767560 w883580 w883580.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem w146503 {E : w541013 L} {c : ℕ} (hE : E.v364617 c) : E.Z ^ c ≤ E.g.β := by
  have w081952 : (1 : ℝ) ≤ E.Z := le_trans (by norm_num) E.w472339
  have hT : E.Z ^ c ≤ E.sc.T := hE.2.1
  have w857782 : 1 ≤ E.sc.T := (one_le_pow₀ w081952).trans hT
  have w874779 : E.sc.T ^ E.w229224 ≤ E.g.β := E.w654594.1.2.2.2.1
  rcases Nat.eq_zero_or_pos E.w229224 with h0 | h0
  · have hc : c = 0 := by have := hE.1; omega
    subst hc
    rw [h0, pow_zero] at w874779
    rw [pow_zero]
    exact w874779
  · exact hT.trans ((le_self_pow₀ w857782 (by omega)).trans w874779)

theorem w978571 (E : w541013 L) {y : E.w.W.M.F} (hy : y.v463997 = 0) : (E.S.v040221 y).w219048 = E.S.v040221 y := by
  show (E.S.res.w420401 y).w219048 = E.S.res.w420401 y
  rw [← w883580.Field.w507421.w767305, w883580.w738729 hy]

theorem w960044 (E : w541013 L) {y z : E.w.W.M.F} (hy : y.v463997 = 0) (hz : z.v463997 = 0) (t : ℝ≥0) :
    w883580.w316019 E.S.v485645 ((2 * t) • y) ((2 * t) • z) ≤
      (2 * (t : ℝ)) ^ 2 * (w530770 (E.S.v040221 y) (E.S.v040221 z) - w530770 y z) + 2 * (2 * (t : ℝ)) * w225675 y := by
  have hb := w920300.w379801.w844759 E.S ((2 * t) • y) z (2 * t)
  have w418967 : (E.S.v040221 ((2 * t) • y)).w219048 = (2 * t) • E.S.v040221 y := by
    show (E.S.res.w420401 ((2 * t) • y)).w219048 = (2 * t) • E.S.res.w420401 y
    rw [w883580.Field.w507421.w817772, w560912.w500733, ← w883580.Field.w507421.w767305, w883580.w738729 hy]
  have hyc : w225675 ((2 * t) • y).w219048 = ((2 * t : ℝ≥0) : ℝ) * w225675 y := by
    rw [w560912.w500733, w883580.w738729 hy, w889675]
  rw [w418967, w978571 E hz, w126598, hyc] at hb
  have e : w883580.w316019 E.S.v485645 ((2 * t) • y) ((2 * t) • z) =
      E.S.b ((2 * t) • y) (E.S.v885041 ((2 * t) • z)) - ((2 * t : ℝ≥0) : ℝ) * ((2 * t : ℝ≥0) : ℝ) * w530770 y z := by
    unfold w883580.w316019
    rw [w335579]
    try rfl
  rw [e]
  push_cast at hb ⊢
  nlinarith [hb]

set_option maxHeartbeats 800000 in
theorem w562114 {Z P Q ε d ny nz w131407 Δ : ℝ} (w512847 : 100 ≤ Z) (hP1 : 1 ≤ P) (hQ : P ^ 3 * Z ^ 30 ≤ Q)
    (hε : ε ≤ 2 / (P ^ 4 * Z ^ 24)) (w579870 : 0 ≤ d) (hd : d ≤ Q * P * Z * Z ^ 2) (hny : ny ≤ Z) (hnz : nz ≤ Z)
    (w037765 : 0 ≤ w131407) (hns : w131407 ≤ 2 * Z) (w647932 : 0 ≤ Δ)
    (hΔ : Δ ≤ (2 * (Q * P * (P * Z ^ 7))) ^ 2 * ε + 2 * (2 * (Q * P * (P * Z ^ 7))) * ny +
      ((2 * (Q * P * (P * Z ^ 7))) ^ 2 * ε + 2 * (2 * (Q * P * (P * Z ^ 7))) * nz)) :
    d ^ 2 / (2 * (Q * P * (P * Z ^ 7))) + Δ / (4 * (Q * P * (P * Z ^ 7))) + w131407 * √(Δ / 2) ≤ Q := by
  have w019127 : 0 < Z := by linarith
  have hP0 : 0 < P := by linarith
  have hZ' : Z ≠ 0 := w019127.ne'
  have hP' : P ≠ 0 := hP0.ne'
  have w307765 : 0 < Q := lt_of_lt_of_le (mul_pos (pow_pos hP0 3) (pow_pos w019127 30)) hQ
  have w253622 : ∀ n : ℕ, (100 : ℝ) ^ n ≤ Z ^ n := fun n => pow_le_pow_left₀ (by norm_num) w512847 n
  have w596267 : 40000 ≤ Z ^ 8 := by have := w253622 8; norm_num at this; linarith
  have w461379 : 1600 ≤ Z ^ 10 := by have := w253622 10; norm_num at this; linarith
  have w900214 : 20000 ≤ Z ^ 20 := by have := w253622 20; norm_num at this; linarith
  have w989942 : 200 ≤ Z ^ 29 := by have := w253622 29; norm_num at this; linarith
  have hP2 : 1 ≤ P ^ 2 := one_le_pow₀ hP1
  have w169846 : P ^ 2 ≤ P ^ 3 := pow_le_pow_right₀ hP1 (by norm_num)
  have w361518 : 1 ≤ Z ^ 7 := one_le_pow₀ (by linarith)
  set t := Q * P * (P * Z ^ 7) with ht
  have w846707 : 0 < t := mul_pos (mul_pos w307765 hP0) (mul_pos hP0 (pow_pos w019127 7))
  have e1 : 8 * t ^ 2 * (2 / (P ^ 4 * Z ^ 24)) = 16 * Q ^ 2 / Z ^ 10 := by
    rw [ht]; field_simp; try ring
  have e2 : t * Z = Q * P ^ 2 * Z ^ 8 := by rw [ht]; ring
  have w694113 : Q * t = Q ^ 2 * P ^ 2 * Z ^ 7 := by rw [ht]; ring
  have w870431 : Δ ≤ 8 * t ^ 2 * (2 / (P ^ 4 * Z ^ 24)) + 8 * (t * Z) := by
    have h1 : (2 * t) ^ 2 * ε ≤ (2 * t) ^ 2 * (2 / (P ^ 4 * Z ^ 24)) :=
      mul_le_mul_of_nonneg_left hε (by positivity)
    have h2 : 2 * (2 * t) * ny ≤ 2 * (2 * t) * Z := mul_le_mul_of_nonneg_left hny (by linarith)
    have h3 : 2 * (2 * t) * nz ≤ 2 * (2 * t) * Z := mul_le_mul_of_nonneg_left hnz (by linarith)
    nlinarith [h1, h2, h3, hΔ]
  rw [e1] at w870431
  have w692474 : 200 * Z ≤ Q := by
    have : P ^ 3 * Z ^ 30 = P ^ 3 * (Z * Z ^ 29) := by ring
    nlinarith [mul_le_mul_of_nonneg_left w989942 w019127.le, mul_le_mul_of_nonneg_right (hP2.trans w169846) (pow_nonneg w019127.le 30)]
  have w376242 : 20000 * P ^ 2 * Z ^ 10 ≤ Q := by
    have : P ^ 3 * Z ^ 30 = P ^ 3 * (Z ^ 10 * Z ^ 20) := by ring
    have hA : 0 ≤ P ^ 2 * Z ^ 10 := by positivity
    nlinarith [mul_le_mul_of_nonneg_left w900214 hA, mul_le_mul_of_nonneg_right w169846 (pow_nonneg w019127.le 30)]
  have T1 : d ^ 2 / (2 * t) ≤ Q / 100 := by
    rw [div_le_iff₀ (by linarith)]
    have w469865 : d ^ 2 ≤ (Q * P * Z * Z ^ 2) ^ 2 := pow_le_pow_left₀ w579870 hd 2
    have hh : 0 ≤ Q ^ 2 * P ^ 2 * Z ^ 6 * (Z / 50 - 1) := mul_nonneg (by positivity) (by linarith)
    rw [ht]
    nlinarith [w469865, hh]
  have w074002 : Δ / (4 * t) ≤ Q / 50 := by
    rw [div_le_iff₀ (by linarith)]
    have w306891 : 16 * Q ^ 2 / Z ^ 10 ≤ Q ^ 2 / 100 := by
      rw [div_le_div_iff₀ (pow_pos w019127 10) (by norm_num)]
      nlinarith [mul_le_mul_of_nonneg_left w461379 (sq_nonneg Q)]
    have hA : Q ^ 2 / 100 ≤ 2 / 50 * (Q ^ 2 * P ^ 2 * Z ^ 7) := by
      have : 1 ≤ P ^ 2 * Z ^ 7 := one_le_mul_of_one_le_of_one_le hP2 w361518
      nlinarith [mul_le_mul_of_nonneg_left this (sq_nonneg Q)]
    have hB : 8 * (Q * P ^ 2 * Z ^ 8) ≤ 2 / 50 * (Q ^ 2 * P ^ 2 * Z ^ 7) := by
      have h0 : 0 ≤ Q * P ^ 2 * Z ^ 7 := by positivity
      linarith [mul_nonneg h0 (sub_nonneg.2 w692474)]
    linarith [w870431, e2, w694113, w306891, hA, hB]
  have hsq : √(Δ / 2) ≤ Q / (50 * Z) := by
    rw [Real.sqrt_le_iff]
    refine ⟨div_nonneg w307765.le (by linarith), ?_⟩
    have w376869 : 8 * Q ^ 2 / Z ^ 10 ≤ Q ^ 2 / (5000 * Z ^ 2) := by
      rw [div_le_div_iff₀ (pow_pos w019127 10) (by positivity)]
      have hh : 0 ≤ Q ^ 2 * Z ^ 2 * (Z ^ 8 - 40000) := mul_nonneg (by positivity) (by linarith)
      nlinarith [hh]
    have h4 : 4 * (Q * P ^ 2 * Z ^ 8) ≤ Q ^ 2 / (5000 * Z ^ 2) := by
      rw [le_div_iff₀ (by positivity)]
      have hh : 0 ≤ Q * (Q - 20000 * P ^ 2 * Z ^ 10) := mul_nonneg w307765.le (by linarith)
      nlinarith [hh]
    have w033666 : (Q / (50 * Z)) ^ 2 = 2 * (Q ^ 2 / (5000 * Z ^ 2)) := by field_simp; try ring
    rw [w033666]
    have w574061 : 16 * Q ^ 2 / Z ^ 10 = 2 * (8 * Q ^ 2 / Z ^ 10) := by ring
    rw [w574061] at w870431
    nlinarith [w870431, e2, w376869, h4]
  have w561525 : w131407 * √(Δ / 2) ≤ Q / 25 := by
    calc w131407 * √(Δ / 2) ≤ 2 * Z * (Q / (50 * Z)) :=
          mul_le_mul hns hsq (Real.sqrt_nonneg _) (by linarith)
      _ = Q / 25 := by field_simp; try ring
  linarith [T1, w074002, w561525]

end w920300.w541013.w816355

namespace w920300.w541013

open w357961 w357961.w080701 w903466 v767560 w883580 w883580.Field w816355

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem w765239 : ∀ κ k : ℕ, ∃ k' c : ℕ, ∀ E : w541013 L, E.v364617 c →
    ∀ (y z : E.w.W.M.F) (n : E.S.X), y.v463997 = 0 → z.v463997 = 0 → w225675 y ≤ E.Z ^ κ → w225675 z ≤ E.Z ^ κ →
      w530770 (E.S.v040221 y) (E.S.v040221 z) - w530770 y z ≤ (E.Z ^ k')⁻¹ → E.S.w907786 n = 0 → dist n v887503.o ≤ E.A * E.Z ^ κ →
      E.S.b y n + E.S.b z n - E.g.β * (E.Z ^ k)⁻¹ ≤ E.S.b (y ⊞₂ z) n := by
  intro κ k
  refine ⟨(κ + 1) * (4 * k + 24), (κ + 1) * (4 * k + 30), fun E hE y z n hy hz hny hnz w418967 hvol hdist => ?_⟩
  have w512847 := E.w472339
  have w019127 : 0 < E.Z := by linarith
  have w081952 : 1 ≤ E.Z := by linarith
  obtain ⟨w493300, w351764⟩ : ∃ w493300, w493300 = E.Z ^ (κ + 1) := ⟨_, rfl⟩
  have w730784 : E.Z ≤ w493300 := by rw [w351764]; exact le_self_pow₀ w081952 (by omega)
  have w806963 : 100 ≤ w493300 := w512847.trans w730784
  have w361900 : 0 < w493300 := by linarith
  have hκ : E.Z ^ κ ≤ w493300 := by rw [w351764]; exact pow_le_pow_right₀ w081952 (by omega)
  have hβ : w493300 ^ (4 * k + 30) ≤ E.g.β := by
    rw [w351764, ← pow_mul]; exact w146503 hE
  have w814361 : 0 < E.g.β := lt_of_lt_of_le (pow_pos w361900 _) hβ
  have sq_le : ∀ {x y : ℝ}, 0 ≤ x → 0 ≤ y → x ^ 2 ≤ y ^ 2 → x ≤ y := fun hx hy h => by
    have := Real.sqrt_le_sqrt h
    rwa [Real.sqrt_sq hx, Real.sqrt_sq hy] at this
  have w166715 : w225675 y ≤ w493300 := hny.trans hκ
  have w407919 : w225675 z ≤ w493300 := hnz.trans hκ
  have hns : w225675 (y ⊞₂ z) ≤ 2 * w493300 := by
    have h1 := w909958 y z
    have h3 : w530770 y z ≤ w225675 y * w225675 z := (le_abs_self _).trans (w248048 y z)
    have h4 : w225675 y * w225675 z ≤ w493300 * w493300 := mul_le_mul w166715 w407919 (w603083 _) w361900.le
    have h5 : w225675 y ^ 2 ≤ w493300 ^ 2 := pow_le_pow_left₀ (w603083 _) w166715 2
    have w911673 : w225675 z ^ 2 ≤ w493300 ^ 2 := pow_le_pow_left₀ (w603083 _) w407919 2
    exact sq_le (w603083 _) (by linarith) (by nlinarith [h1, h3, h4, h5, w911673])
  obtain ⟨P, hP⟩ : ∃ P, P = w493300 ^ k := ⟨_, rfl⟩
  have hP1 : 1 ≤ P := by rw [hP]; exact one_le_pow₀ (by linarith)
  have hP0 : 0 < P := by linarith
  have w144009 : E.Z ^ k ≤ P := by rw [hP]; exact pow_le_pow_left₀ w019127.le w730784 k
  obtain ⟨Q, w880091⟩ : ∃ Q, Q = E.g.β * P⁻¹ := ⟨_, rfl⟩
  have w341957 : E.g.β = Q * P := by rw [w880091, mul_assoc, inv_mul_cancel₀ hP0.ne', mul_one]
  have w853793 : P ^ 3 * w493300 ^ 30 ≤ Q := by
    have w248974 : w493300 ^ (4 * k + 30) = P ^ 3 * w493300 ^ 30 * P := by
      rw [pow_add, mul_comm 4 k, pow_mul, ← hP]; ring
    rw [w248974, w341957] at hβ
    exact le_of_mul_le_mul_right hβ hP0
  have w586233 : E.g.β * w493300 ^ (k + 7) = Q * P * (P * w493300 ^ 7) := by rw [w341957, pow_add, ← hP]
  have w463324 : E.Z ^ ((κ + 1) * (4 * k + 24)) = P ^ 4 * w493300 ^ 24 := by
    rw [pow_mul, ← w351764, pow_add, mul_comm 4 k, pow_mul, ← hP]
  set t : ℝ≥0 := (E.g.β * w493300 ^ (k + 7)).toNNReal with ht
  have w733085 : (t : ℝ) = Q * P * (P * w493300 ^ 7) := by
    rw [ht, Real.coe_toNNReal _ (mul_nonneg w814361.le (pow_nonneg w361900.le _)), w586233]
  have w846707 : 0 < t := by
    rw [← NNReal.coe_pos, w733085]
    exact mul_pos (mul_pos (lt_of_lt_of_le (mul_pos (pow_pos hP0 3) (pow_pos w361900 30)) w853793) hP0)
      (mul_pos hP0 (pow_pos w361900 7))
  have w114966 := w920300.w379801.w337433 E.S.v485645 hy hz n hvol w846707
  have hD1 := w960044 E hy hz t
  have w750152 := w960044 E hz hy t
  rw [w044525 (E.S.v040221 z), w044525 z] at w750152
  rw [w733085] at w114966 hD1 w750152
  have hε : w530770 (E.S.v040221 y) (E.S.v040221 z) - w530770 y z ≤ 2 / (P ^ 4 * w493300 ^ 24) := by
    rw [← w463324, div_eq_mul_inv]
    linarith [inv_nonneg.2 (pow_nonneg w019127.le ((κ + 1) * (4 * k + 24)))]
  have hd : dist n v887503.o ≤ Q * P * w493300 * w493300 ^ 2 := by
    have hA : (E.A : ℝ) = E.g.β * E.Z := Real.coe_toNNReal _ (mul_nonneg w814361.le w019127.le)
    have e1 : E.g.β * E.Z * E.Z ^ κ = Q * P * w493300 := by rw [w341957, w351764, pow_succ]; ring
    rw [hA, e1] at hdist
    have w929244 : 0 ≤ Q * P * w493300 := mul_nonneg (by rw [← w341957]; exact w814361.le) w361900.le
    have : Q * P * w493300 * 1 ≤ Q * P * w493300 * w493300 ^ 2 :=
      mul_le_mul_of_nonneg_left (one_le_pow₀ (by linarith)) w929244
    linarith
  have w555016 : ((2 * t) • y).v463997 = 0 := by rw [w560912.w064075, hy, mul_zero]
  have w283573 : ((2 * t) • z).v463997 = 0 := by rw [w560912.w064075, hz, mul_zero]
  have w647932 := add_nonneg (w883580.w992500 E.S.v485645 w555016 w283573) (w883580.w992500 E.S.v485645 w283573 w555016)
  have key := w562114 w806963 hP1 w853793 hε dist_nonneg hd w166715 w407919 (w603083 _) hns w647932
    (add_le_add hD1 w750152)
  have w305288 : Q ≤ E.g.β * (E.Z ^ k)⁻¹ := by
    rw [w880091]; exact mul_le_mul_of_nonneg_left (inv_anti₀ (pow_pos w019127 k) w144009) w814361.le
  have hlast : E.S.b y n + E.S.b z n - Q ≤ E.S.b (y ⊞₂ z) n := by
    refine le_trans ?_ w114966
    rw [sub_sub, sub_sub]
    rw [add_assoc] at key
    exact sub_le_sub_left key _
  linarith [hlast, w305288]

theorem w118307 : ∀ κ k : ℕ, ∃ k' c : ℕ, ∀ E : w541013 L, E.v364617 c →
    ∀ y u w : E.w.W.M.F, y.v463997 = 0 → u.v463997 = 0 → w.v463997 = 0 → w225675 y ≤ E.Z ^ κ → w225675 u ≤ E.Z ^ κ →
      w225675 w ≤ E.Z ^ κ → w530770 (E.S.v040221 u) (E.S.v040221 w) - w530770 u w ≤ (E.Z ^ k')⁻¹ →
      E.S.b y (E.S.v885041 (E.A • u)) + E.A * w530770 y w - E.g.β * (E.Z ^ k)⁻¹ ≤ E.S.b y (E.S.v885041 (E.A • (u ⊞₂ w))) := by
  intro κ k
  refine ⟨2 * k + 2 * κ + 4, 3 * κ + 2 * k + 2, fun E hE y u w hy hu hw hny w247376 w653346 w418967 => ?_⟩
  have w512847 := E.w472339
  have w019127 : 0 < E.Z := by linarith
  have w081952 : 1 ≤ E.Z := by linarith
  have hβ : E.Z ^ (3 * κ + 2 * k + 2) ≤ E.g.β := w146503 hE
  have w814361 : 0 < E.g.β := lt_of_lt_of_le (pow_pos w019127 _) hβ
  have hA : (E.A : ℝ) = E.g.β * E.Z := Real.coe_toNNReal _ (mul_nonneg w814361.le w019127.le)
  have w020695 : (E.A • u).v463997 = 0 := by rw [w560912.w064075, hu, mul_zero]
  have w088162 : (E.A • w).v463997 = 0 := by rw [w560912.w064075, hw, mul_zero]
  have w815496 := w920300.w379801.w590532 E.S.res hy w020695 w088162
  have hr1 : (E.S.res.w420401 (E.A • u)).w219048 = E.A • E.S.v040221 u := by
    rw [w883580.Field.w507421.w817772, w560912.w500733]; exact congrArg _ (w978571 E hu)
  have w367731 : (E.S.res.w420401 (E.A • w)).w219048 = E.A • E.S.v040221 w := by
    rw [w883580.Field.w507421.w817772, w560912.w500733]; exact congrArg _ (w978571 E hw)
  rw [hr1, w367731, w335579, w335579, w889675, w044525 y (E.A • w), w126598, w044525 w y, ← w658576] at w815496
  have w791888 : E.S.b y (E.S.v885041 (E.A • u)) + (E.A : ℝ) * w530770 y w -
      w225675 y * √(2 * ((E.A : ℝ) * (E.A : ℝ) * w530770 (E.S.v040221 u) (E.S.v040221 w) - (E.A : ℝ) * (E.A : ℝ) * w530770 u w +
        2 * ((E.A : ℝ) * w225675 w))) ≤ E.S.b y (E.S.v885041 (E.A • (u ⊞₂ w))) := w815496
  obtain ⟨p, hp⟩ : ∃ p, p = E.Z ^ k := ⟨_, rfl⟩
  obtain ⟨q, hq⟩ : ∃ q, q = E.Z ^ κ := ⟨_, rfl⟩
  have hp0 : 0 < p := by rw [hp]; positivity
  have w190203 : 0 < q := by rw [hq]; positivity
  have w568829 : E.Z ^ (2 * k + 2 * κ + 4) = p ^ 2 * q ^ 2 * E.Z ^ 4 := by rw [hp, hq]; ring
  have w779527 : E.Z ^ (3 * κ + 2 * k + 2) = q ^ 3 * p ^ 2 * E.Z ^ 2 := by rw [hp, hq]; ring
  rw [w779527] at hβ
  rw [w568829] at w418967
  rw [← hq] at hny w653346
  obtain ⟨M, hM⟩ : ∃ M, M = E.g.β * p⁻¹ * q⁻¹ := ⟨_, rfl⟩
  have w646646 : 0 ≤ M := by
    rw [hM]; exact mul_nonneg (mul_nonneg w814361.le (inv_nonneg.2 hp0.le)) (inv_nonneg.2 w190203.le)
  have h1 : (E.A : ℝ) * (E.A : ℝ) * w530770 (E.S.v040221 u) (E.S.v040221 w) - (E.A : ℝ) * (E.A : ℝ) * w530770 u w ≤ M ^ 2 / 4 := by
    have w732227 : 0 ≤ (E.A : ℝ) * (E.A : ℝ) := by positivity
    have h := mul_le_mul_of_nonneg_left w418967 w732227
    rw [mul_sub] at h
    have e : (E.A : ℝ) * (E.A : ℝ) * (p ^ 2 * q ^ 2 * E.Z ^ 4)⁻¹ = M ^ 2 / E.Z ^ 2 := by
      rw [hA, hM]; field_simp; try ring
    have w188328 : M ^ 2 / E.Z ^ 2 ≤ M ^ 2 / 4 :=
      div_le_div_of_nonneg_left (sq_nonneg M) (by norm_num) (by nlinarith)
    linarith
  have h2 : (E.A : ℝ) * w225675 w ≤ M ^ 2 / 8 := by
    have h21 : (E.A : ℝ) * w225675 w ≤ E.g.β * E.Z * q := by
      rw [hA]; exact mul_le_mul_of_nonneg_left w653346 (mul_nonneg w814361.le w019127.le)
    have w376869 : 8 * E.Z * (p ^ 2 * q ^ 3) ≤ E.Z ^ 2 * (p ^ 2 * q ^ 3) :=
      mul_le_mul_of_nonneg_right (by nlinarith) (by positivity)
    have w004267 : 8 * E.Z * p ^ 2 * q ^ 3 ≤ E.g.β := by nlinarith [w376869, hβ]
    have e2 : M ^ 2 / 8 = E.g.β * E.g.β / (8 * p ^ 2 * q ^ 2) := by rw [hM]; field_simp; try ring
    rw [e2, le_div_iff₀ (by positivity)]
    calc (E.A : ℝ) * w225675 w * (8 * p ^ 2 * q ^ 2) ≤ E.g.β * E.Z * q * (8 * p ^ 2 * q ^ 2) :=
          mul_le_mul_of_nonneg_right h21 (by positivity)
      _ = E.g.β * (8 * E.Z * p ^ 2 * q ^ 3) := by ring
      _ ≤ E.g.β * E.g.β := mul_le_mul_of_nonneg_left w004267 w814361.le
  have hX : 2 * ((E.A : ℝ) * (E.A : ℝ) * w530770 (E.S.v040221 u) (E.S.v040221 w) - (E.A : ℝ) * (E.A : ℝ) * w530770 u w +
      2 * ((E.A : ℝ) * w225675 w)) ≤ M ^ 2 := by linarith
  have hsq := Real.sqrt_le_iff.mpr ⟨w646646, hX⟩
  have hfin : w225675 y * √(2 * ((E.A : ℝ) * (E.A : ℝ) * w530770 (E.S.v040221 u) (E.S.v040221 w) -
      (E.A : ℝ) * (E.A : ℝ) * w530770 u w + 2 * ((E.A : ℝ) * w225675 w))) ≤ E.g.β * (E.Z ^ k)⁻¹ := by
    calc _ ≤ q * M := mul_le_mul hny hsq (Real.sqrt_nonneg _) w190203.le
      _ = E.g.β * (E.Z ^ k)⁻¹ := by rw [hM, ← hp]; field_simp
  linarith [w791888, hfin]

theorem w575095 : ∀ κ k : ℕ, ∃ c : ℕ, ∀ E : w541013 L, E.v364617 c →
    ∀ y u : E.w.W.M.F, y.v463997 = 0 → u.v463997 = 0 → w225675 y ≤ E.Z ^ κ →
      E.S.b y (E.S.v885041 (E.A • u)) ≤ E.A * w530770 (E.S.v040221 y) (E.S.v040221 u) + E.g.β * (E.Z ^ k)⁻¹ := by
  intro κ k
  refine ⟨κ + k + 2, fun E hE y u hy hu hny => ?_⟩
  have w512847 := E.w472339
  have w019127 : 0 < E.Z := by linarith
  have hb := w920300.w379801.w844759 E.S y u E.A
  rw [w978571 E hy, w978571 E hu, w883580.w738729 hy] at hb
  have hβ : E.Z ^ (κ + k + 2) ≤ E.g.β := w146503 hE
  have hk : (0 : ℝ) < E.Z ^ k := pow_pos w019127 k
  have e : E.Z ^ (κ + k + 2) * (E.Z ^ k)⁻¹ = E.Z ^ κ * E.Z ^ 2 := by
    rw [pow_add, pow_add]; field_simp; try ring
  have h1 : E.Z ^ (κ + k + 2) * (E.Z ^ k)⁻¹ ≤ E.g.β * (E.Z ^ k)⁻¹ :=
    mul_le_mul_of_nonneg_right hβ (inv_nonneg.2 hk.le)
  have h2 : 2 * w225675 y ≤ E.Z ^ κ * E.Z ^ 2 := by
    have w209487 : (2 : ℝ) ≤ E.Z ^ 2 := by nlinarith
    have hq : 0 ≤ E.Z ^ κ := by positivity
    nlinarith [mul_le_mul hny w209487 (by norm_num) hq, w603083 y]
  linarith [hb, e, h1, h2]

theorem w148655 : ∀ j : ℕ, ∃ c : ℕ, ∀ E : w541013 L, E.v364617 c → E.Z ^ j ≤ Real.sqrt E.g.β := by
  intro j
  refine ⟨2 * j, fun E hE => ?_⟩
  have w019127 : 0 ≤ E.Z := by linarith [E.w472339]
  have h := w146503 hE
  have h2 : (E.Z ^ j) ^ 2 ≤ E.g.β := by
    calc (E.Z ^ j) ^ 2 = E.Z ^ (2 * j) := by ring
      _ ≤ E.g.β := h
  exact (le_abs_self _).trans (Real.abs_le_sqrt h2)

end w920300.w541013

end
