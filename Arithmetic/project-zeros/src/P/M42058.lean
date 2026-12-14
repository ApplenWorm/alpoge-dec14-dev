module
public import P.M21911
public import P.M42796
public import P.M97575
public import P.M68529
public import P.M48304

@[expose] public section

noncomputable section
open scoped BigOperators NumberField NNReal
namespace w920300.w446138.w769367
open w357961 w357961.w080701 w903466 w883580 w883580.Field w920300.v705012

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem v487102 (E : w541013 L) :
    (100 : ℝ) ≤ E.Z ∧ (5 : ℝ) ≤ (E.P : ℝ) ∧ (E.P : ℝ) ≤ E.Z ∧ 1 ≤ Fintype.card E.w.D ∧
      (Fintype.card E.w.D : ℝ) ≤ E.Z ∧ E.w.w809109 ^ 4 ≤ E.Z := by
  have w512847 : (100 : ℝ) ≤ E.Z := E.w472339
  have w460004 : (5 : ℝ) ≤ (E.P : ℝ) := by exact_mod_cast E.w982104
  have w110546 : 1 ≤ Fintype.card E.w.D := w883580.Field.v690086.w178017.v304463 E.w
  have w951789 : (Fintype.card E.w.D : ℝ) ≤ E.w.w809109 := w883580.Field.v690086.w178017.w284840 E.w
  have w336675 : (1 : ℝ) ≤ E.w.w809109 := le_trans (by exact_mod_cast w110546) w951789
  have w881279 := E.w490487
  refine ⟨w512847, w460004, ?_, w110546, ?_, ?_⟩
  · exact le_trans (le_self_pow₀ (by linarith) (by omega)) E.pow_le
  · exact w951789.trans (le_trans (le_self_pow₀ w336675 (by norm_num)) w881279)
  · exact le_trans (pow_le_pow_right₀ w336675 (by norm_num)) w881279

theorem w654594 (E : w541013 L) (hcR : 1 ≤ E.w229224) :
    1 ≤ E.g.β ∧ E.sc.T ≤ E.g.β * E.sc.T ∧ E.g.β ≤ E.g.β * E.sc.T ∧ E.g.β * E.sc.T ≤ E.sc.lo ∧
      (E.g.β * E.sc.T) ^ E.w229224 ≤ E.sc.lo ∧ E.g.β⁻¹ ≤ E.sc.τ ∧ E.sc.Y ≤ 2 * E.sc.lo := by
  obtain ⟨⟨⟨-, w665466⟩, -, -, w874779, w651980, -, -, -, w972640⟩, -⟩ := E.w654594
  have w857782 : (1 : ℝ) ≤ E.sc.T := le_trans (by norm_num) E.sc.w487912
  have w195375 : 1 ≤ E.g.β := le_trans (one_le_pow₀ w857782) w874779
  have w320978 : 1 ≤ E.g.β * E.sc.T := one_le_mul_of_one_le_of_one_le w195375 w857782
  refine ⟨w195375, le_mul_of_one_le_left (by linarith) w195375, le_mul_of_one_le_right (by linarith) w857782,
    le_trans (le_self_pow₀ w320978 (by omega)) w651980, w651980, w665466, w972640⟩

theorem w610124 (E : w541013 L) (hcR : 1 ≤ E.w229224) :
    1 ≤ E.υ ∧ (E.υ : ℝ) ≤ E.Z / 5 + 1 ∧ E.sc.lo ≤ (E.P : ℝ) ^ E.υ ∧ 100 ≤ E.sc.lo := by
  obtain ⟨w512847, w460004, -, -, -, -⟩ := v487102 E
  obtain ⟨-, w231552, -, w299346, -, -, -⟩ := w654594 E hcR
  have hP0 : (0 : ℝ) < (E.P : ℝ) := by linarith
  have w879478 : (100 : ℝ) ≤ E.sc.T := E.sc.w487912
  have w237531 : 100 ≤ E.sc.lo := by linarith
  have w471362 : E.sc.lo ≤ E.sc.lo ^ 2 := le_self_pow₀ (by linarith) (by norm_num)
  have w885369 : E.sc.lo ^ 2 ≤ ((E.P : ℕ) : ℝ) ^ E.υ := E.w512968
  have w734126 : ((E.P : ℕ) : ℝ) ^ E.υ ≤ (E.P : ℕ) * E.sc.lo ^ 2 := E.w059964
  have w592888 : 1 ≤ E.υ := by
    rcases Nat.eq_zero_or_pos E.υ with h | h
    · exfalso
      rw [h, pow_zero] at w885369
      nlinarith
    · exact h
  have w844719 : 1 ≤ Real.log (E.P : ℝ) := by
    rw [Real.le_log_iff_exp_le hP0]
    have := Real.exp_one_lt_d9
    linarith
  have w225177 : (E.υ : ℝ) * Real.log (E.P : ℝ) ≤ Real.log (E.P : ℝ) + 2 * Real.sqrt E.Z := by
    have h1 : Real.log ((E.P : ℝ) ^ E.υ) ≤ Real.log ((E.P : ℝ) * E.sc.lo ^ 2) :=
      Real.log_le_log (pow_pos hP0 _) w734126
    rw [Real.log_pow, Real.log_mul hP0.ne' (by positivity), Real.log_pow] at h1
    have := E.w717163
    push_cast at h1
    linarith
  have hs := Real.sq_sqrt (by linarith : (0 : ℝ) ≤ E.Z)
  have w659897 : 10 ≤ Real.sqrt E.Z := by
    rw [show (10 : ℝ) = Real.sqrt 100 by
      rw [show (100 : ℝ) = 10 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt w512847
  refine ⟨w592888, ?_, w471362.trans w885369, w237531⟩
  have w897146 : (0 : ℝ) ≤ (E.υ : ℝ) - 1 := by
    have : (1 : ℝ) ≤ E.υ := by exact_mod_cast w592888
    linarith
  have h2 : ((E.υ : ℝ) - 1) * 1 ≤ ((E.υ : ℝ) - 1) * Real.log (E.P : ℝ) :=
    mul_le_mul_of_nonneg_left w844719 w897146
  have h3 : 2 * Real.sqrt E.Z ≤ E.Z / 5 := by nlinarith
  nlinarith

theorem w272391 (E : w541013 L) (hcR : 1 ≤ E.w229224) :
    E.sc.lo ≤ E.sc.Y ∧ E.sc.Y ≤ (E.P : ℝ) ^ (E.υ + 1) := by
  obtain ⟨-, w460004, -, -, -, -⟩ := v487102 E
  obtain ⟨-, -, -, -, -, -, w972640⟩ := w654594 E hcR
  obtain ⟨-, -, w006016, -⟩ := w610124 E hcR
  have hP0 : (0 : ℝ) < (E.P : ℝ) := by linarith
  refine ⟨?_, ?_⟩
  · obtain ⟨P', hP'⟩ : E.sc.ω.S.Nonempty := by
      by_contra h
      rw [Finset.not_nonempty_iff_eq_empty] at h
      have := E.sc.ω.w654244
      rw [h, Finset.sum_empty] at this
      exact zero_ne_one this
    exact (E.sc.w694196 P' hP').1.trans (E.sc.w694196 P' hP').2
  · rw [pow_succ]
    have h2 : ((E.P : ℝ)) ^ E.υ * 2 ≤ (E.P : ℝ) ^ E.υ * (E.P : ℝ) :=
      mul_le_mul_of_nonneg_left (by linarith) (pow_pos hP0 _).le
    linarith

theorem w228645 (E : w541013 L) : E.Z ≤ (E.P : ℝ) ^ ⌈E.Z⌉₊ := by
  obtain ⟨-, w460004, -, -, -, -⟩ := v487102 E
  have h1 : E.Z ≤ (⌈E.Z⌉₊ : ℝ) := Nat.le_ceil _
  have h2 : (⌈E.Z⌉₊ : ℝ) ≤ (2 : ℝ) ^ ⌈E.Z⌉₊ := by exact_mod_cast (Nat.lt_two_pow_self).le
  exact h1.trans (h2.trans (pow_le_pow_left₀ (by norm_num) (by linarith) _))

theorem w891010 (E : w541013 L) (hcR : 1 ≤ E.w229224) {m r : ℕ} (w677183 : (m : ℝ) ≤ E.Z) (w449104 : (r : ℝ) ≤ E.Z ^ 3) :
    4 * E.υ * r + 2 * E.υ + (E.υ + 1) * m + ⌈E.Z ^ 2⌉₊ + 1 ≤ ⌈E.Z ^ 5⌉₊ ∧
      3 + 4 * ⌈E.Z⌉₊ + (E.υ + 1) * m + E.υ ≤ ⌈E.Z ^ 2⌉₊ := by
  obtain ⟨w512847, -, -, -, -, -⟩ := v487102 E
  obtain ⟨-, w131186, -, -⟩ := w610124 E hcR
  have w657781 : E.Z ^ 5 ≤ (⌈E.Z ^ 5⌉₊ : ℝ) := Nat.le_ceil _
  have w193936 : E.Z ^ 2 ≤ (⌈E.Z ^ 2⌉₊ : ℝ) := Nat.le_ceil _
  have w203155 : (⌈E.Z ^ 2⌉₊ : ℝ) < E.Z ^ 2 + 1 := Nat.ceil_lt_add_one (by positivity)
  have w102923 : (⌈E.Z⌉₊ : ℝ) < E.Z + 1 := Nat.ceil_lt_add_one (by linarith)
  have w633175 : (0 : ℝ) ≤ E.υ := by positivity
  have hr0 : (0 : ℝ) ≤ r := by positivity
  have hm0 : (0 : ℝ) ≤ m := by positivity
  have w710586 : (E.υ : ℝ) * r ≤ (E.Z / 5 + 1) * E.Z ^ 3 := mul_le_mul w131186 w449104 hr0 (by positivity)
  have w832959 : ((E.υ : ℝ) + 1) * m ≤ (E.Z / 5 + 2) * E.Z := mul_le_mul (by linarith) w677183 hm0 (by positivity)
  have w934531 : (0 : ℝ) ≤ E.Z ^ 3 := by positivity
  have w736493 : E.Z ^ 5 = E.Z ^ 3 * E.Z * E.Z := by ring
  have hZ2 : E.Z ^ 2 * 100 ≤ E.Z ^ 3 := by nlinarith
  have w019326 : E.Z ^ 3 * 100 ≤ E.Z ^ 3 * E.Z := mul_le_mul_of_nonneg_left w512847 w934531
  have w448580 : E.Z ^ 3 * E.Z * 100 ≤ E.Z ^ 3 * E.Z * E.Z :=
    mul_le_mul_of_nonneg_left w512847 (by positivity)
  refine ⟨?_, ?_⟩
  · have : (4 * E.υ * r + 2 * E.υ + (E.υ + 1) * m + ⌈E.Z ^ 2⌉₊ + 1 : ℝ) ≤ ⌈E.Z ^ 5⌉₊ := by
      nlinarith
    exact_mod_cast this
  · have : (3 + 4 * ⌈E.Z⌉₊ + (E.υ + 1) * m + E.υ : ℝ) ≤ ⌈E.Z ^ 2⌉₊ := by
      nlinarith
    exact_mod_cast this

theorem w428802 (E : w541013 L) {a : ℝ} (ha0 : 0 ≤ a) (ha : a ≤ E.Z ^ 3 + 2) {k q : ℕ}
    (hk : (k : ℝ) ≤ 3 * E.Z ^ 5) (w190203 : 0 < q) (hq : (q : ℝ) ≤ (E.P : ℝ) ^ k) :
    a * (Fintype.card E.w.D : ℝ) * Real.log q ≤ E.Z ^ 12 := by
  obtain ⟨w512847, w460004, w144009, -, w522437, -⟩ := v487102 E
  have hP0 : (0 : ℝ) < (E.P : ℝ) := by linarith
  have w094685 : (1 : ℝ) ≤ q := by exact_mod_cast w190203
  have w142431 : Real.log q ≤ k * Real.log (E.P : ℝ) := by
    rw [← Real.log_pow]
    exact Real.log_le_log (by linarith) hq
  have w011886 : Real.log (E.P : ℝ) ≤ E.Z := (Real.log_le_sub_one_of_pos hP0).trans (by linarith)
  have w569273 : 0 ≤ Real.log (E.P : ℝ) := Real.log_nonneg (by linarith)
  have w563214 : 0 ≤ Real.log q := Real.log_nonneg w094685
  have hk' : (k : ℝ) * Real.log (E.P : ℝ) ≤ 3 * E.Z ^ 5 * E.Z :=
    mul_le_mul hk w011886 w569273 (by positivity)
  have w934531 : 2 ≤ E.Z ^ 3 := le_trans (by norm_num) (le_trans w512847 (le_self_pow₀ (by linarith) (by norm_num)))
  calc a * (Fintype.card E.w.D : ℝ) * Real.log q ≤ (2 * E.Z ^ 3) * E.Z * (3 * E.Z ^ 5 * E.Z) := by
        gcongr
        · linarith
        · linarith
    _ = 6 * E.Z ^ 10 := by ring
    _ ≤ E.Z ^ 2 * E.Z ^ 10 := by gcongr; nlinarith
    _ = E.Z ^ 12 := by ring

theorem w220274 (E : w541013 L) : 125 * E.Z ^ 4 ≤ (E.P : ℝ) ^ (3 + 4 * ⌈E.Z⌉₊) := by
  obtain ⟨w512847, w460004, -, -, -, -⟩ := v487102 E
  have h1 := w228645 E
  calc 125 * E.Z ^ 4 ≤ (E.P : ℝ) ^ 3 * ((E.P : ℝ) ^ ⌈E.Z⌉₊) ^ 4 := by
        gcongr
        · calc (125 : ℝ) = 5 ^ 3 := by norm_num
            _ ≤ (E.P : ℝ) ^ 3 := by gcongr
    _ = (E.P : ℝ) ^ (3 + 4 * ⌈E.Z⌉₊) := by ring

theorem w639141 (E : w541013 L) (hcR : 1 ≤ E.w229224) {m r : ℕ} (w677183 : (m : ℝ) ≤ E.Z)
    (w449104 : (r : ℝ) ≤ E.Z ^ 3) {Q : ℝ} (hQ : (E.P : ℝ) ^ ⌈E.Z ^ 2⌉₊ ≤ Q) {x : ℝ} (hx0 : 0 ≤ x)
    (hx : x ≤ E.sc.Y) :
    4 * ((r : ℝ) + 1) * (Fintype.card E.w.D : ℝ) * x ^ m / Q ≤ E.sc.τ / 8 := by
  obtain ⟨w512847, w460004, -, -, w522437, -⟩ := v487102 E
  obtain ⟨w195375, w231552, w222431, w299346, -, w665466, -⟩ := w654594 E hcR
  obtain ⟨-, -, w006016, -⟩ := w610124 E hcR
  obtain ⟨-, hY⟩ := w272391 E hcR
  obtain ⟨-, hN2⟩ := w891010 E hcR w677183 w449104
  have hP0 : (0 : ℝ) < (E.P : ℝ) := by linarith
  have hP1 : (1 : ℝ) ≤ (E.P : ℝ) := by linarith
  have w307765 : 0 < Q := lt_of_lt_of_le (pow_pos hP0 _) hQ
  have w814361 : 0 < E.g.β := by linarith
  have hA : 32 * (((r : ℝ) + 1) * (Fintype.card E.w.D : ℝ)) ≤ 125 * E.Z ^ 4 := by
    have h1 : ((r : ℝ) + 1) * (Fintype.card E.w.D : ℝ) ≤ (2 * E.Z ^ 3) * E.Z := by
      have w934531 : 1 ≤ E.Z ^ 3 := by nlinarith
      gcongr
      linarith
    nlinarith [pow_nonneg (by linarith : (0 : ℝ) ≤ E.Z) 4]
  have hxm : x ^ m ≤ (E.P : ℝ) ^ ((E.υ + 1) * m) := by
    rw [pow_mul]
    exact pow_le_pow_left₀ hx0 (hx.trans hY) m
  have w010988 : E.g.β ≤ (E.P : ℝ) ^ E.υ := w222431.trans (w299346.trans w006016)
  have key : 32 * (((r : ℝ) + 1) * (Fintype.card E.w.D : ℝ)) * x ^ m * E.g.β ≤ Q := by
    calc 32 * (((r : ℝ) + 1) * (Fintype.card E.w.D : ℝ)) * x ^ m * E.g.β
        ≤ (E.P : ℝ) ^ (3 + 4 * ⌈E.Z⌉₊) * (E.P : ℝ) ^ ((E.υ + 1) * m) * (E.P : ℝ) ^ E.υ := by
          gcongr
          exact hA.trans (w220274 E)
      _ = (E.P : ℝ) ^ (3 + 4 * ⌈E.Z⌉₊ + (E.υ + 1) * m + E.υ) := by ring
      _ ≤ (E.P : ℝ) ^ ⌈E.Z ^ 2⌉₊ := pow_le_pow_right₀ hP1 hN2
      _ ≤ Q := hQ
  rw [div_le_iff₀ w307765]
  have h2 : 32 * (((r : ℝ) + 1) * (Fintype.card E.w.D : ℝ)) * x ^ m ≤ E.g.β⁻¹ * Q := by
    rw [le_inv_mul_iff₀ w814361]
    linarith
  have h3 : E.g.β⁻¹ * Q ≤ E.sc.τ * Q := mul_le_mul_of_nonneg_right w665466 w307765.le
  nlinarith

theorem w404479 (E : w541013 L) (hcR : 1 ≤ E.w229224) {c m r : ℕ} (hc : c ≤ E.w229224) (w677183 : (m : ℝ) ≤ E.Z)
    (w449104 : (r : ℝ) ≤ E.Z ^ 3) {Q : ℝ} (hQ : (E.P : ℝ) ^ ⌈E.Z ^ 2⌉₊ ≤ Q) :
    E.sc.Y ^ m * (E.g.β * E.sc.T) ^ c ≤ Q := by
  obtain ⟨w512847, w460004, -, -, -, -⟩ := v487102 E
  obtain ⟨w195375, -, -, -, w651980, -, -⟩ := w654594 E hcR
  obtain ⟨-, -, w006016, w237531⟩ := w610124 E hcR
  obtain ⟨w726002, hY⟩ := w272391 E hcR
  obtain ⟨-, hN2⟩ := w891010 E hcR w677183 w449104
  have hP1 : (1 : ℝ) ≤ (E.P : ℝ) := by linarith
  have w857782 : (1 : ℝ) ≤ E.sc.T := le_trans (by norm_num) E.sc.w487912
  have w320978 : 1 ≤ E.g.β * E.sc.T := one_le_mul_of_one_le_of_one_le w195375 w857782
  calc E.sc.Y ^ m * (E.g.β * E.sc.T) ^ c ≤ (E.P : ℝ) ^ ((E.υ + 1) * m) * (E.P : ℝ) ^ E.υ := by
        gcongr
        · rw [pow_mul]; exact pow_le_pow_left₀ (by linarith) hY m
        · exact (pow_le_pow_right₀ w320978 hc).trans (w651980.trans w006016)
    _ = (E.P : ℝ) ^ ((E.υ + 1) * m + E.υ) := by ring
    _ ≤ (E.P : ℝ) ^ ⌈E.Z ^ 2⌉₊ := pow_le_pow_right₀ hP1 (by omega)
    _ ≤ Q := hQ

theorem w130052 (E : w541013 L) (hcR : 1 ≤ E.w229224) {c r : ℕ} (hc : c ≤ E.w229224) (w449104 : (r : ℝ) ≤ E.Z ^ 3)
    (hT : E.Z ^ 12 ≤ E.sc.T) :
    E.sc.T ^ c ≤ (E.P : ℝ) ^ E.υ ∧
      8 * ((r : ℝ) + 1) * (Fintype.card E.w.D : ℝ) / (E.P : ℝ) ^ E.υ ≤ E.sc.τ ∧
      E.w.w809109 ^ 4 * (E.P : ℝ) ≤ (E.P : ℝ) ^ E.υ := by
  obtain ⟨w512847, w460004, w144009, -, w522437, w611012⟩ := v487102 E
  obtain ⟨w195375, w231552, w222431, w299346, w651980, w665466, -⟩ := w654594 E hcR
  obtain ⟨-, -, w006016, w237531⟩ := w610124 E hcR
  have hP0 : (0 : ℝ) < (E.P : ℝ) := by linarith
  have w857782 : (1 : ℝ) ≤ E.sc.T := le_trans (by norm_num) E.sc.w487912
  have w320978 : 1 ≤ E.g.β * E.sc.T := one_le_mul_of_one_le_of_one_le w195375 w857782
  have w885369 : E.sc.lo ^ 2 ≤ ((E.P : ℕ) : ℝ) ^ E.υ := E.w512968
  have hZ2 : E.Z * E.Z ≤ E.Z ^ 12 := by
    rw [← pow_two]; exact pow_le_pow_right₀ (by linarith) (by norm_num)
  refine ⟨?_, ?_, ?_⟩
  · calc E.sc.T ^ c ≤ (E.g.β * E.sc.T) ^ c := by gcongr
      _ ≤ (E.g.β * E.sc.T) ^ E.w229224 := pow_le_pow_right₀ w320978 hc
      _ ≤ (E.P : ℝ) ^ E.υ := w651980.trans w006016
  · have hu0 : 0 < (E.P : ℝ) ^ E.υ := pow_pos hP0 _
    have w814361 : 0 < E.g.β := by linarith
    have hA : 8 * ((r : ℝ) + 1) * (Fintype.card E.w.D : ℝ) ≤ E.sc.T := by
      have w934531 : 1 ≤ E.Z ^ 3 := by nlinarith
      have h1 : 8 * ((r : ℝ) + 1) * (Fintype.card E.w.D : ℝ) ≤ 8 * (2 * E.Z ^ 3) * E.Z := by
        gcongr
        linarith
      have h2 : 8 * (2 * E.Z ^ 3) * E.Z ≤ E.Z ^ 12 := by
        have : E.Z ^ 12 = E.Z ^ 4 * E.Z ^ 8 := by ring
        have w376869 : 16 ≤ E.Z ^ 8 := by nlinarith [pow_le_pow_right₀ (by linarith : (1:ℝ) ≤ E.Z) (by norm_num : 1 ≤ 8)]
        nlinarith [pow_nonneg (by linarith : (0 : ℝ) ≤ E.Z) 4]
      linarith
    rw [div_le_iff₀ hu0]
    have h1 : 8 * ((r : ℝ) + 1) * (Fintype.card E.w.D : ℝ) * E.g.β ≤ (E.P : ℝ) ^ E.υ := by
      calc 8 * ((r : ℝ) + 1) * (Fintype.card E.w.D : ℝ) * E.g.β ≤ (E.g.β * E.sc.T) * (E.g.β * E.sc.T) := by
            nlinarith
        _ = (E.g.β * E.sc.T) ^ 2 := by ring
        _ ≤ E.sc.lo ^ 2 := by gcongr
        _ ≤ _ := w885369
    have h2 : 8 * ((r : ℝ) + 1) * (Fintype.card E.w.D : ℝ) ≤ E.g.β⁻¹ * (E.P : ℝ) ^ E.υ := by
      rw [le_inv_mul_iff₀ w814361]; linarith
    have h3 : E.g.β⁻¹ * (E.P : ℝ) ^ E.υ ≤ E.sc.τ * (E.P : ℝ) ^ E.υ := mul_le_mul_of_nonneg_right w665466 hu0.le
    linarith
  · have h1 : E.w.w809109 ^ 4 * (E.P : ℝ) ≤ E.Z * E.Z := mul_le_mul w611012 w144009 hP0.le (by linarith)
    linarith

end w920300.w446138.w769367

end
