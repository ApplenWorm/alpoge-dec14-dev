module
public import P.M30361
public import P.M28827

@[expose] public section

noncomputable section
namespace w439130.v648205.w626428
namespace w362550

theorem w543898 {x y : ℤ} (h : x ≠ y) : (1 : ℝ) ≤ |(x : ℝ) - y| := by
  have h' : (1 : ℤ) ≤ |x - y| := Int.one_le_abs (sub_ne_zero.mpr h)
  have h'' : (1 : ℝ) ≤ ((|x - y| : ℤ) : ℝ) := by exact_mod_cast h'
  simpa using h''

theorem w973673 {q₀ q₁ q₂ a b X : ℝ} (ha : 1 ≤ |a|) (hb : 1 ≤ |b|) (hab : 1 ≤ |a - b|)
    (h₀ : |q₀| ≤ X) (h₁ : |q₀ + q₁ * a + q₂ * a ^ 2| ≤ |a| * X)
    (h₂ : |q₀ + q₁ * b + q₂ * b ^ 2| ≤ |b| * X) : |q₂| ≤ 3 * X := by
  have hX : 0 ≤ X := (abs_nonneg _).trans h₀
  have ha0 : a ≠ 0 := by rintro rfl; norm_num at ha
  have w055743 : b ≠ 0 := by rintro rfl; norm_num at hb
  have w110892 : a - b ≠ 0 := by intro h; rw [h] at hab; norm_num at hab
  have w723904 : b - a ≠ 0 := by intro h; apply w110892; linarith
  have w759487 : q₂ = q₀ / (a * b) + (q₀ + q₁ * a + q₂ * a ^ 2) / (a * (a - b)) +
      (q₀ + q₁ * b + q₂ * b ^ 2) / (b * (b - a)) := by
    field_simp
    ring
  have t₀ : |q₀ / (a * b)| ≤ X := by
    rw [abs_div, abs_mul]
    exact (div_le_self (abs_nonneg _) (one_le_mul_of_one_le_of_one_le ha hb)).trans h₀
  have t₁ : |(q₀ + q₁ * a + q₂ * a ^ 2) / (a * (a - b))| ≤ X := by
    rw [abs_div, abs_mul, div_le_iff₀ (by positivity)]
    have := mul_le_mul_of_nonneg_left hab (mul_nonneg hX (abs_nonneg a))
    linarith
  have t₂ : |(q₀ + q₁ * b + q₂ * b ^ 2) / (b * (b - a))| ≤ X := by
    have hba : 1 ≤ |b - a| := by rwa [abs_sub_comm]
    rw [abs_div, abs_mul, div_le_iff₀ (by positivity)]
    have := mul_le_mul_of_nonneg_left hba (mul_nonneg hX (abs_nonneg b))
    linarith
  rw [w759487]
  calc _ ≤ |q₀ / (a * b)| + |(q₀ + q₁ * a + q₂ * a ^ 2) / (a * (a - b))| +
        |(q₀ + q₁ * b + q₂ * b ^ 2) / (b * (b - a))| := abs_add_three _ _ _
    _ ≤ 3 * X := by linarith

theorem w090077 {q₀ q₁ q₂ a X : ℝ} (ha : 1 ≤ |a|) (h₀ : |q₀| ≤ X)
    (h₁ : |q₀ + q₁ * a + q₂ * a ^ 2| ≤ |a| * X) : |q₁| ≤ 2 * X + |q₂| * |a| := by
  have hX : 0 ≤ X := (abs_nonneg _).trans h₀
  have w759487 : q₁ * a = (q₀ + q₁ * a + q₂ * a ^ 2) - q₀ - q₂ * a ^ 2 := by ring
  have h : |q₁| * |a| ≤ |a| * X + X + |q₂| * |a| ^ 2 := by
    rw [← abs_mul, w759487]
    calc _ ≤ |q₀ + q₁ * a + q₂ * a ^ 2 - q₀| + |q₂ * a ^ 2| := abs_sub _ _
      _ ≤ |q₀ + q₁ * a + q₂ * a ^ 2| + |q₀| + |q₂ * a ^ 2| := by gcongr; exact abs_sub _ _
      _ ≤ _ := by rw [abs_mul, abs_pow]; linarith
  have ha0 : 0 < |a| := by linarith
  have w093696 : X ≤ |a| * X := le_mul_of_one_le_left hX ha
  have h' : |q₁| * |a| ≤ (2 * X + |q₂| * |a|) * |a| := by nlinarith
  exact le_of_mul_le_mul_right h' ha0

theorem w349708 {γ : ℕ → ℕ → ℝ} (hγ : w476273 γ 48) {r e : ℝ} (he : 0 < e) (K₂ : ℝ)
    (hK₂ : 1 ≤ K₂) : ∃ w241775 : ℝ, 0 ≤ w241775 ∧ ∀ s u₀ v₀ a b : ℝ, 1 ≤ s → w923736 e s u₀ v₀ →
      |w650713 (w529298 r + γ) u₀ v₀| ≤ s ^ 27 →
      |w650713 (w529298 r + γ) (u₀ + a) (v₀ + b)| ≤ s ^ 27 → 1 ≤ |a| → |a| ≤ s ^ 12 →
      |b| ≤ K₂ * |a| * s ^ 6 →
      |w593185 (w529298 r + γ) 1 0 u₀ v₀ * a + w593185 (w529298 r + γ) 0 1 u₀ v₀ * b| ≤
        w241775 * a ^ 2 * s ^ 30 := by
  have hW : w476273 (w529298 r + γ) 54 := (w764559 r).add (hγ.mono (by norm_num))
  have hK : (1 : ℝ) ≤ 1 + 1 / e := by
    have : 0 < 1 / e := by positivity
    linarith
  set C : ℝ := 20 * w560409 (w529298 r + γ) * (1 + 1 / e) ^ 7 * K₂ ^ 3 with hC
  have w819175 : 0 ≤ C := by have := w447574 (w529298 r + γ); positivity
  refine ⟨C + 2, by linarith, ?_⟩
  intro s u₀ v₀ a b hs w046396 h0 h1 w350689 ha hb
  have ha0 : a ≠ 0 := by rintro rfl; norm_num at w350689
  have w702062 : 0 < |a| := by linarith
  obtain ⟨hu, w573381⟩ := w046396.v434802 he hs
  have hm : |b / a| ≤ K₂ * s ^ 6 := by
    rw [abs_div, div_le_iff₀ w702062]
    linarith
  have key := w675966 hW (N := 2) (by norm_num) hK hK₂ hs hu w573381 hm ha
  rw [w553253, div_mul_cancel₀ b ha0] at key
  norm_num at key
  have w745081 :
      (w593185 (w529298 r + γ) 1 0 u₀ v₀
          + w593185 (w529298 r + γ) 0 1 u₀ v₀ * (b / a)) * a
        = w593185 (w529298 r + γ) 1 0 u₀ v₀ * a
          + w593185 (w529298 r + γ) 0 1 u₀ v₀ * b := by
    field_simp
  rw [w745081] at key
  have hCe : 20 * w560409 (w529298 r + γ) * (1 + e⁻¹) ^ 7 * K₂ ^ 3 = C := by rw [hC, one_div]
  rw [hCe] at key
  have w158765 : 1 ≤ a ^ 2 := by nlinarith [sq_abs a]
  have w836159 : s ^ 27 ≤ a ^ 2 * s ^ 30 := by
    calc s ^ 27 ≤ s ^ 30 := pow_le_pow_right₀ hs (by norm_num)
      _ ≤ a ^ 2 * s ^ 30 := le_mul_of_one_le_left (by positivity) w158765
  rw [abs_le] at key h0 h1 ⊢
  constructor <;> nlinarith [key.1, key.2, h0.1, h0.2, h1.1, h1.2]

theorem w337850 {a a' b b' w221945 w888863 w241775 c s r e : ℝ} (hs : 0 < s) (w958467 : 0 ≤ w241775)
    (w795422 : 0 < r * e ^ 2) (h₁ : |w221945 * a + w888863 * b| ≤ w241775 * a ^ 2 * s ^ 30)
    (h₂ : |w221945 * a' + w888863 * b'| ≤ w241775 * a' ^ 2 * s ^ 30) (hT : r * e ^ 2 * s ^ 36 ≤ |w888863|)
    (ha : |a| ≤ c * s ^ 2) (ha' : |a'| ≤ c * s ^ 2) (hc : 2 * w241775 * c ^ 3 ≤ r * e ^ 2 / 2) :
    |a * b' - a' * b| ≤ 1 / 2 := by
  have w557112 : (a * b' - a' * b) * w888863 =
      a * (w221945 * a' + w888863 * b') - a' * (w221945 * a + w888863 * b) := by ring
  have w629137 : 0 ≤ c * s ^ 2 := (abs_nonneg a).trans ha
  have e₁ : a' ^ 2 ≤ (c * s ^ 2) ^ 2 := by rw [← sq_abs a']; gcongr
  have e₂ : a ^ 2 ≤ (c * s ^ 2) ^ 2 := by rw [← sq_abs a]; gcongr
  have w014709 : |a| * a' ^ 2 ≤ c ^ 3 * s ^ 6 := by
    calc |a| * a' ^ 2 ≤ (c * s ^ 2) * (c * s ^ 2) ^ 2 := by gcongr
      _ = c ^ 3 * s ^ 6 := by ring
  have w956398 : |a'| * a ^ 2 ≤ c ^ 3 * s ^ 6 := by
    calc |a'| * a ^ 2 ≤ (c * s ^ 2) * (c * s ^ 2) ^ 2 := by gcongr
      _ = c ^ 3 * s ^ 6 := by ring
  have k₁ : |a * b' - a' * b| * |w888863| ≤ 2 * w241775 * c ^ 3 * s ^ 36 := by
    rw [← abs_mul, w557112]
    calc _ ≤ |a * (w221945 * a' + w888863 * b')| + |a' * (w221945 * a + w888863 * b)| := abs_sub _ _
      _ ≤ |a| * (w241775 * a' ^ 2 * s ^ 30) + |a'| * (w241775 * a ^ 2 * s ^ 30) := by
          rw [abs_mul, abs_mul]; gcongr
      _ = w241775 * s ^ 30 * (|a| * a' ^ 2 + |a'| * a ^ 2) := by ring
      _ ≤ w241775 * s ^ 30 * (c ^ 3 * s ^ 6 + c ^ 3 * s ^ 6) := by gcongr
      _ = 2 * w241775 * c ^ 3 * s ^ 36 := by ring
  have k₂ : |a * b' - a' * b| * (r * e ^ 2 * s ^ 36) ≤ (1 / 2) * (r * e ^ 2 * s ^ 36) := by
    calc _ ≤ |a * b' - a' * b| * |w888863| := by gcongr
      _ ≤ 2 * w241775 * c ^ 3 * s ^ 36 := k₁
      _ ≤ (r * e ^ 2 / 2) * s ^ 36 := by gcongr
      _ = _ := by ring
  exact le_of_mul_le_mul_right k₂ (by positivity)

theorem w607839 {H₀ H₁ H₂ p₁ p₂ a a' c s C₃ : ℝ} (hs : 1 ≤ s) (hc1 : c ≤ 1) (w512983 : 0 ≤ C₃)
    (w350689 : 1 ≤ |a|) (w440422 : 1 ≤ |a'|) (w824370 : 1 ≤ |a - a'|) (ha : |a| ≤ c * s ^ 2)
    (ha' : |a'| ≤ c * s ^ 2) (h₀ : |H₀| ≤ s ^ 27) (h₁ : |H₁| ≤ s ^ 27) (h₂ : |H₂| ≤ s ^ 27)
    (j₁ : |H₁ - (H₀ + p₁ * a + p₂ * a ^ 2)| ≤ C₃ * |a| ^ 3 * s ^ 18)
    (j₂ : |H₂ - (H₀ + p₁ * a' + p₂ * a' ^ 2)| ≤ C₃ * |a'| ^ 3 * s ^ 18)
    (w696009 : 5 * (1 + C₃) ≤ s) : |p₁| ≤ s ^ 33 ∧ |p₂| ≤ 3 * ((1 + C₃) * s ^ 27) := by
  have hs0 : 0 < s := by linarith
  obtain ⟨X, hX⟩ : ∃ X : ℝ, X = s ^ 27 + C₃ * s ^ 22 := ⟨_, rfl⟩
  have hq : ∀ t H : ℝ, 1 ≤ |t| → |t| ≤ c * s ^ 2 → |H| ≤ s ^ 27 →
      |H - (H₀ + p₁ * t + p₂ * t ^ 2)| ≤ C₃ * |t| ^ 3 * s ^ 18 →
      |H₀ + p₁ * t + p₂ * t ^ 2| ≤ |t| * X := by
    intro t H w038255 ht hH hj
    have w082701 : |t| ^ 2 ≤ s ^ 4 := by
      calc |t| ^ 2 ≤ (c * s ^ 2) ^ 2 := by gcongr
        _ ≤ (1 * s ^ 2) ^ 2 := by gcongr; linarith [abs_nonneg t]
        _ = s ^ 4 := by ring
    have hQ : |H₀ + p₁ * t + p₂ * t ^ 2| ≤ s ^ 27 + C₃ * |t| ^ 3 * s ^ 18 := by
      have := abs_sub_abs_le_abs_sub H (H - (H₀ + p₁ * t + p₂ * t ^ 2))
      rw [sub_sub_cancel] at this
      have h' : |H₀ + p₁ * t + p₂ * t ^ 2| ≤ |H| + |H - (H₀ + p₁ * t + p₂ * t ^ 2)| := by
        have := abs_sub H (H - (H₀ + p₁ * t + p₂ * t ^ 2))
        rwa [sub_sub_cancel] at this
      linarith
    have hst : s ^ 27 ≤ |t| * s ^ 27 := le_mul_of_one_le_left (by positivity) w038255
    have hC : C₃ * |t| ^ 3 * s ^ 18 ≤ |t| * (C₃ * s ^ 22) := by
      calc C₃ * |t| ^ 3 * s ^ 18 = |t| * (C₃ * |t| ^ 2 * s ^ 18) := by ring
        _ ≤ |t| * (C₃ * s ^ 4 * s ^ 18) := by gcongr
        _ = |t| * (C₃ * s ^ 22) := by ring
    rw [hX]
    nlinarith
  have hq₁ := hq a H₁ w350689 ha h₁ j₁
  have hq₂ := hq a' H₂ w440422 ha' h₂ j₂
  have w966046 : |H₀| ≤ X := by
    have : 0 ≤ C₃ * s ^ 22 := by positivity
    linarith
  have hp₂ : |p₂| ≤ 3 * X := w973673 w350689 w440422 w824370 w966046 hq₁ hq₂
  have hp₁ : |p₁| ≤ 2 * X + |p₂| * |a| := w090077 w350689 w966046 hq₁
  have hXs : X ≤ (1 + C₃) * s ^ 27 := by
    have : s ^ 22 ≤ s ^ 27 := pow_le_pow_right₀ hs (by norm_num)
    have : C₃ * s ^ 22 ≤ C₃ * s ^ 27 := by gcongr
    linarith
  have w759730 : 0 ≤ X := (abs_nonneg _).trans w966046
  refine ⟨?_, by linarith⟩
  have w122819 : s ≤ s ^ 4 := by
    calc s = s ^ 1 := (pow_one s).symm
      _ ≤ s ^ 4 := pow_le_pow_right₀ hs (by norm_num)
  have hac : |a| ≤ s ^ 2 := by
    calc |a| ≤ c * s ^ 2 := ha
      _ ≤ 1 * s ^ 2 := by gcongr
      _ = s ^ 2 := one_mul _
  have hX1 : X ≤ X * s ^ 2 := le_mul_of_one_le_right w759730 (one_le_pow₀ hs)
  have hpa : |p₂| * |a| ≤ 3 * X * s ^ 2 := by
    calc |p₂| * |a| ≤ (3 * X) * s ^ 2 := by gcongr
      _ = 3 * X * s ^ 2 := by ring
  calc |p₁| ≤ 5 * X * s ^ 2 := by linarith
    _ ≤ 5 * ((1 + C₃) * s ^ 27) * s ^ 2 := by gcongr
    _ = (5 * (1 + C₃)) * s ^ 29 := by ring
    _ ≤ s ^ 4 * s ^ 29 := by gcongr; linarith
    _ = s ^ 33 := by ring

theorem w012100 {γ : ℕ → ℕ → ℝ} (hγ : w476273 γ 48) {r e : ℝ} (hr : 0 < r) (he : 0 < e) :
    ∃ c s₀ : ℝ, 0 < c ∧ 1 ≤ s₀ ∧ ∀ s u₀ v₀ a b a' b' : ℝ, s₀ ≤ s →
      w923736 e s u₀ v₀ → w923736 e s (u₀ + a) (v₀ + b) → w923736 e s (u₀ + a') (v₀ + b') →
      |w650713 (w529298 r + γ) u₀ v₀| ≤ s ^ 27 →
      |w650713 (w529298 r + γ) (u₀ + a) (v₀ + b)| ≤ s ^ 27 →
      |w650713 (w529298 r + γ) (u₀ + a') (v₀ + b')| ≤ s ^ 27 →
      1 ≤ |a| → 1 ≤ |a'| → 1 ≤ |a - a'| → |a| ≤ c * s ^ 2 → |a'| ≤ c * s ^ 2 →
      (|a * b' - a' * b| ≤ 1 / 2 → a * b' - a' * b = 0) → False := by
  obtain ⟨K₂, s₁, hK₂, hs₁, w784412⟩ := w959793 hγ hr he
  obtain ⟨s₃, hs₃, w672845⟩ := w047672 hγ hr he
  obtain ⟨w241775, w958467, w745081⟩ := w349708 hγ (r := r) he K₂ hK₂
  obtain ⟨κ, s₄, hκ, hs₄, w312436⟩ := w337773 hγ hr he
  have hW : w476273 (w529298 r + γ) 54 := (w764559 r).add (hγ.mono (by norm_num))
  have hK : (1 : ℝ) ≤ 1 + 1 / e := by
    have : 0 < 1 / e := by positivity
    linarith
  obtain ⟨C₃, w512983⟩ : ∃ C : ℝ, C = 20 * w560409 (w529298 r + γ) * (1 + 1 / e) ^ 7 * K₂ ^ 3 :=
    ⟨_, rfl⟩
  have w345238 : 0 ≤ C₃ := by rw [w512983]; have := w447574 (w529298 r + γ); positivity
  have w795422 : 0 < r * e ^ 2 := by positivity
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = min 1 (r * e ^ 2 / (4 * (w241775 + 1))) := ⟨_, rfl⟩
  have hc0 : 0 < c := hc ▸ lt_min one_pos (by positivity)
  have hc1 : c ≤ 1 := hc ▸ min_le_left _ _
  have w009678 : c ≤ r * e ^ 2 / (4 * (w241775 + 1)) := hc ▸ min_le_right _ _
  have hc3 : 2 * w241775 * c ^ 3 ≤ r * e ^ 2 / 2 := by
    have h4 : 4 * (w241775 + 1) * c ≤ r * e ^ 2 := by
      rw [le_div_iff₀ (by positivity)] at w009678; linarith
    have : c ^ 3 ≤ c := by
      calc c ^ 3 ≤ c ^ 1 := pow_le_pow_of_le_one hc0.le hc1 (by norm_num)
        _ = c := pow_one c
    calc 2 * w241775 * c ^ 3 ≤ 2 * w241775 * c := by gcongr
      _ ≤ 2 * (w241775 + 1) * c := by gcongr; linarith
      _ = (4 * (w241775 + 1) * c) / 2 := by ring
      _ ≤ r * e ^ 2 / 2 := by gcongr
  have h3 : 0 ≤ 3 * (1 + C₃) / κ := by positivity
  refine ⟨c, 1 + s₁ + s₃ + s₄ + 3 * (1 + C₃) / κ + 5 * (1 + C₃), hc0, by linarith, ?_⟩
  intro s u₀ v₀ a b a' b' hs hb₀ hb₁ hb₂ hv₀ hv₁ hv₂ w350689 w440422 w824370 ha ha' hD
  have hs1 : 1 ≤ s := by linarith
  have hs0 : 0 < s := by linarith
  have hcs : c * s ^ 2 ≤ s ^ 12 := by
    calc c * s ^ 2 ≤ 1 * s ^ 2 := by gcongr
      _ = s ^ 2 := one_mul _
      _ ≤ s ^ 12 := pow_le_pow_right₀ hs1 (by norm_num)
  obtain ⟨hu, w573381⟩ := hb₀.v434802 he hs1
  have w718680 : |b| ≤ K₂ * |a| * s ^ 6 := by
    have := w784412 s u₀ v₀ (u₀ + a) (v₀ + b) (by linarith) hb₀ hb₁ hv₀ hv₁ (by simpa using w350689)
      (by simpa using ha.trans hcs)
    simpa using this
  have w267618 : |b'| ≤ K₂ * |a'| * s ^ 6 := by
    have := w784412 s u₀ v₀ (u₀ + a') (v₀ + b') (by linarith) hb₀ hb₂ hv₀ hv₂ (by simpa using w440422)
      (by simpa using ha'.trans hcs)
    simpa using this
  have hl₁ := w745081 s u₀ v₀ a b hs1 hb₀ hv₀ hv₁ w350689 (ha.trans hcs) w718680
  have hl₂ := w745081 s u₀ v₀ a' b' hs1 hb₀ hv₀ hv₂ w440422 (ha'.trans hcs) w267618
  have hT := w672845 s u₀ v₀ (by linarith) hb₀ hv₀
  have hD0 : a * b' - a' * b = 0 := hD (w337850 hs0 w958467 w795422 hl₁ hl₂ hT ha ha' hc3)
  have ha0 : a ≠ 0 := by rintro rfl; norm_num at w350689
  have w702062 : 0 < |a| := by linarith
  obtain ⟨m, w206037⟩ : ∃ m : ℝ, m = b / a := ⟨_, rfl⟩
  have hmb : m * a = b := by rw [w206037]; exact div_mul_cancel₀ b ha0
  have w816919 : m * a' = b' := by
    rw [w206037, div_mul_eq_mul_div, div_eq_iff ha0]; linarith
  have hm : |m| ≤ K₂ * s ^ 6 := by
    rw [w206037, abs_div, div_le_iff₀ w702062]; linarith
  have j₁ := w675966 hW (N := 3) (by norm_num) hK hK₂ hs1 hu w573381 hm (ha.trans hcs)
  have j₂ := w675966 hW (N := 3) (by norm_num) hK hK₂ hs1 hu w573381 hm (ha'.trans hcs)
  rw [w111321, hmb, ← w512983] at j₁
  rw [w111321, w816919, ← w512983] at j₂
  obtain ⟨hp₁, hp₂⟩ := w607839 hs1 hc1 w345238 w350689 w440422 w824370 ha ha' hv₀ hv₁ hv₂ j₁ j₂
    (by linarith)
  have hκs := w312436 s u₀ v₀ m (by linarith) hb₀ hv₀ hp₁
  have w874173 : 3 * (1 + C₃) / κ < s ^ 3 := by
    have : s ≤ s ^ 3 := by
      calc s = s ^ 1 := (pow_one s).symm
        _ ≤ s ^ 3 := pow_le_pow_right₀ hs1 (by norm_num)
    linarith
  rw [div_lt_iff₀ hκ] at w874173
  have : 3 * ((1 + C₃) * s ^ 27) < κ * s ^ 30 := by
    calc 3 * ((1 + C₃) * s ^ 27) = 3 * (1 + C₃) * s ^ 27 := by ring
      _ < s ^ 3 * κ * s ^ 27 := by gcongr
      _ = κ * s ^ 30 := by ring
  linarith

theorem w510662 (x₁ y₁ x₂ y₂ : ℤ) (h : |(x₁ : ℝ) * y₂ - x₂ * y₁| ≤ 1 / 2) :
    (x₁ : ℝ) * y₂ - x₂ * y₁ = 0 := by
  have hc : ((x₁ * y₂ - x₂ * y₁ : ℤ) : ℝ) = (x₁ : ℝ) * y₂ - x₂ * y₁ := by push_cast; ring
  rw [← hc] at h ⊢
  by_contra w713276
  have h0 : x₁ * y₂ - x₂ * y₁ ≠ 0 := by exact_mod_cast w713276
  have h1 : (1 : ℝ) ≤ |((x₁ * y₂ - x₂ * y₁ : ℤ) : ℝ)| := by exact_mod_cast Int.one_le_abs h0
  linarith

end w362550

open w362550 in
theorem w812503 : w952875 := by
  intro g r e hr he hg
  obtain ⟨c, s₀, hc, hs₀, H⟩ := w012100 (w136059 hg) (r := (r : ℝ)) (by exact_mod_cast hr) he
  refine ⟨c, s₀ ^ 12, hc, fun Y hY z hinj w054873 w046396 => ?_⟩
  by_contra w713276
  simp only [not_exists, not_lt] at w713276
  have w597482 : 0 ≤ Y := le_trans (by positivity) hY
  obtain ⟨s, w039754⟩ : ∃ s : ℝ, s = Y ^ (1 / 12 : ℝ) := ⟨_, rfl⟩
  have hs0 : 0 ≤ s := w039754 ▸ Real.rpow_nonneg w597482 _
  have w462571 : ∀ (n : ℕ) (x : ℝ), x = n / 12 → Y ^ x = s ^ n := by
    intro n x hx
    rw [w039754, ← Real.rpow_natCast, ← Real.rpow_mul w597482, hx]
    congr 1
    ring
  have w894943 : Y = s ^ 12 := by rw [← w462571 12 1 (by norm_num), Real.rpow_one]
  have w306891 : Y ^ (1 / 6 : ℝ) = s ^ 2 := w462571 2 _ (by norm_num)
  have h32 : Y ^ (3 / 2 : ℝ) = s ^ 18 := w462571 18 _ (by norm_num)
  have w750025 : Y ^ (9 / 4 : ℝ) = s ^ 27 := w462571 27 _ (by norm_num)
  have hs : s₀ ≤ s := by
    rw [w894943] at hY
    exact le_of_pow_le_pow_left₀ (by norm_num) hs0 hY
  rw [w306891] at w054873
  rw [h32, w894943] at w046396
  rw [w750025] at w713276
  have w171581 : ∀ i, w923736 e s ((z i).1 : ℝ) ((z i).2 : ℝ) := w046396
  have w107972 : ∀ i, |w650713 (w529298 r + w605156 g) ((z i).1 : ℝ) ((z i).2 : ℝ)| ≤ s ^ 27 := by
    intro i
    rw [← v994837 hg]
    exact w713276 i
  have hne' : ∀ i j : Fin 3, i ≠ j → (z i).1 ≠ (z j).1 := fun i j hij h => hij (hinj h)
  have hw : ∀ i j, |((z i).1 : ℝ) - (z j).1| ≤ c * s ^ 2 := fun i j =>
    abs_sub_le_iff.mpr ⟨w054873 i j, w054873 j i⟩
  refine H s ((z 0).1) ((z 0).2) (((z 1).1 : ℝ) - (z 0).1) (((z 1).2 : ℝ) - (z 0).2)
    (((z 2).1 : ℝ) - (z 0).1) (((z 2).2 : ℝ) - (z 0).2) hs (w171581 0) ?_ ?_ (w107972 0) ?_ ?_
    (w543898 (hne' 1 0 (by decide))) (w543898 (hne' 2 0 (by decide)))
    ?_ (hw 1 0) (hw 2 0) ?_
  · convert w171581 1 using 1 <;> ring
  · convert w171581 2 using 1 <;> ring
  · convert w107972 1 using 3 <;> ring
  · convert w107972 2 using 3 <;> ring
  · convert w543898 (hne' 1 2 (by decide)) using 2
    ring
  · intro h
    have := w510662 ((z 1).1 - (z 0).1) ((z 1).2 - (z 0).2) ((z 2).1 - (z 0).1)
      ((z 2).2 - (z 0).2)
    push_cast at this
    exact this h

end w439130.v648205.w626428
