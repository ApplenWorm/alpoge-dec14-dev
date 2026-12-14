module

public import P.M92805
public import P.M78906
public import P.M66326
public import P.M24888
public import P.M19182
public import P.M52190
public import P.M60906
public import P.M94723

@[expose] public section

namespace w920300.v850939.w272450

open w883580 w883580.Field.v690086

variable (L : Type) [Field L] [NumberField L] [IsGalois ℚ L]

namespace w286119

theorem w474117 (B : ℝ) : ∀ᶠ x : ℝ in Filter.atTop, 2 * |B| * Real.log x ≤ x := by
  have h2 : (0 : ℝ) < 2 * |B| + 1 := by positivity
  have h := Real.isLittleO_log_id_atTop.bound (c := 1 / (2 * |B| + 1)) (by positivity)
  filter_upwards [h, Filter.eventually_ge_atTop 1] with x hx hx1
  have hl : 0 ≤ Real.log x := Real.log_nonneg hx1
  simp only [Real.norm_eq_abs, id, abs_of_nonneg hl, abs_of_nonneg (by linarith : (0 : ℝ) ≤ x)] at hx
  have h3 : (2 * |B| + 1) * Real.log x ≤ x := by
    calc (2 * |B| + 1) * Real.log x ≤ (2 * |B| + 1) * (1 / (2 * |B| + 1) * x) :=
          mul_le_mul_of_nonneg_left hx h2.le
      _ = x := by field_simp
  nlinarith

theorem w671133 {T : ℝ} (hT : 1 ≤ T) {i j : ℕ} (h : i ≤ j) : T ^ i ≤ T ^ j := pow_le_pow_right₀ hT h

theorem w604224 (T : ℝ) (c : ℕ) : ((T ^ c)⁻¹ / T) ^ 4 = (T ^ ((c + 1) * 4))⁻¹ := by
  rw [div_eq_mul_inv, ← mul_inv, ← pow_succ, inv_pow, ← pow_mul]

theorem v476605 {T x v : ℝ} (hT : 1 ≤ T) (w254762 : x ≤ T) (a : ℕ) (w573381 : v ≤ T ^ a * x) :
    v * T ≤ T ^ (a + 2) := by
  have h1 : T ^ a * x ≤ T ^ a * T := mul_le_mul_of_nonneg_left w254762 (by positivity)
  calc v * T ≤ T ^ a * T * T := mul_le_mul_of_nonneg_right (w573381.trans h1) (by linarith)
    _ = T ^ (a + 2) := by ring

end w286119

theorem w938210 (w₀ : w178017 L) (c c' : ℕ) (hc : 2 ≤ c) :
    ∃ B : ℝ, ∀ᶠ x : ℝ in Filter.atTop, ∃ (w : w178017 L) (sc : w816080) (h : ℝ),
      w.tov166225 = w₀.tov166225 ∧ sc.T = x ^ c ∧ sc.e = (sc.T ^ c)⁻¹ ∧ sc.τ = (sc.e / sc.T) ^ 4 ∧
      1 ≤ h ∧ h ≤ x ^ B ∧ (∀ h' : ℝ, h ≤ h' → h' ≤ h * x → w108486 w c B x sc h') ∧
      ∀ g : w566519, h ≤ g.β → g.β ≤ h * x → (g.K : ℝ) ≤ sc.T → Real.exp (g.K * g.η) ≤ sc.T →
        w.w819806 c' sc g sc.T ∧ (g.β * sc.T) ^ c' ≤ sc.G ∧ g.β⁻¹ ≤ sc.τ := by
  classical
  obtain ⟨d, hd⟩ : ∃ n : ℕ, n = Module.finrank ℚ L := ⟨_, rfl⟩
  have w110546 : 1 ≤ d := hd ▸ Module.finrank_pos
  obtain ⟨a, ha⟩ : ∃ n : ℕ, n = 5 * c + c' + 4 := ⟨_, rfl⟩
  obtain ⟨cm, w672386⟩ : ∃ n : ℕ, n = c + c' := ⟨_, rfl⟩
  obtain ⟨W, hW⟩ : ∃ n : ℕ, n = (a + 2) * cm := ⟨_, rfl⟩
  obtain ⟨w164232, w328808⟩ : ∃ n : ℕ, n = (W + c) * 20 + W * c := ⟨_, rfl⟩
  obtain ⟨E, hE⟩ : ∃ n : ℕ, n = w164232 + cm * (d + 1) := ⟨_, rfl⟩
  obtain ⟨A, hA⟩ : ∃ n : ℕ, n = c * (E + 3 * d * cm) + 1 := ⟨_, rfl⟩
  have w537358 : 1 ≤ W := by
    have : 0 < (a + 2) * cm := Nat.mul_pos (by omega) (by omega)
    omega
  have w739633 : (W + c) * 20 ≤ w164232 := by rw [w328808]; exact le_add_right le_rfl
  have w292249 : W * c ≤ w164232 := by rw [w328808]; exact le_add_left le_rfl
  have w445303 : W ≤ w164232 := (by omega : W ≤ (W + c) * 20).trans w739633
  have hLE : w164232 ≤ E := by rw [hE]; exact le_add_right le_rfl
  have w001386 : W ≤ E := w445303.trans hLE
  have w427030 : c * cm * (3 * d) ≤ A := by rw [hA]; nlinarith [Nat.zero_le (c * E)]
  obtain ⟨B', C, w819175, w223238⟩ := w482337 L (A := (A : ℝ)) (by exact_mod_cast (by omega : 0 < A))
  obtain ⟨w966200, w919088, w915064, w947525⟩ := w₀.tov166225.w736494 C
  let w₁ : w178017 L := { w₀ with w809109 := w966200, m0 := w919088, w949725 := w947525 }
  have hw₁ : C ≤ w₁.w809109 := w915064
  obtain ⟨w809348, hBt⟩ : ∃ r : ℝ, r = |B'| + 1 + ((c * a : ℕ) : ℝ) := ⟨_, rfl⟩
  have w646960 : 0 ≤ w809348 := by rw [hBt]; positivity
  refine ⟨w809348, ?_⟩
  filter_upwards [w223238 w₁ hw₁, w286119.w474117 w809348, Filter.eventually_ge_atTop (max 100 C),
    Real.tendsto_log_atTop.eventually_ge_atTop (max (w₁.w809109 ^ 10) (Real.log 2))] with x hx w463900 w447473 w922451
  have w117650 : (100 : ℝ) ≤ x := (le_max_left _ _).trans w447473
  have hxC : C ≤ x := (le_max_right _ _).trans w447473
  have hx1 : (1 : ℝ) ≤ x := by linarith
  have hx0 : (0 : ℝ) < x := by linarith
  have w242979 : w₁.w809109 ^ 10 ≤ Real.log x := (le_max_left _ _).trans w922451
  have w667311 : Real.log 2 ≤ Real.log x := (le_max_right _ _).trans w922451
  have w308160 : 0 ≤ Real.log x := Real.log_nonneg hx1
  obtain ⟨T, hT⟩ : ∃ T : ℝ, T = x ^ c := ⟨_, rfl⟩
  have w254762 : x ≤ T := by rw [hT]; exact le_self_pow₀ hx1 (by omega)
  have w857782 : 1 ≤ T := hx1.trans w254762
  have w404670 : 0 < T := by linarith
  have w879478 : 100 ≤ T := w117650.trans w254762
  have w547807 : x ^ 2 ≤ T := by rw [hT]; exact pow_le_pow_right₀ hx1 hc
  obtain ⟨ζ, hζ⟩ : ∃ z : ℝ, z = (T ^ cm)⁻¹ := ⟨_, rfl⟩
  have hζ1 : ζ ≤ 1 := by rw [hζ]; exact inv_le_one_of_one_le₀ (one_le_pow₀ w857782)
  have w396909 : 0 ≤ ζ := by rw [hζ]; exact inv_nonneg.2 (pow_pos w404670 _).le
  have w955495 : x ^ (-((A : ℝ) / (3 * (Module.finrank ℚ L : ℝ)))) ≤ ζ := by
    rw [← hd]
    have w579870 : (0 : ℝ) < 3 * d := by positivity
    have w354342 : ((c * cm : ℕ) : ℝ) ≤ (A : ℝ) / (3 * d) := by
      rw [le_div_iff₀ w579870]; exact_mod_cast w427030
    calc x ^ (-((A : ℝ) / (3 * d))) ≤ x ^ (-((c * cm : ℕ) : ℝ)) :=
          Real.rpow_le_rpow_of_exponent_le hx1 (neg_le_neg w354342)
      _ = ζ := by rw [Real.rpow_neg hx0.le, Real.rpow_natCast, hζ, hT, pow_mul]
  obtain ⟨w', ω, Y, hH, w916902, -, w972640, w408618, w487907, w503192, hΛ⟩ := hx ζ w955495 hζ1
  rw [Real.rpow_natCast] at w972640
  rw [← hd] at hΛ
  have hxA : x ^ A = T ^ (E + 3 * d * cm) * x := by rw [hA, hT, ← pow_mul, pow_succ]
  have w756927 : T ^ E ≤ T ^ (E + 3 * d * cm) := w286119.w671133 w857782 (by omega)
  have hYE : T ^ E ≤ (Y : ℝ) :=
    calc T ^ E ≤ T ^ (E + 3 * d * cm) * x := w756927.trans (le_mul_of_one_le_right (pow_pos w404670 _).le hx1)
      _ = x ^ A := hxA.symm
      _ ≤ Y := w972640
  have w871634 : C * T ^ E ≤ (Y : ℝ) :=
    calc C * T ^ E ≤ x * T ^ (E + 3 * d * cm) := mul_le_mul hxC w756927 (pow_pos w404670 _).le hx0.le
      _ = x ^ A := by rw [hxA]; ring
      _ ≤ Y := w972640
  have w722820 : (1 : ℝ) ≤ Y := (one_le_pow₀ w857782).trans hYE
  have w597482 : (0 : ℝ) < Y := by linarith
  have w827815 : T ^ w164232 ≤ ω.Λ := by
    have hz : ζ ^ (d + 1) * T ^ E = T ^ w164232 := by
      rw [hζ, hE, inv_pow, ← pow_mul, pow_add, mul_comm (T ^ w164232), ← mul_assoc,
        inv_mul_cancel₀ (pow_ne_zero _ w404670.ne'), one_mul]
    calc T ^ w164232 = ζ ^ (d + 1) * (C * T ^ E) / C := by
          rw [← hz, mul_div_assoc, mul_div_cancel_left₀ _ w819175.ne']
      _ ≤ ζ ^ (d + 1) * Y / C :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left w871634 (pow_nonneg w396909 _)) w819175.le
      _ ≤ ω.Λ := hΛ
  have hce : (T ^ c)⁻¹ ≤ 1 / T := by
    rw [one_div]
    exact inv_anti₀ w404670 (by simpa using w286119.w671133 w857782 (by omega : 1 ≤ c))
  have w146394 : Real.log (2 * (Y : ℝ)) ≤ w809348 * Real.log x := by
    rw [Real.log_mul (by norm_num) w597482.ne']
    have h1 : Real.log Y ≤ B' * Real.log x := by
      have := Real.log_le_log w597482 w408618
      rwa [Real.log_rpow hx0] at this
    have h2 : B' * Real.log x ≤ |B'| * Real.log x := mul_le_mul_of_nonneg_right (le_abs_self _) w308160
    have h3 : 0 ≤ ((c * a : ℕ) : ℝ) * Real.log x := mul_nonneg (Nat.cast_nonneg _) w308160
    have h4 : w809348 * Real.log x = |B'| * Real.log x + Real.log x + ((c * a : ℕ) : ℝ) * Real.log x := by
      rw [hBt]; ring
    linarith
  have hn : ((⌈x⌉₊ : ℕ) : ℝ) ≤ 2 * x := by have := Nat.ceil_lt_add_one hx0.le; linarith
  have w998374 : ((⌈x⌉₊ : ℕ) : ℝ) * Real.log (2 * (Y : ℝ)) ≤ T := by
    have w978750 : 0 ≤ Real.log (2 * (Y : ℝ)) := Real.log_nonneg (by linarith)
    calc ((⌈x⌉₊ : ℕ) : ℝ) * Real.log (2 * (Y : ℝ)) ≤ (2 * x) * (w809348 * Real.log x) :=
          mul_le_mul hn w146394 w978750 (by linarith)
      _ = x * (2 * |w809348| * Real.log x) := by rw [abs_of_nonneg w646960]; ring
      _ ≤ x * x := mul_le_mul_of_nonneg_left w463900 hx0.le
      _ = x ^ 2 := by ring
      _ ≤ T := w547807
  let sc : w816080 :=
    { ω := ω, n := ⌈x⌉₊, T := T, e := (T ^ c)⁻¹, τ := ((T ^ c)⁻¹ / T) ^ 4, G := T ^ W, lo := Y,
      Y := 2 * Y, w694196 := w503192, w098468 := Nat.ceil_pos.2 hx0, w746105 := w998374, w487912 := w879478,
      w935568 := by simpa using w286119.w671133 w857782 w537358, w126749 := inv_pos.2 (pow_pos w404670 c), w174030 := hce,
      w282656 := pow_pos (div_pos (inv_pos.2 (pow_pos w404670 c)) w404670) 4, w840497 := le_rfl,
      w659948 := by
        rw [div_inv_eq_mul, ← pow_add, ← pow_mul]
        exact (w286119.w671133 w857782 w739633).trans w827815 }
  have w674706 : ∀ v : ℝ, T ^ a ≤ v → v ≤ T ^ a * x → ∀ k : ℕ, k ≤ cm → (v * T) ^ k ≤ T ^ W := by
    intro v hv1 w291978 k hk
    have w961853 : 0 ≤ v := (pow_pos w404670 a).le.trans hv1
    calc (v * T) ^ k ≤ (T ^ (a + 2)) ^ k :=
          pow_le_pow_left₀ (mul_nonneg w961853 w404670.le) (w286119.v476605 w857782 w254762 a w291978) k
      _ = T ^ ((a + 2) * k) := by rw [← pow_mul]
      _ ≤ T ^ W := w286119.w671133 w857782 (by rw [hW]; exact Nat.mul_le_mul_left _ hk)
  have w079977 : ∀ v : ℝ, T ^ a ≤ v → 100 * T * v⁻¹ ≤ ((T ^ c)⁻¹ / T) ^ 4 := by
    intro v hv1
    rw [w286119.w604224]
    have hp : 100 * T * T ^ ((c + 1) * 4) ≤ v := by
      calc 100 * T * T ^ ((c + 1) * 4) ≤ T * T * T ^ ((c + 1) * 4) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right w879478 w404670.le) (pow_pos w404670 _).le
        _ = T ^ ((c + 1) * 4 + 2) := by ring
        _ ≤ T ^ a := w286119.w671133 w857782 (by omega)
        _ ≤ v := hv1
    have w961853 : 0 < v := lt_of_lt_of_le (pow_pos w404670 a) hv1
    rw [← div_eq_mul_inv, div_le_iff₀ w961853, ← div_eq_inv_mul, le_div_iff₀ (pow_pos w404670 _)]
    linarith
  have w589462 : ∀ v : ℝ, T ^ a ≤ v → v⁻¹ ≤ ((T ^ c)⁻¹ / T) ^ 4 := fun v hv1 => by
    have := w079977 v hv1
    have w961853 : 0 ≤ v⁻¹ := inv_nonneg.2 ((pow_pos w404670 a).le.trans hv1)
    have h2 : v⁻¹ ≤ 100 * T * v⁻¹ := by nlinarith
    linarith
  have w827547 : ∀ k : ℕ, k ≤ cm → ζ ≤ (T ^ k)⁻¹ := fun k hk => by
    rw [hζ]; exact inv_anti₀ (pow_pos w404670 k) (w286119.w671133 w857782 hk)
  have hfl : ⌊(Y : ℝ)⌋₊ = Y := Nat.floor_natCast Y
  have w593843 : ∀ k : ℕ, k ≤ cm → w'.w183439 ω ⌊(Y : ℝ)⌋₊ (T ^ k)⁻¹ := fun k hk => by
    rw [hfl]; exact w178017.w183439.mono w' (w827547 k hk) w487907
  have w120066 : w'.w809109 ^ 10 ≤ Real.log x := by rw [w916902]; exact w242979
  have hlo : (Y : ℝ) = ((⌊(Y : ℝ)⌋₊ : ℕ) : ℝ) := by rw [hfl]
  refine ⟨w', sc, T ^ a, hH, hT, rfl, rfl, one_le_pow₀ w857782, ?_, ?_, ?_⟩
  · rw [hT, ← pow_mul, ← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hx1 (by rw [hBt]; linarith [abs_nonneg B'])
  · intro h' w420040 w004599
    have w462571 := w674706 h' w420040 w004599 c (by omega)
    exact
      { w487912 := le_of_eq hT.symm
        n_eq := rfl
        w174030 := le_rfl
        w669941 := w589462 h' w420040
        w422166 := w079977 h' w420040
        w712866 := (w286119.w671133 w857782 (by omega : c ≤ a)).trans w420040
        w406919 := w462571.trans ((w286119.w671133 w857782 w001386).trans hYE)
        w659948 := w462571.trans ((w286119.w671133 w857782 w445303).trans w827815)
        w537392 := hlo
        thin := w178017.w183439.v879284 w' (w593843 c (by omega))
        w272391 := le_rfl
        w771002 := w146394
        w919198 := w462571
        w445622 := by
          show (T ^ W) ^ c ≤ ω.Λ
          rw [← pow_mul]
          exact (w286119.w671133 w857782 w292249).trans w827815
        w294370 := w593843 c (by omega)
        w490487 := w120066 }
  · intro g hg1 hg2 hK w354342
    have w462571 := w674706 g.β hg1 hg2 c' (by omega)
    refine ⟨⟨⟨hK, w354342, (w286119.w671133 w857782 (by omega : c' ≤ a)).trans hg1,
        w462571.trans ((w286119.w671133 w857782 w001386).trans hYE),
        w462571.trans ((w286119.w671133 w857782 w445303).trans w827815), hlo,
        w178017.w183439.v879284 w' (w593843 c' (by omega)), le_rfl⟩, w593843 c' (by omega), ?_⟩,
      w462571, w589462 g.β hg1⟩
    calc w'.w809109 ^ 10 ≤ Real.log x := w120066
      _ ≤ x := (Real.log_le_sub_one_of_pos hx0).trans (by linarith)
      _ ≤ T := w254762

end w920300.v850939.w272450
