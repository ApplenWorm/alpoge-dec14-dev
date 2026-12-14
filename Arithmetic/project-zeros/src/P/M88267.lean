module
public import P.M02168
public import P.M72005
public import P.M28188
public import P.M67785
public import P.M76403

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace w920300.v193216.w058697

open w883580 w357961 w357961.w080701 w903466 w920300.w047857 w920300.Filter

theorem w445407 : ∃ C₁ c₁ : ℕ, ∀ C c : ℕ, C₁ ≤ C → c₁ ≤ c →
    ∀ {w : w883580.w178017} {sc : w816080} {g : w566519} {ε Θ : ℝ} {κ m k N w990750 q' : ℕ} [NeZero N] [NeZero w990750] [NeZero q']
      {𝓔 : Finset (w536022 κ m → ℤ)} {w563352 : Finset (w536022 κ k → ℤ)} {ϖ : ℝ≥0} {R i₀ kl w202795 : ℕ} {δ : ℝ},
    w111917 c sc g → w648824.w841544 sc → 0 < ε → κ = ⌈ε⁻¹ ^ 2⌉₊ → (m : ℝ) ≤ Θ → (κ : ℝ) ≤ Θ → 100 ≤ Θ →
    (C : ℝ) ≤ Θ → Θ ^ c ≤ sc.T → (ϖ : ℝ) = 2 / 5 * (g.β * Real.exp (i₀ * g.η)) → (ϖ : ℝ) * Θ ^ C ≤ R →
    (R : ℝ) ≤ ϖ * sc.T → Function.Injective (w877402 𝓔 N) →
    (∀ x α, |(w877402 𝓔 N x α : ℝ)| ≤ N * (C : ℝ) ^ m * ((κ : ℝ) * m) ^ C) → Real.log N ≤ Θ → sc.T ^ c ≤ N →
    Θ ^ (1000 * C) ≤ sc.T → 1 ≤ k → k < m → Function.Injective (w877402 w563352 w990750) → w563352.Nonempty →
    (∀ x α, |(w877402 w563352 w990750 x α : ℝ)| ≤ w990750 * (C : ℝ) ^ k * ((κ : ℝ) * k) ^ C) →
    (w990750 : ℝ) * (C : ℝ) ^ k * ((κ : ℝ) * k) ^ C * sc.T ^ 4 ≤ N → (q' : ℝ) * sc.T ^ c ≤ w990750 →
    v477383.v974137 (w204465 (w := w) 𝓔 N ϖ R) (Θ ^ C) (100 * m) (w648824.v670591 sc 7) →
    v477383.w623087 (w954675 (w := w) w563352 w990750 ϖ R) (v477383.w062687 (5 * k : ℝ≥0) id (w204465 w563352 w990750 ϖ R)) (w648824.v670591 sc 6) → 0 ≤ δ →
    ∀ ζ : ∀ β : w536022 κ k, w551197 w sc q' (w437361 g i₀ kl w202795 β), (∀ β, w648824.w464626 (ζ β)) →
    Le (w137588 (𝓔 := w563352) (N₁ := q')) (w204465 (w := w) w563352 w990750 ϖ R)
      (w889322.smul (5 * k : ℝ≥0) (w889322.v361912 fun β => (ζ β).tow889322)) δ →
    Le (w275601 (k := k) 𝓔 N (N₁ := q')) (w204465 (w := w) 𝓔 N ϖ R)
      (v477383.add (w889322.w780036 ((m - k : ℕ) : ℝ≥0)) (w889322.smul ((4 * m + k : ℕ) : ℝ≥0) (w889322.v361912 fun β => (ζ β).tow889322)))
      (C₁ * (δ + (m + 1) * w648824.v670591 sc 7)) := by
  obtain ⟨Co, w313712⟩ := v193216.w422470
  refine ⟨3 * Co + 108, 12, ?_⟩
  intro C c hC hc w sc g ε Θ κ m k N w990750 q' _ _ _ 𝓔 w563352 ϖ R i₀ kl w202795 δ w106278 w889606 hε hκ w394628 w263410 hΘ w641282 w731313 hϖ
    w209166 w099861 hinj w700477 w587115 w936300 w671688 w578897 w815056 w411925 w713276 w637335 w624311 hq' w245098 w752278 hδ ζ hζ hle
  have w879478 : (100 : ℝ) ≤ sc.T := sc.w487912
  have w404670 : (0 : ℝ) < sc.T := by linarith
  have w857782 : (1 : ℝ) ≤ sc.T := by linarith
  have w252885 : (62500 : ℝ) ≤ sc.T :=
    le_trans (by norm_num : (62500 : ℝ) ≤ 10 ^ 5) (le_trans (pow_le_pow_right₀ (by norm_num) (by norm_num)) w889606.1)
  have w821773 : 1 ≤ C := by omega
  have w650868 : (1 : ℝ) ≤ Θ := by linarith
  have hm1 : 1 ≤ m := by omega
  have w293533 : (1 : ℝ) ≤ m := by exact_mod_cast hm1
  have hkm' : (k : ℝ) ≤ m := by exact_mod_cast w815056.le
  have w384567 : (k : ℝ) ≤ Θ := hkm'.trans w394628
  have w169478 : (1 : ℝ) ≤ κ := by
    have : 0 < κ := by rw [hκ]; exact Nat.ceil_pos.mpr (by positivity)
    exact_mod_cast this
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne N)
  have w667482 : (1 : ℝ) ≤ w990750 := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne w990750)
  have w060353 : (1 : ℝ) ≤ C := by exact_mod_cast w821773
  have w261925 : Θ ^ 1000 ≤ sc.T := le_trans (pow_le_pow_right₀ w650868 (by omega)) w671688
  have w183414 : Θ ≤ sc.T ^ (1 / 1000 : ℝ) := w859960.w529934 (by linarith) w261925
  have w612204 : Θ ^ C ≤ sc.T ^ (1 / 1000 : ℝ) :=
    w859960.w529934 (by positivity) (by rw [← pow_mul, mul_comm]; exact w671688)
  have w245485 : Θ ^ 2 ≤ sc.T := le_trans (pow_le_pow_right₀ w650868 (by norm_num)) w261925
  have w335803 : Θ ^ 3 ≤ Θ ^ C := pow_le_pow_right₀ w650868 (by omega)
  have w596111 : Θ ^ 11 ≤ Θ ^ C := pow_le_pow_right₀ w650868 (by omega)
  have w154330 : Real.log sc.T ≤ Θ := by
    have w236722 : sc.T ≤ sc.T ^ c := le_self_pow₀ w857782 (by omega)
    exact (Real.log_le_log w404670 (w236722.trans w936300)).trans w587115
  have w116903 : 0 < w648824.v670591 sc 6 := Real.rpow_pos_of_pos w404670 _
  have w122121 : w648824.v670591 sc 6 ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos w857782 (by norm_num)
  have hlo : Real.log (w648824.v670591 sc 6)⁻¹ ≤ Θ := by
    unfold w648824.v670591
    rw [Real.log_inv, Real.log_rpow w404670]
    have : 0 ≤ Real.log sc.T := Real.log_nonneg w857782
    linarith
  have w766460 : w648824.v670591 sc 6 ≤ w648824.v670591 sc 7 := Real.rpow_le_rpow_of_exponent_le w857782 (by norm_num)
  have w881168 : 0 ≤ w648824.v670591 sc 7 := (Real.rpow_pos_of_pos w404670 _).le
  have w813904 : sc.T ^ c ≤ g.β := w106278.2.2.2.1
  have w845218 : 0 < (ϖ : ℝ) := by rw [hϖ]; have := g.w751549; positivity
  have w070453 : 2 / 5 * sc.T ≤ (ϖ : ℝ) := by
    rw [hϖ]
    have he : 1 ≤ Real.exp (i₀ * g.η) := Real.one_le_exp (by have := g.w890138; positivity)
    have w236722 : sc.T ≤ sc.T ^ c := le_self_pow₀ w857782 (by omega)
    have w814361 := g.w751549
    have : sc.T ≤ g.β * Real.exp (i₀ * g.η) := w236722.trans (w813904.trans (le_mul_of_one_le_right w814361.le he))
    linarith
  have w376800 : Θ ^ C ≤ (R : ℝ) / ϖ := by rw [le_div_iff₀ w845218, mul_comm]; exact w209166
  have w715732 : 100 / (ϖ : ℝ) ≤ w648824.v670591 sc 6 := by
    have h1 : 100 / (ϖ : ℝ) ≤ 250 / sc.T := by rw [div_le_div_iff₀ w845218 w404670]; linarith
    exact h1.trans (w859960.w671604 sc w252885)
  have w990521 : (w990750 : ℝ) ≤ N := by
    have hP1 : 1 ≤ (C : ℝ) ^ k := one_le_pow₀ w060353
    have hP2 : 1 ≤ ((κ : ℝ) * k) ^ C :=
      one_le_pow₀ (one_le_mul_of_one_le_of_one_le w169478 (by exact_mod_cast w578897))
    have w169846 : 1 ≤ sc.T ^ 4 := one_le_pow₀ w857782
    calc (w990750 : ℝ) ≤ w990750 * (C : ℝ) ^ k := le_mul_of_one_le_right (by positivity) hP1
      _ ≤ w990750 * (C : ℝ) ^ k * ((κ : ℝ) * k) ^ C := le_mul_of_one_le_right (by positivity) hP2
      _ ≤ w990750 * (C : ℝ) ^ k * ((κ : ℝ) * k) ^ C * sc.T ^ 4 := le_mul_of_one_le_right (by positivity) w169846
      _ ≤ N := w624311
  have w701298 : Real.log w990750 ≤ Θ := (Real.log_le_log (by linarith) w990521).trans w587115
  obtain ⟨w381003, w330490⟩ := w859960.w899114 (A := (N : ℝ)) (κ := (κ : ℝ)) (j := m) (C := C) hΘ hN1 w587115
    w821773 w641282 w169478 w263410 hm1 w394628
  obtain ⟨w336079, w465506⟩ := w859960.w899114 (A := (w990750 : ℝ)) (κ := (κ : ℝ)) (j := k) (C := C) hΘ w667482 w701298
    w821773 w641282 w169478 w263410 w578897 w384567
  have w327485 : 100 * Θ ≤ Θ ^ 2 := by rw [sq]; exact mul_le_mul_of_nonneg_right hΘ (by linarith)
  have w872913 : Θ * (Θ + 1) = Θ ^ 2 + Θ := by ring
  have w428159 : (κ : ℝ) * (m + 1) ≤ 2 * Θ ^ 2 := by
    have := mul_le_mul w263410 (by linarith : (m : ℝ) + 1 ≤ Θ + 1) (by positivity) (by linarith)
    linarith
  have w896118 : (κ : ℝ) * (k + 1) ≤ 2 * Θ ^ 2 := by
    have := mul_le_mul w263410 (by linarith : (k : ℝ) + 1 ≤ Θ + 1) (by positivity) (by linarith)
    linarith
  have w351557 : ∀ v : v617641, ((w364621 v : ℝ≥0) : ℝ) ≤ 4 := fun v => by cases v <;> norm_num [w364621]
  have w691835 : Real.log (w648824.v670591 sc 6)⁻¹ ≤ Θ ^ 2 := hlo.trans (by linarith)
  have w134803 : ∀ v, v477383.w790130 (w889322.smul (w364621 v) (v211162 (w := w) m v (w877402 𝓔 N))) (R / ϖ) (w648824.v670591 sc 6) := by
    intro v X hX
    obtain ⟨u, hu, hd⟩ := w859960.w083807 (w := w) hinj w381003 w700477 hΘ hm1 w394628 w428159 w330490
      (δ := w648824.v670591 sc 6 / 4) (by positivity) (by linarith)
      (w859960.w652066 w116903 (by norm_num) hlo (by linarith) hΘ) v X hX
    refine ⟨w364621 v • u, (hu.smul (w364621 v)).mono ?_, ?_⟩
    · calc ((w364621 v : ℝ≥0) : ℝ) * Θ ^ 10 ≤ 4 * Θ ^ 10 := mul_le_mul_of_nonneg_right (w351557 v) (by positivity)
        _ ≤ Θ * Θ ^ 10 := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        _ = Θ ^ 11 := by ring
        _ ≤ Θ ^ C := w596111
        _ ≤ R / ϖ := w376800
    · change dist (w364621 v • u) (w364621 v • (v211162 (w := w) m v (w877402 𝓔 N)).Y X) ≤ w648824.v670591 sc 6
      rw [w903466.v039638]
      calc ((w364621 v : ℝ≥0) : ℝ) * dist u ((v211162 (w := w) m v (w877402 𝓔 N)).Y X) ≤ 4 * (w648824.v670591 sc 6 / 4) :=
            mul_le_mul (w351557 v) hd dist_nonneg (by norm_num)
        _ = w648824.v670591 sc 6 := by ring
  have w913782 : ∀ v, v477383.w790130 (w889322.smul (w364621 v) (v211162 (w := w) k v (w877402 w563352 w990750))) (R / ϖ) (w648824.v670591 sc 6) := by
    intro v X hX
    obtain ⟨u, hu, hd⟩ := w859960.w083807 (w := w) w411925 w336079 w637335 hΘ w578897 w384567 w896118 w465506
      (δ := w648824.v670591 sc 6 / 4) (by positivity) (by linarith)
      (w859960.w652066 w116903 (by norm_num) hlo (by linarith) hΘ) v X hX
    refine ⟨w364621 v • u, (hu.smul (w364621 v)).mono ?_, ?_⟩
    · calc ((w364621 v : ℝ≥0) : ℝ) * Θ ^ 10 ≤ 4 * Θ ^ 10 := mul_le_mul_of_nonneg_right (w351557 v) (by positivity)
        _ ≤ Θ * Θ ^ 10 := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        _ = Θ ^ 11 := by ring
        _ ≤ Θ ^ C := w596111
        _ ≤ R / ϖ := w376800
    · change dist (w364621 v • u) (w364621 v • (v211162 (w := w) k v (w877402 w563352 w990750)).Y X) ≤ w648824.v670591 sc 6
      rw [w903466.v039638]
      calc ((w364621 v : ℝ≥0) : ℝ) * dist u ((v211162 (w := w) k v (w877402 w563352 w990750)).Y X) ≤ 4 * (w648824.v670591 sc 6 / 4) :=
            mul_le_mul (w351557 v) hd dist_nonneg (by norm_num)
        _ = w648824.v670591 sc 6 := by ring
  have hρ : ∀ v : v617641, ((w945523 m k v : ℝ≥0) : ℝ) ≤ Θ := by
    intro v
    cases v with
    | none => simp only [w945523, NNReal.coe_zero]; linarith
    | some a =>
      simp only [w945523, NNReal.coe_natCast]
      exact (Nat.cast_le.mpr (Nat.sub_le m k)).trans w394628
  have w189869 : 0 < w648824.v670591 sc 6 / (8 * Θ) := by positivity
  have w375702 : w648824.v670591 sc 6 / (8 * Θ) ≤ 1 := by
    rw [div_le_one (by positivity)]; linarith
  have w764455 : Real.log (w648824.v670591 sc 6 / (8 * Θ))⁻¹ ≤ Θ ^ 2 :=
    w859960.w652066 w116903 (by linarith) hlo (by linarith) hΘ
  have w428154 : ∀ v, v477383.w790130 (w889322.smul (w364621 v) (v477383.w062687 (w945523 m k v) id (v211162 (w := w) k v (w877402 w563352 w990750))))
      (R / ϖ) (w648824.v670591 sc 6) := by
    intro v X hX
    obtain ⟨u₁, hu₁, hd₁⟩ := w859960.w083807 (w := w) w411925 w336079 w637335 hΘ w578897 w384567 w896118 w465506 w189869 w375702 w764455 v X hX
    obtain ⟨w188269, hu₂, hd₂⟩ := w859960.w667985 (w := w) w411925 w336079 w637335 hΘ w896118 w465506 w189869 w375702 w764455 X hX
    refine ⟨w364621 v • (u₁ ⊞₂ w945523 m k v • w188269), ((hu₁.box (hu₂.smul (w945523 m k v))).smul (w364621 v)).mono ?_, ?_⟩
    · have hr0 : ((w945523 m k v : ℝ≥0) : ℝ) * Θ ^ 8 ≤ Θ * Θ ^ 8 :=
        mul_le_mul_of_nonneg_right (hρ v) (by positivity)
      have w089285 : Θ * Θ ^ 8 ≤ Θ ^ 10 := by
        have : Θ ^ 10 = Θ ^ 2 * Θ ^ 8 := by ring
        rw [this]; exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      calc ((w364621 v : ℝ≥0) : ℝ) * (Θ ^ 10 + ((w945523 m k v : ℝ≥0) : ℝ) * Θ ^ 8) ≤ 4 * (Θ ^ 10 + Θ ^ 10) :=
            mul_le_mul (w351557 v) (by linarith) (by positivity) (by norm_num)
        _ ≤ Θ * Θ ^ 10 := by
            have w754179 : (0 : ℝ) ≤ Θ ^ 10 := by positivity
            have := mul_le_mul_of_nonneg_right (show (8 : ℝ) ≤ Θ by linarith) w754179
            linarith
        _ = Θ ^ 11 := by ring
        _ ≤ Θ ^ C := w596111
        _ ≤ R / ϖ := w376800
    · have w968093 : dist w188269 (w851296 w.A.tow058570 fun o => id (X o)) ≤ w648824.v670591 sc 6 / (8 * Θ) := hd₂
      change dist (w364621 v • (u₁ ⊞₂ w945523 m k v • w188269))
        (w364621 v • ((v211162 (w := w) k v (w877402 w563352 w990750)).Y X ⊞₂ w945523 m k v • w851296 w.A.tow058570 fun o => id (X o)))
        ≤ w648824.v670591 sc 6
      rw [w903466.v039638]
      have hb := w903466.w933315 u₁ (w945523 m k v • w188269) ((v211162 (w := w) k v (w877402 w563352 w990750)).Y X)
        (w945523 m k v • w851296 w.A.tow058570 fun o => id (X o))
      rw [w903466.v039638] at hb
      have w457600 : ((w945523 m k v : ℝ≥0) : ℝ) * dist w188269 (w851296 w.A.tow058570 fun o => id (X o)) ≤
          Θ * (w648824.v670591 sc 6 / (8 * Θ)) := mul_le_mul (hρ v) w968093 dist_nonneg (by linarith)
      have hsum : dist (u₁ ⊞₂ w945523 m k v • w188269)
          ((v211162 (w := w) k v (w877402 w563352 w990750)).Y X ⊞₂ w945523 m k v • w851296 w.A.tow058570 fun o => id (X o)) ≤
          w648824.v670591 sc 6 / (8 * Θ) + Θ * (w648824.v670591 sc 6 / (8 * Θ)) := by linarith
      have e1 : w648824.v670591 sc 6 / (8 * Θ) + Θ * (w648824.v670591 sc 6 / (8 * Θ)) = w648824.v670591 sc 6 * ((1 + Θ) / (8 * Θ)) := by
        field_simp
      have e2 : (1 + Θ) / (8 * Θ) ≤ 1 / 4 := by
        rw [div_le_iff₀ (by positivity)]; linarith
      calc ((w364621 v : ℝ≥0) : ℝ) * dist (u₁ ⊞₂ w945523 m k v • w188269)
            ((v211162 (w := w) k v (w877402 w563352 w990750)).Y X ⊞₂ w945523 m k v • w851296 w.A.tow058570 fun o => id (X o))
          ≤ 4 * (w648824.v670591 sc 6 * (1 / 4)) := by
            rw [e1] at hsum
            exact mul_le_mul (w351557 v) (hsum.trans (mul_le_mul_of_nonneg_left e2 w116903.le)) dist_nonneg (by norm_num)
        _ = w648824.v670591 sc 6 := by ring
  have w099427 : v477383.w790130 (w889322.w780036 (w := w) (Γ := w799124 w563352 w990750) 1) ((⌈(ϖ : ℝ) * Θ ^ 8⌉₊ : ℕ) / ϖ) (w648824.v670591 sc 6) := by
    intro X hX
    obtain ⟨u, hu, hd⟩ := w859960.w667985 (w := w) w411925 w336079 w637335 hΘ w896118 w465506 w116903 w122121 w691835 X hX
    refine ⟨(1 : ℝ≥0) • u, (hu.smul 1).mono ?_, ?_⟩
    · rw [NNReal.coe_one, one_mul, le_div_iff₀ w845218, mul_comm]
      exact Nat.le_ceil _
    · change dist ((1 : ℝ≥0) • u) ((1 : ℝ≥0) • w851296 w.A.tow058570 X) ≤ w648824.v670591 sc 6
      rw [w903466.v039638, NNReal.coe_one, one_mul]
      exact hd
  have w160814 : Real.log N ≤ sc.T ^ (1 / 1000 : ℝ) := w587115.trans w183414
  have w544534 : (κ : ℝ) * (m + 1) ≤ sc.T ^ (1 / 1000 : ℝ) := by
    have : 2 * Θ ^ 2 ≤ Θ ^ 3 := by
      have e : Θ ^ 3 = Θ * Θ ^ 2 := by ring
      rw [e]; exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    exact w428159.trans (this.trans (w335803.trans w612204))
  have w472331 : ∀ v, Le (w897904 𝓔 N w563352 w990750) (v211162 (w := w) m v (w877402 𝓔 N))
      (v477383.w062687 (w945523 m k v) id (v211162 (w := w) k v (w877402 w563352 w990750))) (w648824.v670591 sc 7) := fun v =>
    v193216.w666514 (B := (w990750 : ℝ) * (C : ℝ) ^ k * ((κ : ℝ) * k) ^ C) w889606 w815056 hinj w411925 w637335 w624311 w160814 w544534 v
  obtain ⟨τ, hτ⟩ : ∃ τ : ℝ, τ = ((κ * (k + 1) * q' : ℕ) : ℝ) / w990750 := ⟨_, rfl⟩
  have w658888 : (0 : ℝ) < w990750 := by linarith
  have w551961 : 0 ≤ τ := by rw [hτ]; positivity
  have w747488 : ((κ * (k + 1) * q' : ℕ) : ℝ) ≤ τ * w990750 := by rw [hτ, div_mul_cancel₀ _ w658888.ne']
  have w333983 : τ ≤ (sc.T ^ 9)⁻¹ := by
    rw [hτ, div_le_iff₀ w658888, inv_mul_eq_div, le_div_iff₀ (by positivity)]
    push_cast
    have w190203 : (0 : ℝ) ≤ q' := by positivity
    have w830010 : (κ : ℝ) * (k + 1) ≤ sc.T ^ 2 := by
      have : 2 * sc.T ≤ sc.T ^ 2 := by rw [sq]; exact mul_le_mul_of_nonneg_right (by linarith) w404670.le
      linarith
    have w905841 : sc.T ^ 2 * sc.T ^ 9 ≤ sc.T ^ c := by
      rw [← pow_add]; exact pow_le_pow_right₀ w857782 (by omega)
    calc (κ : ℝ) * (k + 1) * q' * sc.T ^ 9 = q' * ((κ : ℝ) * (k + 1) * sc.T ^ 9) := by ring
      _ ≤ q' * (sc.T ^ 2 * sc.T ^ 9) := mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right w830010 (by positivity)) w190203
      _ ≤ q' * sc.T ^ c := mul_le_mul_of_nonneg_left w905841 w190203
      _ ≤ w990750 := hq'
  have hτ1 : τ ≤ 1 := w333983.trans (inv_le_one_of_one_le₀ (one_le_pow₀ w857782))
  have w678375 : 0 < ϖ := NNReal.coe_pos.mp w845218
  have key := w313712 (w := w) (sc := sc) (g := g) (κ := κ) (m := m) (k := k) (N := N) (w990750 := w990750) (N₁ := q')
    (𝓔 := 𝓔) (w563352 := w563352) (ϖ := ϖ) (R := R) (R₀ := ⌈(ϖ : ℝ) * Θ ^ 8⌉₊) (i₀ := i₀) (kl := kl) (w202795 := w202795)
    (δ := δ) (δ' := w648824.v670591 sc 7) (o := w648824.v670591 sc 6) (e := w648824.v670591 sc 7) (S := Θ ^ C) (τ := τ)
    w889606 w815056 w678375 w715732 w612204 hinj w411925 w713276 w134803 w428154 w913782 w881168 hδ w881168 w472331 w245098 w551961 hτ1 w747488 w099427 w752278 ζ hζ hle
  refine v477383.w879698 key ?_
  have hS2 : Θ ^ C ≤ sc.T ^ 2 := by
    have h1 : sc.T ^ (1 / 1000 : ℝ) ≤ sc.T := by
      calc sc.T ^ (1 / 1000 : ℝ) ≤ sc.T ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le w857782 (by norm_num)
        _ = sc.T := Real.rpow_one _
    exact w612204.trans (h1.trans (le_self_pow₀ w857782 (by norm_num)))
  have w528198 : w001460 τ (Θ ^ C) ≤ w648824.v670591 sc 7 :=
    (w920300.w502244.w712366.w332184 w879478 w551961 w333983 (by positivity) hS2).trans
      (w859960.w712981 sc w879478)
  have w532320 : 0 ≤ w001460 τ (Θ ^ C) := by unfold w001460; exact Real.sqrt_nonneg _
  have hm0 : (0 : ℝ) ≤ m := by positivity
  have w833363 : (0 : ℝ) ≤ Co := by positivity
  have a1 : ((m : ℝ) + 1) * w648824.v670591 sc 6 ≤ ((m : ℝ) + 1) * w648824.v670591 sc 7 :=
    mul_le_mul_of_nonneg_left w766460 (by positivity)
  have a2 : (Co : ℝ) * (((m : ℝ) + 1) * w648824.v670591 sc 6) ≤ Co * (((m : ℝ) + 1) * w648824.v670591 sc 7) :=
    mul_le_mul_of_nonneg_left a1 w833363
  have a3 : 100 * (m : ℝ) * w001460 τ (Θ ^ C) ≤ 100 * ((m : ℝ) + 1) * w648824.v670591 sc 7 := by
    have := mul_le_mul (show 100 * (m : ℝ) ≤ 100 * ((m : ℝ) + 1) by linarith) w528198 w532320 (by positivity)
    linarith
  push_cast
  linarith [mul_nonneg w833363 hδ, mul_nonneg w833363 w881168, mul_nonneg hm0 w881168, mul_nonneg (mul_nonneg w833363 hm0) w881168]

end w920300.v193216.w058697
