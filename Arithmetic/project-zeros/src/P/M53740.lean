module
public import P.M02168
public import P.M72005
public import P.M15333
public import P.M60145
public import P.M01943
public import P.M67785

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace w920300.v193216.w058697

open w883580 w357961 w357961.w080701 w903466 w920300.w047857 w920300.Filter

namespace w964673

theorem w879501 {T τ S : ℝ} (hT : 100 ≤ T) (w551961 : 0 ≤ τ) (hτ : τ ≤ 2 / T) (hS : S ≤ T ^ (1 / 1000 : ℝ)) :
    w001460 τ S ≤ 2 * T ^ (-((1 / 3 : ℝ) ^ 7)) := by
  have w404670 : 0 ≤ T := by linarith
  have w735590 : 0 < T := by linarith
  have w857782 : 1 ≤ T := by linarith
  have hsq : √T * √T = T := Real.mul_self_sqrt w404670
  have w344415 : 2 ≤ √T := by
    rw [show (2 : ℝ) = √4 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt (by linarith)
  have w533691 : 0 < √T := by linarith
  have w791868 : 2 / T ≤ T ^ (-(1 / 2 : ℝ)) := by
    rw [Real.rpow_neg w404670, ← Real.sqrt_eq_rpow, div_le_iff₀ w735590]
    calc (2 : ℝ) ≤ √T := w344415
      _ = (√T)⁻¹ * T := by rw [eq_comm, inv_mul_eq_iff_eq_mul₀ w533691.ne', hsq]
  have w673009 : τ ≤ T ^ (-(1 / 2 : ℝ)) := hτ.trans w791868
  have hA : τ ^ ((3 : ℝ) / 4) ≤ T ^ (-(3 / 8 : ℝ)) := by
    calc τ ^ ((3 : ℝ) / 4) ≤ (T ^ (-(1 / 2 : ℝ))) ^ ((3 : ℝ) / 4) :=
          Real.rpow_le_rpow w551961 w673009 (by norm_num)
      _ = T ^ (-(3 / 8 : ℝ)) := by rw [← Real.rpow_mul w404670]; norm_num
  have hB : τ * S ≤ T ^ (-(3 / 8 : ℝ)) := by
    calc τ * S ≤ τ * T ^ (1 / 1000 : ℝ) := mul_le_mul_of_nonneg_left hS w551961
      _ ≤ T ^ (-(1 / 2 : ℝ)) * T ^ (1 / 1000 : ℝ) :=
          mul_le_mul_of_nonneg_right w673009 (Real.rpow_nonneg w404670 _)
      _ = T ^ (-(1 / 2 : ℝ) + 1 / 1000) := (Real.rpow_add w735590 _ _).symm
      _ ≤ T ^ (-(3 / 8 : ℝ)) := Real.rpow_le_rpow_of_exponent_le w857782 (by norm_num)
  have w462571 : (T ^ (-(3 / 16 : ℝ))) ^ 2 = T ^ (-(3 / 8 : ℝ)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul w404670]; norm_num
  have hk : w001460 τ S ≤ 2 * T ^ (-(3 / 16 : ℝ)) := by
    unfold w001460
    calc √(3 * τ ^ ((3 : ℝ) / 4) + τ * S) ≤ √((2 * T ^ (-(3 / 16 : ℝ))) ^ 2) :=
          Real.sqrt_le_sqrt (by rw [mul_pow, w462571]; linarith)
      _ = 2 * T ^ (-(3 / 16 : ℝ)) := Real.sqrt_sq (mul_nonneg (by norm_num) (Real.rpow_nonneg w404670 _))
  exact hk.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le w857782 (by norm_num)) (by norm_num))

theorem w738386 (sc : w816080) (g : w566519) {ϖ : ℝ} (i₀ : ℕ) (hT : 2500 ≤ sc.T)
    (hϖ : ϖ = 2 / 5 * (g.β * Real.exp (i₀ * g.η))) (w665466 : g.β⁻¹ ≤ sc.τ) :
    0 < ϖ ∧ 1000 / ϖ ≤ w648824.v670591 sc 7 := by
  have w404670 : 0 ≤ sc.T := by linarith
  have w735590 : 0 < sc.T := by linarith
  have w857782 : 1 ≤ sc.T := by linarith
  have hβ := g.w751549
  have hex : 1 ≤ Real.exp (i₀ * g.η) := Real.one_le_exp (mul_nonneg (Nat.cast_nonneg _) g.w890138.le)
  have w010919 : 2 / 5 * g.β ≤ ϖ := by
    rw [hϖ]
    have := mul_le_mul_of_nonneg_left hex hβ.le
    linarith
  have w041374 : 0 < ϖ := lt_of_lt_of_le (by positivity) w010919
  refine ⟨w041374, ?_⟩
  have h1 : 1000 / ϖ ≤ 2500 * g.β⁻¹ := by
    calc 1000 / ϖ ≤ 1000 / (2 / 5 * g.β) := div_le_div_of_nonneg_left (by norm_num) (by positivity) w010919
      _ = 2500 * g.β⁻¹ := by field_simp; ring
  have h2 : sc.e / sc.T ≤ 1 / sc.T / sc.T := div_le_div_of_nonneg_right sc.w174030 w404670
  have h3 : (sc.e / sc.T) ^ 4 ≤ (1 / sc.T / sc.T) ^ 4 :=
    pow_le_pow_left₀ (div_nonneg sc.w126749.le w404670) h2 4
  have h4 : 2500 * (1 / sc.T / sc.T) ^ 4 ≤ (sc.T ^ 7)⁻¹ := by
    have h7 : 0 < sc.T ^ 7 := pow_pos w735590 7
    rw [show (1 / sc.T / sc.T) ^ 4 = 1 / (sc.T * sc.T ^ 7) by field_simp]
    rw [inv_eq_one_div, mul_one_div, div_le_div_iff₀ (by positivity) h7]
    linarith [mul_le_mul_of_nonneg_right hT h7.le]
  have h5 : (sc.T ^ 7)⁻¹ ≤ w648824.v670591 sc 7 := by
    unfold w648824.v670591
    rw [show (sc.T ^ 7)⁻¹ = sc.T ^ (-(7 : ℝ)) by
      rw [Real.rpow_neg w404670, show (7 : ℝ) = ((7 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]]
    exact Real.rpow_le_rpow_of_exponent_le w857782 (by norm_num)
  have w911673 := sc.w840497
  linarith

theorem w690038 {Θ T : ℝ} {C j : ℕ} (hΘ : 1 ≤ Θ) (w671688 : Θ ^ (1000 * C) ≤ T) (hj : j ≤ C) :
    Θ ^ j ≤ T ^ (1 / 1000 : ℝ) := by
  have h0 : 0 ≤ Θ ^ j := by positivity
  have h1 : (Θ ^ j) ^ 1000 ≤ T := by
    rw [← pow_mul]; exact (pow_le_pow_right₀ hΘ (by omega)).trans w671688
  have h2 := Real.rpow_le_rpow (by positivity) h1 (by positivity : (0 : ℝ) ≤ ((1000 : ℕ) : ℝ)⁻¹)
  rw [Real.pow_rpow_inv_natCast h0 (by norm_num)] at h2
  convert h2 using 2
  norm_num

end w964673

open w964673 in
theorem w585075 : ∃ C₁ c₁ : ℕ, ∀ C c : ℕ, C₁ ≤ C → c₁ ≤ c →
    ∀ {w : w883580.w178017} {sc : w816080} {g : w566519} {ε Θ : ℝ} {κ m N q' : ℕ} [NeZero N] [NeZero q']
      {𝓔 : Finset (w536022 κ m → ℤ)} {ϖ : ℝ≥0} {R i₀ kl w202795 : ℕ},
    w111917 c sc g → w648824.w841544 sc → 0 < ε → κ = ⌈ε⁻¹ ^ 2⌉₊ → (m : ℝ) ≤ Θ → (κ : ℝ) ≤ Θ → 100 ≤ Θ →
    (C : ℝ) ≤ Θ → Θ ^ c ≤ sc.T → (ϖ : ℝ) = 2 / 5 * (g.β * Real.exp (i₀ * g.η)) → (ϖ : ℝ) * Θ ^ C ≤ R →
    (R : ℝ) ≤ ϖ * sc.T → Function.Injective (w877402 𝓔 N) →
    (∀ x α, |(w877402 𝓔 N x α : ℝ)| ≤ N * (C : ℝ) ^ m * ((κ : ℝ) * m) ^ C) → Real.log N ≤ Θ → sc.T ^ c ≤ N →
    Θ ^ (1000 * C) ≤ sc.T → 1 ≤ m → (q' : ℝ) * sc.T ^ c ≤ N →
    v477383.v974137 (w204465 (w := w) 𝓔 N ϖ R) (Θ ^ C) (100 * m) (w648824.v670591 sc 7) →
    ∀ ζ : ∀ β : w536022 κ 0, w551197 w sc q' (w437361 g i₀ kl w202795 β), (∀ β, w648824.w464626 (ζ β)) →
    Le (w275601 (k := 0) 𝓔 N (N₁ := q')) (w204465 (w := w) 𝓔 N ϖ R)
      (v477383.add (w889322.w780036 ((m - 0 : ℕ) : ℝ≥0)) (w889322.smul ((4 * m + 0 : ℕ) : ℝ≥0) (w889322.v361912 fun β => (ζ β).tow889322)))
      (C₁ * ((m + 1) * w648824.v670591 sc 7)) := by
  obtain ⟨w717198, w588691⟩ := w422470
  refine ⟨4 * w717198 + 208, 12, ?_⟩
  intro C c hC hc w sc g ε Θ κ m N q' _ _ 𝓔 ϖ R i₀ kl w202795 w106278 w889606 hε hκ w394628 w263410 hΘ w641282 w671688 hϖ hR1 w043364
    hinj w700477 w587115 w665134 w584268 hm hq' w245098 ζ hζ
  have w067852 : 8 ≤ C := by omega
  have hT : (100 : ℝ) ≤ sc.T := sc.w487912
  have w404670 : (0 : ℝ) ≤ sc.T := by linarith
  have w735590 : (0 : ℝ) < sc.T := by linarith
  have w857782 : (1 : ℝ) ≤ sc.T := by linarith
  have w304897 : (2500 : ℝ) ≤ sc.T := le_trans ((by norm_num : (2500 : ℝ) ≤ 10 ^ 4).trans
    (pow_le_pow_right₀ (by norm_num) (by norm_num) : (10 : ℝ) ^ 4 ≤ 10 ^ 5000)) w889606.1
  have w650868 : (1 : ℝ) ≤ Θ := by linarith
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have w577607 : 0 ≤ w648824.v670591 sc 7 := Real.rpow_nonneg w404670 _
  have w236722 : sc.T ≤ sc.T ^ c := le_self_pow₀ w857782 (by omega)
  have w154330 : Real.log sc.T ≤ Θ := (Real.log_le_log w735590 (w236722.trans w665134)).trans w587115
  have hS : Θ ^ C ≤ sc.T ^ (1 / 1000 : ℝ) := w964673.w690038 w650868 w584268 le_rfl
  have w183414 : Θ ≤ sc.T ^ (1 / 1000 : ℝ) := by
    simpa using w964673.w690038 (j := 1) w650868 w584268 (by omega)
  have w134156 : Θ ^ 3 ≤ sc.T ^ (1 / 1000 : ℝ) := w964673.w690038 w650868 w584268 (by omega)
  have w544534 : (κ : ℝ) * (m + 1) ≤ sc.T ^ (1 / 1000 : ℝ) := by
    have e1 : (κ : ℝ) * (m + 1) ≤ Θ * (Θ + 1) := mul_le_mul w263410 (by linarith) (by positivity) (by linarith)
    have e2 : Θ * (Θ + 1) ≤ Θ ^ 3 := by
      have : Θ + 1 ≤ Θ * Θ := by nlinarith only [hΘ]
      calc Θ * (Θ + 1) ≤ Θ * (Θ * Θ) := mul_le_mul_of_nonneg_left this (by linarith)
        _ = Θ ^ 3 := by ring
    linarith
  have w958816 : Real.log N ≤ sc.T ^ (1 / 1000 : ℝ) := w587115.trans w183414
  have hF : 100 ≤ ⌊sc.T⌋₊ := Nat.le_floor (by exact_mod_cast hT)
  have w203289 : (1 : ℝ) ≤ (⌊sc.T⌋₊ : ℝ) := by exact_mod_cast (show 1 ≤ ⌊sc.T⌋₊ by omega)
  have w601808 : (⌊sc.T⌋₊ : ℝ) ≤ sc.T := Nat.floor_le w404670
  have w736504 : sc.T ≤ 2 * (⌊sc.T⌋₊ : ℝ) := by
    have := Nat.lt_floor_add_one sc.T
    linarith
  obtain ⟨w990750, w624311⟩ : ∃ w990750 : ℕ, w990750 = q' * ⌊sc.T⌋₊ ^ 8 := ⟨_, rfl⟩
  have w658888 : w990750 ≠ 0 := by rw [w624311]; exact mul_ne_zero (NeZero.ne q') (pow_ne_zero _ (by omega))
  have : NeZero w990750 := ⟨w658888⟩
  have w727974 : (w990750 : ℝ) = q' * (⌊sc.T⌋₊ : ℝ) ^ 8 := by rw [w624311]; push_cast; ring
  have w990521 : (w990750 : ℝ) * sc.T ^ 4 ≤ N := by
    rw [w727974]
    have a1 : (⌊sc.T⌋₊ : ℝ) ^ 8 ≤ sc.T ^ 8 := pow_le_pow_left₀ (by positivity) w601808 8
    have a2 : sc.T ^ 12 ≤ sc.T ^ c := pow_le_pow_right₀ w857782 hc
    have w190203 : (0 : ℝ) ≤ q' := Nat.cast_nonneg _
    calc (q' : ℝ) * (⌊sc.T⌋₊ : ℝ) ^ 8 * sc.T ^ 4 ≤ q' * sc.T ^ 8 * sc.T ^ 4 := by gcongr
      _ = q' * sc.T ^ 12 := by ring
      _ ≤ q' * sc.T ^ c := mul_le_mul_of_nonneg_left a2 w190203
      _ ≤ N := hq'
  have w327706 : Real.log w990750 ≤ Θ := by
    have w667482 : (1 : ℝ) ≤ w990750 := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr w658888
    have : (w990750 : ℝ) ≤ N := by
      have := mul_le_mul_of_nonneg_left (one_le_pow₀ w857782 : (1 : ℝ) ≤ sc.T ^ 4) (by linarith : (0 : ℝ) ≤ w990750)
      linarith
    exact (Real.log_le_log (by linarith) this).trans w587115
  have w076145 : Function.Injective (w877402 ({0} : Finset (w536022 κ 0 → ℤ)) w990750) := by
    intro x y hxy
    have hx0 := Finset.mem_singleton.mp x.1.2
    have hy0 := Finset.mem_singleton.mp y.1.2
    refine Prod.ext (Subtype.ext (hx0.trans hy0.symm)) (funext fun α => ?_)
    have h := congrFun hxy α
    simp only [w877402, hx0, hy0, Pi.zero_apply, mul_zero, zero_add, Nat.cast_inj] at h
    exact ZMod.val_injective _ h
  have hB0 : ∀ x α, |(w877402 ({0} : Finset (w536022 κ 0 → ℤ)) w990750 x α : ℝ)| ≤ w990750 := by
    intro x α
    have hx0 := Finset.mem_singleton.mp x.1.2
    simp only [w877402, hx0, Pi.zero_apply, mul_zero, zero_add, Int.cast_natCast]
    rw [abs_of_nonneg (Nat.cast_nonneg _)]
    exact_mod_cast (ZMod.val_lt _).le
  have w472331 : ∀ v, Le (w897904 𝓔 N ({0} : Finset (w536022 κ 0 → ℤ)) w990750) (v211162 (w := w) m v (w877402 𝓔 N))
      (v477383.w062687 (w945523 m 0 v) id (v211162 (w := w) 0 v (w877402 ({0} : Finset (w536022 κ 0 → ℤ)) w990750))) (w648824.v670591 sc 7) :=
    fun v => w666514 w889606 (by omega) hinj w076145 hB0 w990521 w958816 w544534 v
  obtain ⟨w041374, w850987⟩ := w964673.w738386 sc g i₀ w304897 hϖ w106278.1.2
  have w010919 : 0 < ϖ := by exact_mod_cast w041374
  have ho : 100 / (ϖ : ℝ) ≤ w648824.v670591 sc 7 :=
    (div_le_div_of_nonneg_right (by norm_num) w041374.le).trans w850987
  have w836543 : (sc.T)⁻¹ ≤ w648824.v670591 sc 7 := by
    unfold w648824.v670591
    rw [← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le w857782 (by norm_num)
  have hmono : ∀ {Γ : Type} [Fintype Γ] {y : w889322 w Γ} {w608293 : ℝ},
      v477383.w790130 y w608293 (sc.T)⁻¹ → v477383.w790130 y w608293 (w648824.v670591 sc 7) :=
    fun h X hX => (h X hX).imp fun _ hu => ⟨hu.1, hu.2.trans w836543⟩
  have w546539 : ∀ v, v477383.w790130 (w889322.smul (w364621 v) (v211162 (w := w) m v (w877402 𝓔 N))) ((R : ℝ) / ϖ) (w648824.v670591 sc 7) :=
    fun v => hmono (w964673.w282250 hΘ w263410 w394628 hm w067852 w641282 w041374 hR1 hinj w700477 w587115 w154330 v)
  obtain ⟨w800715, w970169, R₀, w193870⟩ := w964673.w061983 (w := w) (sc := sc) (κ := κ) (m := m) (w990750 := w990750)
    hΘ w263410 w394628 w067852 w041374 hR1 w327706 w154330
  obtain ⟨w176391, w635673⟩ := w964673.w762728 (w := w) (sc := sc) (g := g) (κ := κ) (w990750 := w990750) (N₁ := q')
    (R := R) (i₀ := i₀) (kl := kl) (w202795 := w202795) w010919 w850987
  obtain ⟨τ, hτ⟩ : ∃ τ : ℝ, τ = ((κ * (0 + 1) * q' : ℕ) : ℝ) / w990750 := ⟨_, rfl⟩
  have w061093 : (0 : ℝ) < w990750 := by exact_mod_cast Nat.pos_of_ne_zero w658888
  have w551961 : 0 ≤ τ := by rw [hτ]; positivity
  have w747488 : ((κ * (0 + 1) * q' : ℕ) : ℝ) ≤ τ * w990750 := by rw [hτ]; exact (div_mul_cancel₀ _ w061093.ne').ge
  have w296489 : (κ : ℝ) ≤ (⌊sc.T⌋₊ : ℝ) := by
    have w916175 : (κ : ℝ) ≤ sc.T := w263410.trans ((le_self_pow₀ w650868 (by omega)).trans w671688)
    exact_mod_cast Nat.le_floor w916175
  have w951511 : τ ≤ 2 / sc.T := by
    rw [hτ, div_le_div_iff₀ w061093 w735590, w727974]
    push_cast
    have w190203 : (0 : ℝ) ≤ q' := Nat.cast_nonneg _
    have w027260 : (⌊sc.T⌋₊ : ℝ) ^ 2 ≤ (⌊sc.T⌋₊ : ℝ) ^ 8 := pow_le_pow_right₀ w203289 (by norm_num)
    have e1 : (κ : ℝ) * sc.T ≤ (⌊sc.T⌋₊ : ℝ) * (2 * (⌊sc.T⌋₊ : ℝ)) :=
      mul_le_mul w296489 w736504 w404670 (by positivity)
    have e2 : (κ : ℝ) * sc.T ≤ 2 * (⌊sc.T⌋₊ : ℝ) ^ 8 := by nlinarith only [e1, w027260]
    have w694113 := mul_le_mul_of_nonneg_left e2 w190203
    linarith
  have hτ1 : τ ≤ 1 := w951511.trans (by rw [div_le_one w735590]; linarith)
  have hk := w964673.w879501 hT w551961 w951511 hS
  have h := w588691 (w := w) (sc := sc) (g := g) (κ := κ) (m := m) (k := 0) (N := N) (w990750 := w990750) (N₁ := q')
    (𝓔 := 𝓔) (w563352 := ({0} : Finset (w536022 κ 0 → ℤ))) (ϖ := ϖ) (R := R) (R₀ := R₀) (i₀ := i₀) (kl := kl) (w202795 := w202795)
    (δ := w648824.v670591 sc 7) (δ' := w648824.v670591 sc 7) (o := w648824.v670591 sc 7) (e := w648824.v670591 sc 7) (S := Θ ^ C) (τ := τ)
    w889606 (by omega) w010919 ho hS hinj w076145 (Finset.singleton_nonempty 0) w546539 (fun v => hmono (w800715 v))
    (fun v => hmono (w970169 v)) w577607 w577607 w577607 w472331 w245098 w551961 hτ1 w747488 (hmono w193870) w176391 ζ hζ (w635673 ζ)
  refine v477383.w879698 h ?_
  have w456038 : 100 * (m : ℝ) * w001460 τ (Θ ^ C) ≤ 100 * m * (2 * w648824.v670591 sc 7) :=
    mul_le_mul_of_nonneg_left hk (by positivity)
  have g1 : 0 ≤ (m : ℝ) * w648824.v670591 sc 7 := by positivity
  have g2 : 0 ≤ (w717198 : ℝ) * ((m : ℝ) * w648824.v670591 sc 7) := by positivity
  push_cast
  linarith only [w456038, g1, g2, w577607]

end w920300.v193216.w058697
