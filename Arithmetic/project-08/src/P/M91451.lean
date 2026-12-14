module
public import P.M53530

@[expose] public section

namespace w387988

open w351061 IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups ModularForm

private lemma w724615 (p : ℕ) (hp : p.Prime) (h5 : 5 ≤ p) :
    ∃ n s k, w629690 p n s k ∧ k = if p % 3 = 2 then 2 else 10 := by
  have h3 : p % 3 = 1 ∨ p % 3 = 2 := by
    have : p % 3 ≠ 0 := by
      intro h
      have := (Nat.Prime.eq_one_or_self_of_dvd hp 3 (Nat.dvd_of_mod_eq_zero h))
      omega
    omega
  have h2 : p % 2 = 1 := by
    rcases hp.eq_two_or_odd with h | h
    · omega
    · exact h
  obtain ⟨n, hn, w376869⟩ : ∃ n, (n = 1 ∨ n = 7 ∨ n = 13 ∨ n = 19) ∧ 8 ∣ n + p := by
    have : p % 8 = 1 ∨ p % 8 = 3 ∨ p % 8 = 5 ∨ p % 8 = 7 := by omega
    rcases this with h | h | h | h
    · exact ⟨7, by omega, by omega⟩
    · exact ⟨13, by omega, by omega⟩
    · exact ⟨19, by omega, by omega⟩
    · exact ⟨1, by omega, by omega⟩
  rcases h3 with h | h
  · exact ⟨n, 17, 10, ⟨hn, w376869, Or.inr ⟨h, rfl, rfl⟩⟩, by simp [h]⟩
  · exact ⟨n, 1, 2, ⟨hn, w376869, Or.inl ⟨h, rfl, rfl⟩⟩, by simp [h]⟩

private lemma v883496 {F : Type} [Field F] (φ : F →+* ℂ) :
    ∃ ι : AlgebraicClosure F →+* ℂ, ∀ x, ι (algebraMap F _ x) = φ x := by
  let _ : Algebra F ℂ := φ.toAlgebra
  refine ⟨(IsAlgClosed.lift : AlgebraicClosure F →ₐ[F] ℂ).toRingHom, fun x => ?_⟩
  exact (IsAlgClosed.lift : AlgebraicClosure F →ₐ[F] ℂ).commutes x

private lemma w547951 {F : Type} [Field F] (W : WeierstrassCurve F) (φ : F →+* ℂ) (hΔ : W.Δ ≠ 0) :
    φ W.c₄ ^ 3 ≠ φ W.c₆ ^ 2 ∧
      φ (w420111 W) = 1728 * φ W.c₄ ^ 3 / (φ W.c₄ ^ 3 - φ W.c₆ ^ 2) := by
  have hrel : 1728 * W.Δ = W.c₄ ^ 3 - W.c₆ ^ 2 := W.c_relation
  have w881007 : 1728 * φ W.Δ = φ W.c₄ ^ 3 - φ W.c₆ ^ 2 := by
    have := congrArg φ hrel
    simp only [map_mul, map_sub, map_pow, map_ofNat] at this
    exact this
  have hD : φ W.Δ ≠ 0 := (map_ne_zero φ).mpr hΔ
  have w713276 : φ W.c₄ ^ 3 - φ W.c₆ ^ 2 ≠ 0 := by
    rw [← w881007]; exact mul_ne_zero (by norm_num) hD
  refine ⟨fun h => w713276 (by rw [h, sub_self]), ?_⟩
  rw [← w881007, w420111, map_div₀, map_pow]
  field_simp

private lemma w470546 {r u v : ℂ} (h : r ^ 2 - (u + v) * r + u * v = 0) :
    r = u ∨ r = v := by
  have : (r - u) * (r - v) = 0 := by linear_combination h
  rcases mul_eq_zero.mp this with h | h
  · exact Or.inl (sub_eq_zero.mp h)
  · exact Or.inr (sub_eq_zero.mp h)

private def w159316 (k : ℕ) : ℕ := 2 ^ 2 ^ k

private lemma w430067 : w336002 = w159316 160 := rfl

private lemma w132818 (k : ℕ) (hk : 3 ≤ k) : 20 ≤ w159316 k := by
  unfold w159316
  have h1 : 2 ^ 3 ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk
  have h2 : 2 ^ 2 ^ 3 ≤ 2 ^ 2 ^ k := Nat.pow_le_pow_right (by norm_num) h1
  calc 20 ≤ 2 ^ 2 ^ 3 := by norm_num
    _ ≤ 2 ^ 2 ^ k := h2

private lemma w950370 {p : ℕ} (h : w336002 ≤ p) : 20 ≤ p := by
  rw [w430067] at h
  have := w132818 160 (by norm_num)
  omega

private lemma w747157 {p : ℕ} (h : 20 ≤ p) : (100 : ℝ) ≤ log p ^ 20 := by
  have h2 : (2 : ℝ) ≤ log p := by
    have w306891 : log (16 : ℝ) ≤ log p :=
      Real.log_le_log (by norm_num) (by exact_mod_cast (by omega : 16 ≤ p))
    have : log (16 : ℝ) = 4 * log 2 := by
      rw [show (16 : ℝ) = 2 ^ 4 by norm_num, Real.log_pow]; norm_num
    have := Real.log_two_gt_d9
    linarith
  calc (100 : ℝ) ≤ 2 ^ 20 := by norm_num
    _ ≤ log p ^ 20 := pow_le_pow_left₀ (by norm_num) h2 20

private lemma w150792 (w171548 : w308295) (p n s k : ℕ) [Fact p.Prime]
    (κ : (Fin 3 → ℤ) → ℤ) (ρ : SL(2, ZMod p) →* Matrix (ZMod p) (ZMod p) ℂ) (w739633 : 20 ≤ p)
    (w139591 : w629690 p n s k) (hκ : w787283 n κ) (hρ : w106290 ρ) (τ : ℍ) :
    w849359 ρ (-1) (w453003 κ τ) = w453003 κ τ := by
  have hk : Even k := by
    rcases w139591.2.2 with ⟨-, -, rfl⟩ | ⟨-, -, rfl⟩ <;> decide
  have hT := (w171548 p n s k κ ρ w739633 w139591 hκ hρ).1 (-1) τ
  have w428092 : SpecialLinearGroup.map (Int.castRingHom (ZMod p)) (-1 : SL(2, ℤ)) = -1 := by
    simp
  have w985724 : ModularForm.eta (τ : ℂ) ^ s ≠ 0 := pow_ne_zero _ (ModularForm.eta_ne_zero τ.im_pos)
  funext x
  have h := hT x
  rw [w428092, ModularForm.SL_slash_apply] at h
  have w387345 : ((-1 : SL(2, ℤ)) • τ) = τ := by
    rw [show (-1 : SL(2, ℤ)) = -(1 : SL(2, ℤ)) by rfl, ModularGroup.SL_neg_smul, one_smul]
  have hden : UpperHalfPlane.denom ((-1 : SL(2, ℤ)) : GL (Fin 2) ℝ) τ = -1 := by
    simp [UpperHalfPlane.denom]
  rw [w387345, hden] at h
  have w462571 : ((-1 : ℂ)) ^ (-(k : ℤ)) = 1 := by
    rw [_root_.zpow_neg, Even.neg_one_zpow (by exact_mod_cast hk), inv_one]
  rw [w462571, mul_one] at h
  have w745081 : w849359 ρ (-1) (w349535 κ s τ) x =
      w849359 ρ (-1) (w453003 κ τ) x * ModularForm.eta (τ : ℂ) ^ s := by
    simp only [w849359, w349535, Finset.sum_mul]
    refine Finset.sum_congr rfl fun y _ => by ring
  rw [w745081, w349535] at h
  exact (mul_right_cancel₀ w985724 h).symm

theorem w573680 : w190252 := by
  intro w962825 w577424 w171548 w839021 w254772 w105017 w674138 w969528 w660189 w742125 w361885 w914480 F _ _ W p T hΔ hp w285666
    hd w472461 hnot w063764
  have : Fact p.Prime := ⟨hp⟩
  have w739633 : 20 ≤ p := w950370 w285666
  have h5 : 5 ≤ p := by omega
  obtain ⟨n, s, k, w139591, hk⟩ := w724615 p hp h5
  have hn := w139591.1
  obtain ⟨κ, hκ⟩ := w962825 n hn
  obtain ⟨ρ, hρ⟩ := w577424 p h5
  have w790002 : w352165 W p T := ⟨w472461, hnot, w063764⟩
  obtain ⟨x, y, hxy⟩ := w254772 F W p T hΔ hp h5 w790002
  rcases w105017 F W p n s k κ ρ T hΔ w285666 w139591 hκ hρ w790002 with hθ | w579418
  · right
    rw [← hk]
    exact hθ
  left
  have place : ∀ φ : F →+* ℂ, ∃ (τ : ℍ) (μ : ℂ) (J : Matrix (Fin 2) (Fin 2) (ZMod p))
      (a b : Fin 2 → ZMod p) (c : ZMod p), τ ∈ ModularGroup.fd ∧ w556194 (φ W.c₄) (φ W.c₆) τ μ ∧
      log (max 1 ‖φ (w420111 W)‖) ≤ 7 * τ.im + 100 ∧ c ≠ 0 ∧ a ≠ 0 ∧ b ≠ 0 ∧ a ᵥ* J = c • a ∧
      b ᵥ* J = -c • b ∧ φ x = w285655 τ a + w285655 τ b ∧ φ y = w285655 τ a * w285655 τ b ∧
      w242384 ρ J (w453003 κ τ) = 0 := by
    intro φ
    obtain ⟨ι, hι⟩ := v883496 φ
    obtain ⟨w713276, hj⟩ := w547951 W φ hΔ
    obtain ⟨τ, μ, hfd, w245098, -, w463900⟩ := w839021 (φ W.c₄) (φ W.c₆) w713276
    have w768060 : w556194 (ι (algebraMap F _ W.c₄)) (ι (algebraMap F _ W.c₆)) τ μ := by
      rw [hι, hι]; exact w245098
    obtain ⟨J, a, b, c, hc, ha, hb, haJ, w841186, hra, w877478, hs0⟩ := w579418 ι τ μ w768060
    refine ⟨τ, μ, J, a, b, c, hfd, w245098, by rw [hj]; exact w463900, hc, ha, hb, haJ, w841186, ?_, ?_, hs0⟩
    · rw [← hι, hxy.1, map_add, hra, w877478]
    · rw [← hι, hxy.2, map_mul, hra, w877478]
  apply w914480 F W p T x y hΔ hp w285666 w790002 hxy
  · rintro w hw hwp ⟨hx, hy⟩
    obtain ⟨φ⟩ := (inferInstance : Nonempty (F →+* ℂ))
    obtain ⟨τ, μ, J, a, b, c, -, w245098, -, hc, ha, hb, haJ, w841186, hsx, hsy, hs0⟩ := place φ
    exact w674138 p n s k κ ρ J a b c F W φ τ μ x y w w285666 w139591 hκ hρ hΔ hc ha hb haJ w841186 w245098 hsx hsy
      hw hwp hx hy hs0
  · intro w hw hwp
    exact w969528 F W p T x y w hΔ hp w739633 hd w790002 hxy hw hwp
  · intro φ r hr
    obtain ⟨τ, μ, J, a, b, c, hfd, w245098, -, hc, ha, hb, -, -, hsx, hsy, -⟩ := place φ
    obtain ⟨w713276, hj⟩ := w547951 W φ hΔ
    rw [hsx, hsy] at hr
    rw [hj]
    rcases w470546 hr with rfl | rfl
    · exact w361885 p τ _ _ μ _ h5 hfd w245098 w713276 ha
    · exact w361885 p τ _ _ μ _ h5 hfd w245098 w713276 hb
  · intro φ
    obtain ⟨τ, μ, J, a, b, c, hfd, w245098, w463900, hc, ha, hb, haJ, w841186, hsx, hsy, hs0⟩ := place φ
    obtain ⟨w713276, hj⟩ := w547951 W φ hΔ
    by_cases hy : log p ^ 20 ≤ τ.im
    · right
      by_cases ha0 : a 0 = 0
      · refine ⟨w285655 τ a, by rw [hsx, hsy]; ring, ?_⟩
        have hl : w285655 τ a = w285655 τ (![0, 1] : Fin 2 → ZMod p) := by
          simp [w285655, ha0]
        rw [hl, hj]
        exact w742125 p τ _ _ μ h5 hfd w245098 w713276
      by_cases w055743 : b 0 = 0
      · refine ⟨w285655 τ b, by rw [hsx, hsy]; ring, ?_⟩
        have hl : w285655 τ b = w285655 τ (![0, 1] : Fin 2 → ZMod p) := by
          simp [w285655, w055743]
        rw [hl, hj]
        exact w742125 p τ _ _ μ h5 hfd w245098 w713276
      have hneg : ρ (-1) * ρ (-1) = 1 := by rw [← map_mul]; simp
      exact absurd hs0 (w660189 p n κ ρ J a b c τ w285666 hn hκ hρ hneg
        (w150792 w171548 p n s k κ ρ w739633 w139591 hκ hρ τ) hc ha hb haJ w841186 ha0 w055743 hfd hy)
    · left
      push Not at hy
      have := w747157 w739633
      linarith

end w387988
