module
public import P.M28000

@[expose] public section

noncomputable section
namespace w439130.v447140.v804606.w839857
open NumberField Matrix

variable {K : Type} [Field K] [NumberField K] {n : ℕ}

theorem w147124 {R k : ℕ} {L : Fin R → Fin n → K} {om w506945 : Fin (n.choose k) → K} :
    w506945 ∈ w190604 L om ↔
      ∀ J : Fin k → Fin R, w297561 L J ⬝ᵥ om = 0 → w297561 L J ⬝ᵥ w506945 = 0 := Iff.rfl

theorem w139526 {G : Type} [Fintype G] [DecidableEq G]
    (w015617 : InfinitePlace K → G) (T : Finset (FinitePlace K)) (w983202 : FinitePlace K → G)
    (u₁ v₁ : InfinitePlace K → ℝ) (w188269 v₂ : FinitePlace K → ℝ) {q : ℝ}
    (h : ∀ γ : G, (∏ w ∈ Finset.univ.filter (fun w => w015617 w = γ), u₁ w ^ w.mult) *
        ∏ v ∈ T.filter (fun v => w983202 v = γ), w188269 v ≤
      ((∏ w ∈ Finset.univ.filter (fun w => w015617 w = γ), v₁ w ^ w.mult) *
        ∏ v ∈ T.filter (fun v => w983202 v = γ), v₂ v) * q)
    (hu₁ : ∀ w, 0 ≤ u₁ w) (hu₂ : ∀ v, 0 ≤ w188269 v) :
    (∏ w, u₁ w ^ w.mult) * ∏ v ∈ T, w188269 v ≤
      ((∏ w, v₁ w ^ w.mult) * ∏ v ∈ T, v₂ v) * q ^ Fintype.card G := by
  calc (∏ w, u₁ w ^ w.mult) * ∏ v ∈ T, w188269 v
      = ∏ γ : G, ((∏ w ∈ Finset.univ.filter (fun w => w015617 w = γ), u₁ w ^ w.mult) *
          ∏ v ∈ T.filter (fun v => w983202 v = γ), w188269 v) := by
        rw [Finset.prod_mul_distrib, Finset.prod_fiberwise, Finset.prod_fiberwise]
    _ ≤ ∏ γ : G, (((∏ w ∈ Finset.univ.filter (fun w => w015617 w = γ), v₁ w ^ w.mult) *
          ∏ v ∈ T.filter (fun v => w983202 v = γ), v₂ v) * q) :=
        Finset.prod_le_prod₀ (fun γ _ => mul_nonneg
          (Finset.prod_nonneg fun w _ => pow_nonneg (hu₁ w) _)
          (Finset.prod_nonneg fun v _ => hu₂ v)) fun γ _ => h γ
    _ = ((∏ w, v₁ w ^ w.mult) * ∏ v ∈ T, v₂ v) * q ^ Fintype.card G := by
        rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_fiberwise,
          Finset.prod_fiberwise, Finset.prod_const, Finset.card_univ]

theorem w566590 {k : ℕ} {lam : Fin n → ℝ} (w605702 : ∀ j, 0 < lam j) (hmono : Monotone lam)
    (hk : k < n) (w578897 : 1 ≤ k) {I : Fin (n.choose k)} (hI : I ≠ w693338 n k hk.le) :
    (∏ b : Fin k, lam (Fin.castLE hk.le b)) * lam ⟨k, hk⟩ ≤
      (∏ b, lam (w988794 n k I b)) * lam ⟨k - 1, by omega⟩ := by
  set last : Fin k := ⟨k - 1, by omega⟩ with hlast
  rw [← Finset.mul_prod_erase _ (fun b => lam (Fin.castLE hk.le b)) (Finset.mem_univ last),
    ← Finset.mul_prod_erase _ (fun b => lam (w988794 n k I b)) (Finset.mem_univ last)]
  have h1 : ∏ b ∈ Finset.univ.erase last, lam (Fin.castLE hk.le b) ≤
      ∏ b ∈ Finset.univ.erase last, lam (w988794 n k I b) :=
    Finset.prod_le_prod₀ (fun b _ => (w605702 _).le) fun b _ =>
      hmono (Fin.le_def.mpr (by simpa using w296556 (w430486 I) b))
  have h2 : lam ⟨k, hk⟩ ≤ lam (w988794 n k I last) :=
    hmono (Fin.le_def.mpr (w141282 hk.le w578897 hI))
  have h3 : Fin.castLE hk.le last = ⟨k - 1, by omega⟩ := Fin.ext rfl
  rw [h3]
  calc lam ⟨k - 1, by omega⟩ * (∏ b ∈ Finset.univ.erase last, lam (Fin.castLE hk.le b)) *
        lam ⟨k, hk⟩
      = lam ⟨k - 1, by omega⟩ *
          ((∏ b ∈ Finset.univ.erase last, lam (Fin.castLE hk.le b)) * lam ⟨k, hk⟩) := by ring
    _ ≤ lam ⟨k - 1, by omega⟩ *
          ((∏ b ∈ Finset.univ.erase last, lam (w988794 n k I b)) * lam (w988794 n k I last)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul h1 h2 (w605702 _).le
          (Finset.prod_nonneg fun b _ => (w605702 _).le)) (w605702 _).le
    _ = _ := by ring

theorem w072579 (n k : ℕ) : Real.log (n.choose k : ℝ) ≤ n := by
  rcases Nat.eq_zero_or_pos (n.choose k) with h | h
  · rw [h, Nat.cast_zero, Real.log_zero]
    exact Nat.cast_nonneg n
  · calc Real.log (n.choose k : ℝ) ≤ Real.log ((2 : ℝ) ^ n) :=
          Real.log_le_log (by exact_mod_cast h) (by exact_mod_cast Nat.choose_le_two_pow n k)
      _ = n * Real.log 2 := Real.log_pow _ _
      _ ≤ n * 1 := mul_le_mul_of_nonneg_left (by linarith [Real.log_two_lt_d9]) (Nat.cast_nonneg n)
      _ = n := mul_one _

theorem w355891 (m : ℕ) : Real.log (m.factorial : ℝ) ≤ m * Real.log m := by
  rw [← Real.log_pow]
  exact Real.log_le_log (by exact_mod_cast Nat.factorial_pos m)
    (by exact_mod_cast Nat.factorial_le_pow m)

theorem w671172 (m : ℕ) : Real.log (m.factorial : ℝ) ≤ (m : ℝ) ^ 2 :=
  (w355891 m).trans (by
    rw [sq]
    exact mul_le_mul_of_nonneg_left (Real.log_le_self (Nat.cast_nonneg m)) (Nat.cast_nonneg m))

theorem w706864 {k : ℕ} (T : Finset (FinitePlace K))
    (p₁ p₂ p₃ P : InfinitePlace K → ℝ) (q₁ q₂ q₃ Q : FinitePlace K → ℝ)
    (hp₁ : ∀ w, 0 ≤ p₁ w) (hp₂ : ∀ w, 0 ≤ p₂ w) (hp₃ : ∀ w, 0 ≤ p₃ w)
    (hq₁ : ∀ v, 0 ≤ q₁ v) (hq₂ : ∀ v, 0 ≤ q₂ v) (w339513 : ∀ v, 0 ≤ q₃ v)
    (hP : ∀ w, p₁ w ^ k * p₂ w * p₃ w ≤ P w) (hQ : ∀ v ∈ T, q₁ v ^ k * q₂ v * q₃ v ≤ Q v) :
    ((∏ w, p₁ w ^ w.mult) * ∏ v ∈ T, q₁ v) ^ k * ((∏ w, p₂ w ^ w.mult) * ∏ v ∈ T, q₂ v) *
      ((∏ w, p₃ w ^ w.mult) * ∏ v ∈ T, q₃ v) ≤ (∏ w, P w ^ w.mult) * ∏ v ∈ T, Q v := by
  have hw : ∀ w, 0 ≤ p₁ w ^ k * p₂ w * p₃ w := fun w =>
    mul_nonneg (mul_nonneg (pow_nonneg (hp₁ w) _) (hp₂ w)) (hp₃ w)
  have w573381 : ∀ v, 0 ≤ q₁ v ^ k * q₂ v * q₃ v := fun v =>
    mul_nonneg (mul_nonneg (pow_nonneg (hq₁ v) _) (hq₂ v)) (w339513 v)
  have e : ((∏ w, p₁ w ^ w.mult) * ∏ v ∈ T, q₁ v) ^ k * ((∏ w, p₂ w ^ w.mult) * ∏ v ∈ T, q₂ v) *
      ((∏ w, p₃ w ^ w.mult) * ∏ v ∈ T, q₃ v) =
      (∏ w, (p₁ w ^ k * p₂ w * p₃ w) ^ w.mult) * ∏ v ∈ T, (q₁ v ^ k * q₂ v * q₃ v) := by
    simp only [mul_pow, Finset.prod_mul_distrib, ← Finset.prod_pow]
    have h : ∀ w : InfinitePlace K, (p₁ w ^ w.mult) ^ k = (p₁ w ^ k) ^ w.mult :=
      fun w => pow_right_comm _ _ _
    simp only [h]
    ring
  rw [e]
  exact mul_le_mul
    (Finset.prod_le_prod₀ (fun w _ => pow_nonneg (hw w) _) fun w _ =>
      pow_le_pow_left₀ (hw w) (hP w) _)
    (Finset.prod_le_prod₀ (fun v _ => w573381 v) hQ) (Finset.prod_nonneg fun v _ => w573381 v)
    (Finset.prod_nonneg fun w _ => pow_nonneg ((hw w).trans (hP w)) _)

theorem w098638 {k d R₁ R₂ : ℕ} {w126728 w734828 Θ Δ D w351293 w488775 ρ w809255 M c₂ w688233 w938749 : ℝ}
    (w499321 : 0 < w126728) (w445991 : 0 < w938749) (w524708 : 0 < w351293) (w259668 : 0 < w488775) (w401770 : 0 ≤ ρ)
    (w123343 : 0 ≤ w809255) (w646646 : 0 < M) (hc₂ : 0 < c₂) (w742565 : 0 < w688233) (w423507 : 0 ≤ Θ) (hD0 : 0 ≤ D)
    (hrel : w126728 ≤ w734828) (hΘ : w734828 ≤ Θ * (c₂ ^ d * w126728) ^ R₁) (hΔ : 1 ≤ Δ)
    (hD : 1 ≤ D * (w688233 ^ d) ^ R₂) (w137697 : D ^ k * Δ * Θ ≤ w351293 ^ d * w488775 ^ d * ρ ^ d * w809255 ^ k)
    (hM : w809255 ≤ M) (hρ : ρ * w938749 ≤ 1) :
    Real.log w126728 + d * Real.log w938749 ≤ d * Real.log w351293 + d * Real.log w488775 + k * Real.log M +
      R₁ * (d * Real.log c₂ + Real.log w126728) + k * (R₂ * (d * Real.log w688233)) := by
  have hq₁ : 0 < (c₂ ^ d * w126728) ^ R₁ := by positivity
  have hq₂ : 0 < (w688233 ^ d) ^ R₂ := by positivity
  have h1 : w126728 ≤ (D ^ k * Δ * Θ) * (c₂ ^ d * w126728) ^ R₁ * ((w688233 ^ d) ^ R₂) ^ k := by
    have w313712 : (1 : ℝ) ≤ Δ * (D * (w688233 ^ d) ^ R₂) ^ k :=
      one_le_mul_of_one_le_of_one_le hΔ (one_le_pow₀ hD)
    calc w126728 ≤ Θ * (c₂ ^ d * w126728) ^ R₁ := hrel.trans hΘ
      _ ≤ Θ * (c₂ ^ d * w126728) ^ R₁ * (Δ * (D * (w688233 ^ d) ^ R₂) ^ k) :=
        le_mul_of_one_le_right (mul_nonneg w423507 hq₁.le) w313712
      _ = _ := by ring
  have h2 : w126728 ≤ (w351293 ^ d * w488775 ^ d * ρ ^ d * M ^ k) * (c₂ ^ d * w126728) ^ R₁ *
      ((w688233 ^ d) ^ R₂) ^ k := by
    refine h1.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (w137697.trans ?_) hq₁.le) (by positivity))
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ w123343 hM k) (by positivity)
  have h3 : w126728 * w938749 ^ d ≤
      w351293 ^ d * w488775 ^ d * M ^ k * (c₂ ^ d * w126728) ^ R₁ * ((w688233 ^ d) ^ R₂) ^ k := by
    calc w126728 * w938749 ^ d ≤ (w351293 ^ d * w488775 ^ d * ρ ^ d * M ^ k) * (c₂ ^ d * w126728) ^ R₁ *
          ((w688233 ^ d) ^ R₂) ^ k * w938749 ^ d := mul_le_mul_of_nonneg_right h2 (by positivity)
      _ = (w351293 ^ d * w488775 ^ d * M ^ k * (c₂ ^ d * w126728) ^ R₁ * ((w688233 ^ d) ^ R₂) ^ k) *
          (ρ * w938749) ^ d := by ring
      _ ≤ (w351293 ^ d * w488775 ^ d * M ^ k * (c₂ ^ d * w126728) ^ R₁ * ((w688233 ^ d) ^ R₂) ^ k) * 1 :=
          mul_le_mul_of_nonneg_left (pow_le_one₀ (mul_nonneg w401770 w445991.le) hρ) (by positivity)
      _ = _ := mul_one _
  have h4 := Real.log_le_log (by positivity) h3
  rw [Real.log_mul (by positivity : w126728 ≠ 0) (by positivity : w938749 ^ d ≠ 0),
    Real.log_mul (by positivity : w351293 ^ d * w488775 ^ d * M ^ k * (c₂ ^ d * w126728) ^ R₁ ≠ 0)
      (by positivity : ((w688233 ^ d) ^ R₂) ^ k ≠ 0),
    Real.log_mul (by positivity : w351293 ^ d * w488775 ^ d * M ^ k ≠ 0)
      (by positivity : (c₂ ^ d * w126728) ^ R₁ ≠ 0),
    Real.log_mul (by positivity : w351293 ^ d * w488775 ^ d ≠ 0) (by positivity : M ^ k ≠ 0),
    Real.log_mul (by positivity : w351293 ^ d ≠ 0) (by positivity : w488775 ^ d ≠ 0)] at h4
  simp only [Real.log_pow] at h4
  rw [Real.log_mul (by positivity : c₂ ^ d ≠ 0) (by positivity : w126728 ≠ 0), Real.log_pow] at h4
  linarith

theorem w169243 {n k R : ℕ} (hk : k ≤ n) (hR : 1 ≤ R) {h₁ : ℝ} (hh₁ : 0 ≤ h₁) :
    Real.log ((n.choose k : ℝ) ^ 2 * (k.factorial : ℝ) ^ 3 * (n.factorial : ℝ) ^ k *
        Real.exp h₁ ^ k) +
      Real.log (((n.choose k - 1).factorial : ℝ) *
        ((k.factorial : ℝ) * Real.exp h₁ ^ k) ^ (n.choose k - 1)) +
      (R : ℝ) ^ k * Real.log ((n.choose k : ℝ) * ((k.factorial : ℝ) * Real.exp h₁ ^ k)) +
      k * ((R : ℝ) ^ n * Real.log ((n.factorial : ℝ) * Real.exp h₁ ^ n)) ≤
    16 * ((R : ℝ) ^ n + 1) * 2 ^ n * ((n : ℝ) + 1) ^ 3 * (1 + h₁) := by
  have hN : (0 : ℝ) < n.choose k := by exact_mod_cast Nat.choose_pos hk
  have hkf : (0 : ℝ) < k.factorial := by exact_mod_cast Nat.factorial_pos k
  have w581550 : (0 : ℝ) < n.factorial := by exact_mod_cast Nat.factorial_pos n
  have w945698 : (0 : ℝ) < (n.choose k - 1).factorial := by exact_mod_cast Nat.factorial_pos _
  have he : (0 : ℝ) < Real.exp h₁ := Real.exp_pos h₁
  have e1 : Real.log ((n.choose k : ℝ) ^ 2 * (k.factorial : ℝ) ^ 3 * (n.factorial : ℝ) ^ k *
      Real.exp h₁ ^ k) = 2 * Real.log (n.choose k) + 3 * Real.log k.factorial +
        k * Real.log n.factorial + k * h₁ := by
    rw [Real.log_mul (by positivity : (n.choose k : ℝ) ^ 2 * (k.factorial : ℝ) ^ 3 *
        (n.factorial : ℝ) ^ k ≠ 0) (by positivity : Real.exp h₁ ^ k ≠ 0),
      Real.log_mul (by positivity : (n.choose k : ℝ) ^ 2 * (k.factorial : ℝ) ^ 3 ≠ 0)
        (by positivity : (n.factorial : ℝ) ^ k ≠ 0),
      Real.log_mul (by positivity : (n.choose k : ℝ) ^ 2 ≠ 0)
        (by positivity : (k.factorial : ℝ) ^ 3 ≠ 0)]
    simp only [Real.log_pow, Real.log_exp, Nat.cast_ofNat]
  have e2 : Real.log (((n.choose k - 1).factorial : ℝ) *
      ((k.factorial : ℝ) * Real.exp h₁ ^ k) ^ (n.choose k - 1)) =
      Real.log (n.choose k - 1).factorial +
        ((n.choose k - 1 : ℕ) : ℝ) * (Real.log k.factorial + k * h₁) := by
    rw [Real.log_mul (by positivity) (by positivity), Real.log_pow,
      Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_exp]
  have w694113 : Real.log ((n.choose k : ℝ) * ((k.factorial : ℝ) * Real.exp h₁ ^ k)) =
      Real.log (n.choose k) + Real.log k.factorial + k * h₁ := by
    rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
      Real.log_pow, Real.log_exp]
    ring
  have w033666 : Real.log ((n.factorial : ℝ) * Real.exp h₁ ^ n) = Real.log n.factorial + n * h₁ := by
    rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_exp]
  rw [e1, e2, w694113, w033666]
  have ha0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have w038255 : (1 : ℝ) ≤ 2 ^ n := one_le_pow₀ (by norm_num)
  have hr1 : (1 : ℝ) ≤ (R : ℝ) ^ n := one_le_pow₀ (by exact_mod_cast hR)
  have f1 : Real.log (n.choose k) ≤ n := w072579 n k
  have w611070 : 0 ≤ Real.log (n.choose k) := Real.log_natCast_nonneg _
  have w207706 : Real.log n.factorial ≤ (n : ℝ) ^ 2 := w671172 n
  have w043475 : 0 ≤ Real.log n.factorial := Real.log_natCast_nonneg _
  have f2 : Real.log k.factorial ≤ (n : ℝ) ^ 2 :=
    (Real.log_le_log hkf (by exact_mod_cast Nat.factorial_le hk)).trans w207706
  have w189500 : 0 ≤ Real.log k.factorial := Real.log_natCast_nonneg _
  have w337210 : ((n.choose k - 1 : ℕ) : ℝ) ≤ 2 ^ n := by
    exact_mod_cast (Nat.sub_le _ _).trans (Nat.choose_le_two_pow n k)
  have w496657 : Real.log ((n.choose k - 1 : ℕ) : ℝ) ≤ n := by
    rcases Nat.eq_zero_or_pos (n.choose k - 1) with h0 | hpos
    · rw [h0, Nat.cast_zero, Real.log_zero]
      exact ha0
    · exact (Real.log_le_log (by exact_mod_cast hpos) (by exact_mod_cast Nat.sub_le _ _)).trans f1
  have w816711 : Real.log (n.choose k - 1).factorial ≤ 2 ^ n * n :=
    (w355891 _).trans (mul_le_mul w337210 w496657 (Real.log_natCast_nonneg _) (by linarith))
  have w182488 : (k : ℝ) ≤ n := by exact_mod_cast hk
  have w544219 : (R : ℝ) ^ k ≤ (R : ℝ) ^ n := pow_le_pow_right₀ (by exact_mod_cast hR) hk
  have w532320 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have w747348 : (k : ℝ) * Real.log n.factorial ≤ n * (n : ℝ) ^ 2 := mul_le_mul w182488 w207706 w043475 ha0
  have w583709 : (k : ℝ) * h₁ ≤ n * h₁ := mul_le_mul_of_nonneg_right w182488 hh₁
  have w462446 : ((n.choose k - 1 : ℕ) : ℝ) * (Real.log k.factorial + k * h₁) ≤
      2 ^ n * ((n : ℝ) ^ 2 + n * h₁) :=
    mul_le_mul w337210 (add_le_add f2 w583709) (add_nonneg w189500 (mul_nonneg w532320 hh₁)) (by linarith)
  have w810668 : (R : ℝ) ^ k * (Real.log (n.choose k) + Real.log k.factorial + k * h₁) ≤
      (R : ℝ) ^ n * (n + (n : ℝ) ^ 2 + n * h₁) :=
    mul_le_mul w544219 (add_le_add (add_le_add f1 f2) w583709)
      (add_nonneg (add_nonneg w611070 w189500) (mul_nonneg w532320 hh₁)) (by linarith)
  have w623347 : (k : ℝ) * ((R : ℝ) ^ n * (Real.log n.factorial + n * h₁)) ≤
      n * ((R : ℝ) ^ n * ((n : ℝ) ^ 2 + n * h₁)) :=
    mul_le_mul w182488 (mul_le_mul_of_nonneg_left (add_le_add w207706 le_rfl) (by linarith))
      (mul_nonneg (by linarith) (add_nonneg w043475 (mul_nonneg ha0 hh₁))) ha0
  obtain ⟨P, hP⟩ : ∃ P : ℝ, P = ((R : ℝ) ^ n + 1) * 2 ^ n * ((n : ℝ) + 1) ^ 3 := ⟨_, rfl⟩
  have key : ∀ x y z : ℝ, 0 ≤ x → x ≤ (R : ℝ) ^ n + 1 → 0 ≤ y → y ≤ 2 ^ n → 0 ≤ z →
      z ≤ ((n : ℝ) + 1) ^ 3 → x * y * z ≤ P := fun x y z hx hxr hy w500833 hz hza => by
    rw [hP]
    exact mul_le_mul (mul_le_mul hxr w500833 hy (by linarith)) hza hz (by positivity)
  have w617143 : (n : ℝ) ≤ ((n : ℝ) + 1) ^ 3 := by nlinarith
  have w020316 : (n : ℝ) ^ 2 ≤ ((n : ℝ) + 1) ^ 3 := by nlinarith
  have w209388 : (n : ℝ) ^ 3 ≤ ((n : ℝ) + 1) ^ 3 := pow_le_pow_left₀ ha0 (by linarith) 3
  have m1 := key 1 1 n zero_le_one (by linarith) zero_le_one w038255 ha0 w617143
  have w066881 := key 1 1 ((n : ℝ) ^ 2) zero_le_one (by linarith) zero_le_one w038255 (by positivity) w020316
  have w894543 := key 1 1 ((n : ℝ) ^ 3) zero_le_one (by linarith) zero_le_one w038255 (by positivity) w209388
  have w258653 := key 1 (2 ^ n) n zero_le_one (by linarith) (by linarith) le_rfl ha0 w617143
  have w743280 := key 1 (2 ^ n) ((n : ℝ) ^ 2) zero_le_one (by linarith) (by linarith) le_rfl
    (by positivity) w020316
  have w399601 := key ((R : ℝ) ^ n) 1 n (by linarith) (by linarith) zero_le_one w038255 ha0 w617143
  have w605206 := key ((R : ℝ) ^ n) 1 ((n : ℝ) ^ 2) (by linarith) (by linarith) zero_le_one w038255
    (by positivity) w020316
  have w844132 := key ((R : ℝ) ^ n) 1 ((n : ℝ) ^ 3) (by linarith) (by linarith) zero_le_one w038255
    (by positivity) w209388
  have hm1 := mul_le_mul_of_nonneg_right m1 hh₁
  have w220255 := mul_le_mul_of_nonneg_right w258653 hh₁
  have w829658 := mul_le_mul_of_nonneg_right w399601 hh₁
  have w321957 := mul_le_mul_of_nonneg_right w605206 hh₁
  have hgoal : 16 * ((R : ℝ) ^ n + 1) * 2 ^ n * ((n : ℝ) + 1) ^ 3 * (1 + h₁) =
      16 * P * (1 + h₁) := by
    rw [hP]
    ring
  have hP0 : 0 ≤ P := by rw [hP]; positivity
  have w627885 : 0 ≤ P * h₁ := mul_nonneg hP0 hh₁
  rw [hgoal]
  linarith [hP0, w627885, hm1, w220255, w829658, w321957, m1, w066881, w894543, w258653, w743280, w399601, w605206, w844132, w747348, w583709, w462446, w810668, w623347, w816711]

end w439130.v447140.v804606.w839857
