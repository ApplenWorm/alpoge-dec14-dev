module
public import P.M26065
public import P.M86618
public import P.M52190
import P.M43888
import P.M29097
import P.M55414
import P.M54667
import P.M82320
import P.M59365
import P.M22007
import P.M09968

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace w920300.v359527
open w883580 w357961 w357961.w080701 w903466 v767560 w920300.w047857 w920300.Filter

theorem w471679 {Θ T m : ℝ} {c k : ℕ} (hΘ : 1 ≤ Θ) (hT : Θ ^ c ≤ T) (hm : 0 < m) (hk : (k : ℝ) * m ≤ c) :
    Θ ^ k ≤ T ^ (1 / m) := by
  have w423507 : 0 ≤ Θ := by linarith
  have h1 : Θ ^ ((k : ℝ) * m) ≤ T := by
    calc Θ ^ ((k : ℝ) * m) ≤ Θ ^ (c : ℝ) := Real.rpow_le_rpow_of_exponent_le hΘ hk
      _ = Θ ^ c := Real.rpow_natCast Θ c
      _ ≤ T := hT
  calc Θ ^ k = (Θ ^ ((k : ℝ) * m)) ^ (1 / m) := by
        rw [← Real.rpow_mul w423507, mul_assoc, mul_one_div_cancel hm.ne', mul_one, Real.rpow_natCast]
    _ ≤ T ^ (1 / m) := Real.rpow_le_rpow (Real.rpow_nonneg w423507 _) h1 (one_div_pos.mpr hm).le

theorem w369086 {T : ℝ} (hT : 1 ≤ T) {j : ℕ} (hj : j ≤ 7) :
    T ^ (-((1 / 3 : ℝ) ^ j)) ≤ T ^ (-(1 / 2187 : ℝ)) := by
  apply Real.rpow_le_rpow_of_exponent_le hT
  have h1 : (1 / 3 : ℝ) ^ 7 ≤ (1 / 3) ^ j := pow_le_pow_of_le_one (by norm_num) (by norm_num) hj
  have w911673 : (1 / 3 : ℝ) ^ 7 = 1 / 2187 := by norm_num
  rw [neg_le_neg_iff]
  linarith

theorem v034729 (hTS : v193216.w103517) (w158879 : w883580.w416668) : ∃ c₀ : ℕ, ∀ ce : ℕ, c₀ ≤ ce → ∀ A : ℕ, ∃ C c : ℕ,
    ∀ (w : w883580.w178017) (sc : w816080) (g : w566519), w111917 c₀ sc g →
    w386538 c sc g sc.T → (g.β * sc.T) ^ c ≤ sc.G → w648824.w841544 sc → sc.G ^ c ≤ sc.ω.Λ → sc.e = (sc.T ^ ce)⁻¹ →
    ∀ (Θ : ℝ) (r : ℕ), 1 ≤ r → r ≤ sc.n → (r : ℝ) ≤ Θ → 100 ≤ Θ → Θ ^ c ≤ sc.T →
      sc.n * Real.log sc.Y ≤ Θ → Real.log (g.β * sc.T) ≤ Θ → g.η ≤ 1 / 10 →
    ∀ (ϖ : ℝ≥0) (i₀ : ℕ), ⌈C * Real.log Θ / g.η⌉₊ ≤ i₀ → i₀ + ⌈Real.log 2 / g.η⌉₊ ≤ g.K →
      (ϖ : ℝ) = 2 / 5 * (g.β * Real.exp (i₀ * g.η)) →
    ∀ f : ℕ → ℕ, (∀ i, f i ≤ sc.n) →
      (∀ i, f i ≠ 0 → i < g.K ∧ g.w158275 i ⊆ Set.Icc (3 * (ϖ : ℝ)) (4 * ϖ)) →
    ∀ R : ℕ, (ϖ : ℝ) * sc.G ^ 2 ≤ R → (R : ℝ) ≤ sc.G ^ 4 →
    ∀ (q q' : ℕ) [NeZero q] [NeZero q'], (q' : ℝ) * 3 ^ r * (r + 1) * sc.T ^ 10 ≤ q →
      Real.log q + Real.log q' ≤ sc.T ^ (1 / 1000 : ℝ) → (C : ℝ) ^ r * sc.Y ^ sc.n * (g.β * sc.T) ^ c ≤ q' →
    ∀ (J : w.w514595 sc q (w501028 g f)) (J' : ∀ l : Fin (r + 1), w.w514595 sc q' (w200977 g f r l)),
      v477383.w623087 (w002081 r 0 J q' ϖ R)
        (w889322.smul (10 * r : ℝ≥0) (w889322.v361912 fun α : Unit × Fin (r + 1) => (J' α.2).tow223076.tow889322))
        (Θ ^ (-(A : ℝ))) := by
  obtain ⟨c₀, hc₀⟩ := w134787.w690192 hTS w158879
  refine ⟨c₀, fun ce hce A => ?_⟩
  obtain ⟨C, c₁, w821773, w528665⟩ := hc₀ ce hce (A + 1)
  refine ⟨C, c₁ + 3000 * (A + 10), ?_⟩
  intro w sc g w106278 w643445 w465659 w889606 w528228 he Θ r hr1 hrn w156941 hΘ w671688 w981415 w630171 hη ϖ i₀ hi₀ w339800 hϖ f w044520 hf R w235926
    w751564 q q' _ _ w985840 hlq w696307 J J'
  have w879478 : (100 : ℝ) ≤ sc.T := sc.w487912
  have w857782 : (1 : ℝ) ≤ sc.T := le_trans (by norm_num) w879478
  have w404670 : 0 < sc.T := lt_of_lt_of_le (by norm_num) w879478
  have w650868 : (1 : ℝ) ≤ Θ := le_trans (by norm_num) hΘ
  have w423507 : 0 < Θ := lt_of_lt_of_le (by norm_num) hΘ
  have w417284 : (1 : ℝ) ≤ sc.G := w857782.trans sc.w935568
  have hc1 : c₁ ≤ c₁ + 3000 * (A + 10) := by omega
  have w944431 : Θ ^ 2 ≤ sc.T ^ (1 / 1000 : ℝ) := by
    refine w471679 (m := 1000) w650868 w671688 (by norm_num) ?_
    have : ((2 * 1000 : ℕ) : ℝ) ≤ ((c₁ + 3000 * (A + 10) : ℕ) : ℝ) := by
      exact_mod_cast (show 2 * 1000 ≤ c₁ + 3000 * (A + 10) by omega)
    push_cast at this ⊢
    linarith only [this]
  have w155282 : 100 * Θ ≤ Θ ^ 2 := by rw [sq]; exact mul_le_mul_of_nonneg_right hΘ w423507.le
  have hu : sc.T ^ (-(1 / 2187 : ℝ)) ≤ (Θ ^ A)⁻¹ * (Θ ^ 5)⁻¹ := by
    have h := w471679 (m := 2187) (k := A + 5) w650868 w671688 (by norm_num) (by
      have : (((A + 5) * 2187 : ℕ) : ℝ) ≤ ((c₁ + 3000 * (A + 10) : ℕ) : ℝ) := by
        exact_mod_cast (show (A + 5) * 2187 ≤ c₁ + 3000 * (A + 10) by omega)
      push_cast at this ⊢
      linarith only [this])
    rw [Real.rpow_neg w404670.le, ← mul_inv, ← pow_add]
    exact inv_anti₀ (pow_pos w423507 _) h
  have w032394 : ∀ j ≤ 7, w648824.v670591 sc j ≤ sc.T ^ (-(1 / 2187 : ℝ)) := fun j hj => w369086 w857782 hj
  have hx0 : 0 ≤ (Θ ^ A)⁻¹ := inv_nonneg.2 (pow_nonneg w423507.le _)
  have hx1 : (Θ ^ A)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ w650868)
  have h5 : (Θ ^ 5)⁻¹ ≤ 1 / 10 ^ 10 := by
    rw [one_div]
    refine inv_anti₀ (by norm_num) ?_
    calc (10 : ℝ) ^ 10 = 100 ^ 5 := by norm_num
      _ ≤ Θ ^ 5 := pow_le_pow_left₀ (by norm_num) hΘ 5
  have hu' : sc.T ^ (-(1 / 2187 : ℝ)) ≤ (Θ ^ A)⁻¹ / 10 ^ 10 := by
    calc _ ≤ (Θ ^ A)⁻¹ * (Θ ^ 5)⁻¹ := hu
      _ ≤ (Θ ^ A)⁻¹ * (1 / 10 ^ 10) := mul_le_mul_of_nonneg_left h5 hx0
      _ = (Θ ^ A)⁻¹ / 10 ^ 10 := by ring
  have hxA : Θ ^ (-(A : ℝ)) = (Θ ^ A)⁻¹ := by rw [Real.rpow_neg w423507.le, Real.rpow_natCast]
  have w121025 : Θ ^ (-((A + 1 : ℕ) : ℝ)) ≤ (Θ ^ A)⁻¹ / 100 := by
    rw [Real.rpow_neg w423507.le, Real.rpow_natCast, pow_succ, mul_inv]
    have : Θ⁻¹ ≤ 1 / 100 := by rw [one_div]; exact inv_anti₀ (by norm_num) hΘ
    calc (Θ ^ A)⁻¹ * Θ⁻¹ ≤ (Θ ^ A)⁻¹ * (1 / 100) := mul_le_mul_of_nonneg_left this hx0
      _ = (Θ ^ A)⁻¹ / 100 := by ring
  have hW' := w643445
  obtain ⟨_, w354342, w874779, w691213, _, _, _, _⟩ := hW'
  have w814361 : 0 < g.β := g.w751549
  have hβ : sc.T ^ 2 ≤ g.β := (pow_le_pow_right₀ w857782 (by omega)).trans w874779
  have w414016 : 100 * sc.T ≤ sc.T ^ 2 := by rw [sq]; exact mul_le_mul_of_nonneg_right w879478 w404670.le
  have w222431 : g.β ≤ g.β * sc.T := le_mul_of_one_le_right w814361.le w857782
  have w967713 : 10 ≤ g.β * sc.T := by linarith only [w222431, hβ, w414016, w879478]
  have w320978 : (1 : ℝ) ≤ g.β * sc.T := by linarith only [w967713]
  have w829595 : g.β * sc.T ≤ (g.β * sc.T) ^ (c₁ + 3000 * (A + 10)) := le_self_pow₀ w320978 (by omega)
  have w053305 : (7 : ℝ) ≤ sc.lo := by linarith only [w691213, w829595, w967713]
  have w838541 : i₀ ≤ g.K := by omega
  have w603626 : 1 ≤ Real.exp (i₀ * g.η) := Real.one_le_exp (mul_nonneg (Nat.cast_nonneg _) g.w890138.le)
  have w611488 : Real.exp (i₀ * g.η) ≤ sc.T :=
    le_trans (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right (by exact_mod_cast w838541) g.w890138.le)) w354342
  have w326949 : g.β ≤ g.β * Real.exp (i₀ * g.η) := le_mul_of_one_le_right w814361.le w603626
  have w669437 : g.β * Real.exp (i₀ * g.η) ≤ g.β * sc.T := mul_le_mul_of_nonneg_left w611488 w814361.le
  have w070453 : sc.T ≤ (ϖ : ℝ) := by rw [hϖ]; linarith only [w326949, hβ, w414016, w879478]
  have w482701 : (ϖ : ℝ) ≤ sc.G := by rw [hϖ]; linarith only [w669437, w829595, w465659, w320978]
  have w041374 : (0 : ℝ) < ϖ := by linarith only [w070453, w404670]
  have w845218 : 0 < ϖ := by exact_mod_cast w041374
  have w099861 : sc.G ^ 2 ≤ (R : ℝ) / (ϖ : ℝ) := by
    rw [le_div_iff₀ w041374, mul_comm]; exact w235926
  have w094685 : (1 : ℝ) ≤ q := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne q)
  have w693152 : (1 : ℝ) ≤ q' := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne q')
  have w881253 : 0 ≤ Real.log q := Real.log_nonneg w094685
  have w450847 : 0 ≤ Real.log q' := Real.log_nonneg w693152
  have w142431 : Real.log q ≤ sc.T ^ (1 / 1000 : ℝ) := by linarith only [hlq, w450847]
  have w539763 : Real.log q' ≤ sc.T ^ (1 / 1000 : ℝ) := by linarith only [hlq, w881253]
  have w146387 : (3 : ℝ) ^ r * ((r : ℝ) + 1) * (q' : ℝ) * sc.T ^ 10 ≤ (q : ℝ) := by
    calc (3 : ℝ) ^ r * ((r : ℝ) + 1) * (q' : ℝ) * sc.T ^ 10 = (q' : ℝ) * 3 ^ r * (r + 1) * sc.T ^ 10 := by ring
      _ ≤ (q : ℝ) := w985840
  have w222804 : 10 * sc.Y ^ sc.n * sc.T ≤ sc.τ * q' := by
    have hC : (1 : ℝ) ≤ (C : ℝ) ^ r := one_le_pow₀ (by exact_mod_cast w821773)
    have h2 : 10 * sc.T * g.β ≤ (g.β * sc.T) ^ (c₁ + 3000 * (A + 10)) := by
      have : (g.β * sc.T) ^ 2 ≤ (g.β * sc.T) ^ (c₁ + 3000 * (A + 10)) := pow_le_pow_right₀ w320978 (by omega)
      have w754179 : 10 * (g.β * sc.T) ≤ (g.β * sc.T) ^ 2 := by
        rw [sq]; exact mul_le_mul_of_nonneg_right w967713 (by linarith only [w320978])
      linarith only [w754179, this]
    have h3 : 10 * sc.Y ^ sc.n * sc.T * g.β ≤ q' := by
      rcases le_or_gt 0 (sc.Y ^ sc.n) with hY | hY
      · have a1 := mul_le_mul_of_nonneg_left h2 hY
        have a2 : sc.Y ^ sc.n * (g.β * sc.T) ^ (c₁ + 3000 * (A + 10)) ≤
            (C : ℝ) ^ r * sc.Y ^ sc.n * (g.β * sc.T) ^ (c₁ + 3000 * (A + 10)) := by
          rw [mul_assoc]
          exact le_mul_of_one_le_left (mul_nonneg hY (pow_nonneg (by linarith) _)) hC
        linarith only [a1, a2, w696307]
      · linarith only [mul_neg_of_neg_of_pos hY (mul_pos w404670 w814361), w693152]
    have w404728 : g.β ≠ 0 := w814361.ne'
    calc 10 * sc.Y ^ sc.n * sc.T = g.β⁻¹ * (10 * sc.Y ^ sc.n * sc.T * g.β) := by
          rw [inv_mul_eq_div, mul_div_assoc, div_self w404728, mul_one]
      _ ≤ g.β⁻¹ * q' := mul_le_mul_of_nonneg_left h3 (inv_nonneg.2 w814361.le)
      _ ≤ sc.τ * q' := mul_le_mul_of_nonneg_right w106278.1.2 (by linarith only [w693152])
  set w624511 := sc.T ^ (1 / 1000 : ℝ)
  have hcard : (Fintype.card (Unit × Fin (r + 1)) : ℝ) ≤ w624511 := by
    rw [Fintype.card_prod, Fintype.card_unit, Fintype.card_fin]; push_cast; linarith only [w944431, w155282, hΘ, w156941]
  have w369358 : ((3 : ℕ) : ℝ) ≤ w624511 := by rw [Nat.cast_ofNat]; linarith only [w944431, w155282, hΘ]
  have hc3 : ∀ i : Fin 3, (w364621 (w071925 i) : ℝ) + r + (w794213 0 (w071925 i) : ℝ) ≤ w624511 := by
    intro i; fin_cases i <;> simp [w071925, w364621, w794213] <;> linarith only [w944431, w155282, hΘ, w156941]
  have w573381 : ∀ (i : Fin 3) (u : ℤ), w071925 i = some u → |u| ≤ 2 := by
    intro i u h; fin_cases i <;> simp [w071925] at h <;> subst h <;> norm_num
  have w167635 : v477383.w318935 (![0, 1, 2] : Fin 3 → ℤ) (1, 0) := ⟨by simp, fun v => by simp⟩
  have w240261 : (∀ i, (|(![0, 1, 2] : Fin 3 → ℤ) i| : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ)) ∧
      (|((1, 0) : ℤ × ℤ).1| : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) ∧ (|((1, 0) : ℤ × ℤ).2| : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) := by
    refine ⟨fun i => ?_, ?_, ?_⟩
    · fin_cases i <;> simp <;> linarith only [w944431, w155282, hΘ]
    · simp <;> linarith only [w944431, w155282, hΘ]
    · simp <;> linarith only [w944431, w155282, hΘ]
  have w730544 : sc.G ^ 100 ≤ sc.ω.Λ := le_trans (pow_le_pow_right₀ w417284 (by omega)) w528228
  have w023342 := fun i : Fin 3 => w920300.v468098.w963775.w186290
    (v173046.w341179 (Q := fun _ : Unit × Fin (r + 1) => q) (Q' := fun _ : Unit × Fin (r + 1) => q')
      (g := fun _ => w501028 g f) w889606 (w071925 i) (w573381 i) (w794213 0 (w071925 i)) (w364621 (w071925 i)) (hc3 i)
      (fun _ => J) (fun _ => w222804) (fun _ => hlq) hcard) w099861
  have w869610 : ((10 * r / 3 : ℝ≥0) : ℝ) ≤ w624511 := by push_cast; linarith only [w944431, w155282, hΘ, w156941]
  have w122121 : w648824.v670591 sc 5 ≤ 1 / 100 := by linarith only [w032394 5 (by norm_num), hu', hx1]
  have w918993 := w528665 w sc g w106278 (w883580.w481519.w451129 w643445 hc1)
    ((pow_le_pow_right₀ w320978 hc1).trans w465659) w889606 ((pow_le_pow_right₀ w417284 hc1).trans w528228) he Θ r hr1 hrn w156941 hΘ
    ((pow_le_pow_right₀ w650868 hc1).trans w671688) w981415 w630171 hη ϖ i₀ hi₀ w339800 hϖ f w044520 hf
  have w752278 := v173046.w673700 (Φ := Unit) (r := r) w889606 w999859 (by norm_num) w369358 w167635 w240261 ϖ w070453 w482701 R
    w751564 w730544 w071925 w573381 (fun i => w364621 (w071925 i)) (fun i => w794213 0 (w071925 i)) hc3
    (g := fun _ _ => w501028 g f) (fun _ _ => J.w321324) (fun _ _ => J.le_one) hcard (Q := fun _ _ => q)
    (fun _ _ => w142431) (fun _ _ => J) q' (fun _ _ => w146387) w222804 w122121 w023342 (10 * r / 3 : ℝ≥0) w869610
    (a' := fun α => w200977 g f r α.2) (fun α => (J' α.2).w321324) (fun α => (J' α.2).le_one) (fun α => J' α.2)
    (3⁻¹ * Θ ^ (-((A + 1 : ℕ) : ℝ))) (by
      refine v052466.w953472.mono sc.ω w918993 (by linarith only [w121025, hx1]) fun P hP h E hE => ?_
      have h7 : 7 ≤ (P : ℕ) := by
        have : (7 : ℝ) ≤ (P : ℕ) := w053305.trans (sc.w694196 P hP).1
        exact_mod_cast this
      have hd := h E hE
      rw [w134787.w203539 g f w044520 r 0 w845218 P h7 hE, ← w134787.w265323 (w := w) g f hr1 w044520 P hE] at hd
      have e1 : ∀ z : (w.core P).W'.M.F, (10 * r : ℝ≥0) • z = (3 : ℝ≥0) • ((10 * r / 3 : ℝ≥0) • z) := by
        intro z; rw [smul_smul]; congr 1; exact NNReal.eq (by push_cast; ring)
      have w300559 : ((3 : ℝ≥0) : ℝ) = 3 := by norm_num
      rw [e1, w903466.v039638, w300559] at hd
      refine le_of_mul_le_mul_left ?_ (by norm_num : (0 : ℝ) < 3)
      exact hd.trans (le_of_eq (by ring)))
  intro X hX
  have h1 := v477383.w623087.smul 3 w752278 X hX
  have e2 : ((w889322.smul (10 * r : ℝ≥0) (w889322.v361912 fun α : Unit × Fin (r + 1) => (J' α.2).tow223076.tow889322)).Y X) =
      (w889322.smul 3 (w889322.smul (10 * r / 3 : ℝ≥0) (w889322.v361912 fun α : Unit × Fin (r + 1) => (J' α.2).tow223076.tow889322))).Y X := by
    show (10 * r : ℝ≥0) • _ = (3 : ℝ≥0) • ((10 * r / 3 : ℝ≥0) • _)
    rw [smul_smul]; congr 1; exact NNReal.eq (by push_cast; ring)
  rw [e2]
  refine h1.trans ?_
  have w300559 : ((3 : ℝ≥0) : ℝ) = 3 := by norm_num
  rw [hxA, w300559]
  linarith only [w121025, w032394 7 le_rfl, w032394 5 (by norm_num), hu', hx0]

theorem v015178 (hTS : v193216.w103517) (w158879 : w883580.w416668) : ∃ c₀ : ℕ, ∀ ce : ℕ, c₀ ≤ ce → ∀ A : ℕ, ∃ C c : ℕ,
    ∀ (w : w883580.w178017) (sc : w816080) (g : w566519), w111917 c₀ sc g →
    w386538 c sc g sc.T → (g.β * sc.T) ^ c ≤ sc.G → w648824.w841544 sc → sc.G ^ c ≤ sc.ω.Λ → sc.e = (sc.T ^ ce)⁻¹ →
    ∀ (Θ : ℝ) (r : ℕ), 1 ≤ r → r ≤ sc.n → (r : ℝ) ≤ Θ → 100 ≤ Θ → Θ ^ c ≤ sc.T →
      sc.n * Real.log sc.Y ≤ Θ → Real.log (g.β * sc.T) ≤ Θ → g.η ≤ 1 / 10 →
    ∀ (ϖ : ℝ≥0) (i₀ : ℕ), ⌈C * Real.log Θ / g.η⌉₊ ≤ i₀ → i₀ + ⌈Real.log 2 / g.η⌉₊ ≤ g.K →
      (ϖ : ℝ) = 2 / 5 * (g.β * Real.exp (i₀ * g.η)) →
    ∀ (U : Finset ℕ) (n' : ℕ), r ≤ n' → n' ≤ sc.n →
      (∀ i ∈ U, i < g.K ∧ g.w158275 i ⊆ Set.Icc (3 * (ϖ : ℝ)) (4 * ϖ)) →
    ∀ R : ℕ, (ϖ : ℝ) * sc.G ^ 2 ≤ R → (R : ℝ) ≤ sc.G ^ 4 →
    ∀ (q q' : ℕ) [NeZero q] [NeZero q'], (∃ e' : ℕ, q' = 2 ^ e') → (q' : ℝ) * 3 ^ r * (r + 1) * sc.T ^ 10 ≤ q →
      Real.log q + Real.log q' ≤ sc.T ^ (1 / 1000 : ℝ) → (C : ℝ) ^ r * sc.Y ^ sc.n * (g.β * sc.T) ^ c ≤ q' →
    ∀ (J : w.w514595 sc q (w501028 g fun i => if i ∈ U then n' else 0))
      (J' : ∀ l : Fin (r + 1), w.w514595 sc q' (w176730 g U r l)),
      v477383.w623087 (v477383.w145985 (5 * r : ℝ≥0) (w002081 r 0 J q' ϖ R))
        (w889322.smul (r : ℝ≥0) (w889322.v361912 fun α : Unit × Fin (r + 1) => (J' α.2).tow223076.tow889322))
        (Θ ^ (-(A : ℝ))) :=
  w134787.w798713 hTS w158879 (v034729 hTS w158879)

end w920300.v359527
