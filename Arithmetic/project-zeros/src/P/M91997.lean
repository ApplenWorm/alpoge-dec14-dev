module

public import P.M40442
public import P.M59124
public import P.M02033
public import P.M30836

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace w920300.w614766.w683410

open w883580 w357961 w357961.w080701 w903466

def w387122 (sc : w816080) (k : ℕ) (hG : 4 * sc.T ≤ sc.G) (he : 4 * sc.e ≤ ((4 * sc.T) ^ (k + 1))⁻¹) : w816080 where
  ω := sc.ω
  n := sc.n
  T := 4 * sc.T
  e := ((4 * sc.T) ^ (k + 1))⁻¹
  τ := sc.τ
  G := sc.G
  lo := sc.lo
  Y := sc.Y
  w694196 := sc.w694196
  w098468 := sc.w098468
  w746105 := sc.w746105.trans (by linarith [sc.w487912])
  w487912 := by linarith [sc.w487912]
  w935568 := hG
  w126749 := by have := sc.w487912; positivity
  w174030 := by
    have hT : 1 ≤ 4 * sc.T := by linarith [sc.w487912]
    rw [one_div]
    exact inv_anti₀ (by linarith) (le_self_pow₀ hT (by omega))
  w282656 := sc.w282656
  w840497 := by
    have hT : 0 < sc.T := by linarith [sc.w487912]
    refine sc.w840497.trans (pow_le_pow_left₀ (div_nonneg sc.w126749.le hT.le) ?_ 4)
    rw [div_le_div_iff₀ hT (by linarith)]
    nlinarith
  w659948 := by
    have he0 := sc.w126749
    have w736210 : 0 ≤ sc.G := by linarith [sc.w935568, sc.w487912]
    have hpos : 0 < ((4 * sc.T) ^ (k + 1))⁻¹ := by have := sc.w487912; positivity
    refine le_trans (pow_le_pow_left₀ (by positivity) ?_ 20) sc.w659948
    exact div_le_div_of_nonneg_left w736210 he0 (by linarith)

theorem w140537 (hS : w416668) (k : ℕ) :
    ∃ c : ℕ, ∀ (w : w883580.w178017) (s : w816080) (g : w566519) (q₀ l L m : ℕ) (a : ℕ → ℝ → ℝ≥0) (q : ℕ) [NeZero q],
      w192698 c s g q₀ l L m a q →
      ∀ (Q : ℕ) [NeZero Q], (q : ℝ) * s.T ^ 10 ≤ Q → Real.log Q ≤ s.T / 2 → ∀ J : w.w514595 s Q a,
        ∃ (hG : 4 * s.T ≤ s.G) (he : 4 * s.e ≤ ((4 * s.T) ^ (k + 1))⁻¹),
          (∃ J' : w.w514595 (w387122 s k hG he) Q a, J'.Y = J.Y) ∧
          ∃ (Q₂ : ℕ) (_ : NeZero Q₂), 4 * (Q : ℝ) ≤ s.τ * Q₂ ∧ Real.log Q₂ ≤ 2 * s.T ∧
            Nonempty (w.w514595 (w387122 s k hG he) Q₂ a) := by
  obtain ⟨cH, hH⟩ := w334618 hS
  refine ⟨2 * cH * (2 * k + 3) + 4 * k + 40, ?_⟩
  intro w s g q₀ l L m a q _ w181343 Q _ hQ w119461 J
  set C := 2 * cH * (2 * k + 3) + 4 * k + 40 with hC
  obtain ⟨⟨⟨he, w665466⟩, hW⟩, hG, -, -, -, -, -, -, -, hon, -, -, -⟩ := w181343
  have hT := s.w487912
  have w857782 : (1 : ℝ) ≤ s.T := by linarith
  have w404670 : 0 < s.T := by linarith
  have hβ : 1 ≤ g.β := (one_le_pow₀ w857782).trans hW.2.2.1
  have w813904 : 1 ≤ g.β * s.T := one_le_mul_of_one_le_of_one_le hβ w857782
  have w231552 : s.T ≤ g.β * s.T := le_mul_of_one_le_left w404670.le hβ
  have w144431 : 4 * s.T ≤ s.T ^ 2 := by nlinarith
  have w841855 : ∀ j : ℕ, (4 * s.T) ^ j ≤ s.T ^ (2 * j) := fun j => by
    rw [pow_mul]; exact pow_le_pow_left₀ (by linarith) w144431 j
  have w394784 : 4 * s.T ≤ s.G := by
    calc 4 * s.T ≤ s.T ^ 2 := w144431
      _ ≤ (g.β * s.T) ^ 2 := pow_le_pow_left₀ w404670.le w231552 2
      _ ≤ (g.β * s.T) ^ C := pow_le_pow_right₀ w813904 (by omega)
      _ ≤ s.G := hG
  have hA : 4 * (4 * s.T) ^ (k + 1) ≤ s.T ^ C := by
    calc 4 * (4 * s.T) ^ (k + 1) ≤ s.T * s.T ^ (2 * (k + 1)) :=
          mul_le_mul (by linarith) (w841855 _) (by positivity) w404670.le
      _ = s.T ^ (2 * (k + 1) + 1) := by ring
      _ ≤ s.T ^ C := pow_le_pow_right₀ w857782 (by omega)
  have hpos : 0 < 4 * (4 * s.T) ^ (k + 1) := by positivity
  have w908112 : 4 * s.e ≤ ((4 * s.T) ^ (k + 1))⁻¹ := by
    have h1 : (s.T ^ C)⁻¹ ≤ (4 * (4 * s.T) ^ (k + 1))⁻¹ := inv_anti₀ hpos hA
    have h2 : 4 * (4 * (4 * s.T) ^ (k + 1))⁻¹ = ((4 * s.T) ^ (k + 1))⁻¹ := by
      rw [mul_inv, ← mul_assoc, mul_inv_cancel₀ (by norm_num : (4 : ℝ) ≠ 0), one_mul]
    linarith
  refine ⟨w394784, w908112, ?_, ?_⟩
  · exact w883580.w178017.w514595.v746314 w J (sc' := w387122 s k w394784 w908112) rfl rfl rfl rfl (by show s.T ≤ 4 * s.T; linarith)
      (by show s.e ≤ ((4 * s.T) ^ (k + 1))⁻¹; linarith [s.w126749]) le_rfl le_rfl J.hat
  have w155199 : (2 * (k + 1) + 1) * cH ≤ C := by
    have e1 : (2 * (k + 1) + 1) * cH = cH * (2 * k + 3) := by ring
    have e2 : 2 * cH * (2 * k + 3) = 2 * (cH * (2 * k + 3)) := by ring
    rw [e1, hC, e2]
    generalize cH * (2 * k + 3) = x
    omega
  have w775492 : 2 * ((k + 1) * cH) ≤ C := by
    have w694113 : 2 * ((k + 1) * cH) + cH = (2 * (k + 1) + 1) * cH := by ring
    omega
  have w605702 : (C : ℝ) * Real.log (g.β * s.T) ≤ s.T := by
    have w029168 : 0 < (g.β * s.T) ^ C := pow_pos (by linarith) C
    have h1 : Real.log ((g.β * s.T) ^ C) ≤ Real.log s.Y :=
      Real.log_le_log w029168 (hW.2.2.2.1.trans s.w498222)
    rw [Real.log_pow] at h1
    linarith [s.w041072]
  have w740422 : 0 ≤ Real.log (g.β * s.T) := Real.log_nonneg w813904
  have w331395 : Real.log g.β ≤ Real.log (g.β * s.T) :=
    Real.log_le_log (by linarith) (le_mul_of_one_le_right (by linarith) w857782)
  have w885282 : 0 ≤ Real.log g.β := Real.log_nonneg hβ
  have w582607 : (20 : ℝ) * Real.log (g.β * s.T) ≤ C * Real.log (g.β * s.T) :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast (show 20 ≤ C by omega)) w740422
  have w618489 : 2 * (cH : ℝ) * (2 * k + 3) * Real.log (g.β * s.T) ≤ C * Real.log (g.β * s.T) :=
    mul_le_mul_of_nonneg_right (by rw [hC]; push_cast; linarith) w740422
  have w783926 : 4 * s.T ≤ (4 * s.T) ^ (k + 1) := le_self_pow₀ (by linarith) (by omega)
  have w826553 : Real.log (4 * s.T) ≤ 2 * Real.log (g.β * s.T) := by
    calc Real.log (4 * s.T) ≤ Real.log (s.T ^ 2) := Real.log_le_log (by positivity) w144431
      _ = 2 * Real.log s.T := by rw [Real.log_pow]; norm_num
      _ ≤ 2 * Real.log (g.β * s.T) := by linarith [Real.log_le_log w404670 w231552]
  have w761602 : Real.log (g.β * (4 * s.T) ^ (k + 1)) ≤ (2 * k + 3) * Real.log (g.β * s.T) := by
    rw [Real.log_mul (by positivity) (by positivity), Real.log_pow]
    push_cast
    nlinarith
  have w146387 : (1 : ℝ) ≤ Q := by exact_mod_cast NeZero.one_le
  set w064955 : ℝ := 4 * Q * g.β with hM1
  set M2 : ℝ := s.Y ^ s.n * (g.β * (4 * s.T) ^ (k + 1)) ^ cH with hM2
  have w053895 : 1 ≤ w064955 := by rw [hM1]; nlinarith
  have w855590 : Real.log w064955 ≤ 3 * s.T / 2 := by
    rw [hM1, Real.log_mul (by positivity) (by positivity), Real.log_mul (by norm_num) (by positivity)]
    have h4 : Real.log 4 ≤ 3 := by have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 4); linarith
    linarith
  have w228078 : Real.log M2 ≤ 3 * s.T / 2 := by
    have w597482 : 0 < s.Y := by linarith [s.w581903]
    rw [hM2, Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow]
    have h1 : (cH : ℝ) * Real.log (g.β * (4 * s.T) ^ (k + 1)) ≤ (cH : ℝ) * ((2 * k + 3) * Real.log (g.β * s.T)) :=
      mul_le_mul_of_nonneg_left w761602 (Nat.cast_nonneg _)
    have h2 := s.w746105
    nlinarith
  set M : ℝ := max w064955 M2 with hM
  have w891657 : 1 ≤ M := w053895.trans (le_max_left _ _)
  have w260099 : Real.log M ≤ 3 * s.T / 2 := by
    rcases le_total w064955 M2 with h | h
    · rw [hM, max_eq_right h]; exact w228078
    · rw [hM, max_eq_left h]; exact w855590
  have w173544 : 0 < ⌈M⌉₊ := Nat.ceil_pos.2 (by linarith)
  haveI : NeZero ⌈M⌉₊ := ⟨w173544.ne'⟩
  have w778380 : M ≤ (⌈M⌉₊ : ℝ) := Nat.le_ceil M
  have w547163 : (⌈M⌉₊ : ℝ) ≤ 2 * M := (Nat.ceil_lt_add_one (by linarith)).le.trans (by linarith)
  have w797581 : Real.log (⌈M⌉₊ : ℝ) ≤ 2 * s.T := by
    have h1 := Real.log_le_log (by positivity) w547163
    rw [Real.log_mul (by norm_num) (by linarith)] at h1
    have := Real.log_two_lt_d9
    linarith
  refine ⟨⌈M⌉₊, inferInstance, ?_, w797581, ?_⟩
  · have h1 : w064955 ≤ (⌈M⌉₊ : ℝ) := (le_max_left _ _).trans w778380
    have w607208 : 1 ≤ s.τ * g.β := by
      have := mul_le_mul_of_nonneg_right w665466 (by linarith : (0 : ℝ) ≤ g.β)
      rwa [inv_mul_cancel₀ (by linarith)] at this
    calc 4 * (Q : ℝ) ≤ 4 * Q * (s.τ * g.β) := le_mul_of_one_le_right (by positivity) w607208
      _ = s.τ * w064955 := by rw [hM1]; ring
      _ ≤ s.τ * ⌈M⌉₊ := mul_le_mul_of_nonneg_left h1 s.w282656.le
  · have w462571 : ((4 * s.T) ^ (k + 1)) ^ cH ≤ s.T ^ C := by
      rw [← pow_mul]; exact (w841855 _).trans (pow_le_pow_right₀ w857782 w775492)
    have hb : (g.β * (4 * s.T) ^ (k + 1)) ^ cH ≤ (g.β * s.T) ^ C := by
      calc (g.β * (4 * s.T) ^ (k + 1)) ^ cH ≤ ((g.β * s.T) ^ (2 * (k + 1) + 1)) ^ cH := by
            apply pow_le_pow_left₀ (by positivity)
            calc g.β * (4 * s.T) ^ (k + 1) ≤ g.β * s.T ^ (2 * (k + 1)) :=
                  mul_le_mul_of_nonneg_left (w841855 _) (by linarith)
              _ ≤ g.β ^ (2 * (k + 1) + 1) * s.T ^ (2 * (k + 1) + 1) :=
                  mul_le_mul (le_self_pow₀ hβ (by omega)) (pow_le_pow_right₀ w857782 (by omega)) (by positivity)
                    (by positivity)
              _ = (g.β * s.T) ^ (2 * (k + 1) + 1) := (mul_pow _ _ _).symm
        _ = (g.β * s.T) ^ ((2 * (k + 1) + 1) * cH) := by rw [← pow_mul]
        _ ≤ (g.β * s.T) ^ C := pow_le_pow_right₀ w813904 w155199
    have he1 : s.e ≤ 1 := s.w174030.trans (by rw [div_le_one w404670]; exact w857782)
    have hτ : s.τ ≤ (((4 * s.T) ^ (k + 1)) ^ cH)⁻¹ := by
      have h1 : s.e / s.T ≤ s.e := div_le_self s.w126749.le w857782
      have h2 : (s.e / s.T) ^ 4 ≤ s.e / s.T :=
        pow_le_of_le_one (div_nonneg s.w126749.le w404670.le) (h1.trans he1) (by norm_num)
      have h3 : (s.T ^ C)⁻¹ ≤ (((4 * s.T) ^ (k + 1)) ^ cH)⁻¹ := inv_anti₀ (by positivity) w462571
      exact s.w840497.trans (h2.trans (h1.trans (he.trans h3)))
    have w354342 : (⌈M⌉₊ : ℝ) ≤ Real.exp (4 * s.T) := by
      rw [← Real.exp_log (by exact_mod_cast w173544 : (0 : ℝ) < ⌈M⌉₊)]
      exact Real.exp_le_exp.2 (by linarith)
    have hQb : s.Y ^ s.n * (g.β * (4 * s.T) ^ (k + 1)) ^ cH ≤ (⌈M⌉₊ : ℝ) := (le_max_right _ _).trans w778380
    have w643445 : w386538 cH s g ((4 * s.T) ^ (k + 1)) :=
      w367241 hW ((by linarith : s.T ≤ 4 * s.T).trans w783926) w462571 hb
    exact hH w (w387122 s k w394784 w908112) g ((4 * s.T) ^ (k + 1)) w783926 le_rfl w643445 (hb.trans hG) hτ w665466 a ⌈M⌉₊
      J.w321324 hon J.le_one hQb w354342

end w920300.w614766.w683410
