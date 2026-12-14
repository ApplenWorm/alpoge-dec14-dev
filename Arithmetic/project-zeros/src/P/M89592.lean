module

public import P.M40442
public import P.M91997
public import P.M30320
public import P.M70164
public import P.M41127
public import P.M02711
public import P.M24918

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace w920300.w614766

open w883580 w357961 w357961.w080701 w903466

theorem w245020 (hS : w416668) (k c₁ : ℕ) :
    ∃ c : ℕ, ∀ (w : w883580.w178017) (s : w816080) (g : w566519) (q₀ l L m : ℕ) (a : ℕ → ℝ → ℝ≥0) (q : ℕ) [NeZero q],
      w192698 c s g q₀ l L m a q →
      ∀ (Q : ℕ) [NeZero Q], (q : ℝ) * s.T ^ 10 ≤ Q → Real.log Q ≤ s.T / 2 →
      ∀ (J : w.w514595 s Q a) (B : w131897 → ZMod Q) (X : w131897 → ZMod q), w369767 (v908891 B X) →
        dist (J.Y (v156606 B (w136914 X)) ⊞₂ w851296 w.A.tow058570 B)
          (w831599 X (J.Y (v156606 B (w136914 X)) ⊞₂ w851296 w.A.tow058570 B) ⊞₂ w851296 w.A.tow058570 B) ≤
          2 * ((50 * ((4 * s.T) ^ (k + 1))⁻¹ + (20 * ((4 * s.T) ^ (k + 1))⁻¹ +
              20 * w176568 (2 * ((q : ℝ) / Q) + 2 * s.τ) (4 * s.T))) +
            √(2 * (s.T ^ c₁)⁻¹ + 2 * (50 * ((4 * s.T) ^ (k + 1))⁻¹ + (20 * ((4 * s.T) ^ (k + 1))⁻¹ +
              20 * w176568 (2 * ((q : ℝ) / Q) + 2 * s.τ) (4 * s.T))) * √(Real.log Q))) := by
  obtain ⟨w175595, w513829⟩ := w683410.w140537 hS k
  obtain ⟨cF, hF⟩ := v476208.w868051 hS c₁
  refine ⟨w175595 + cF + 2, ?_⟩
  intro w s g q₀ l L m a q _ w181343 Q _ hQ w119461 J B X hBX
  obtain ⟨hG', w681963, ⟨J', hJ'⟩, Q₂, hQ₂, w802026, w797581, ⟨J₂⟩⟩ :=
    w513829 w s g q₀ l L m a q (w181343.mono (by omega)) Q hQ w119461 J
  haveI := hQ₂
  obtain ⟨w845738, w927910, hq₀, w474728, w717807, hL, hm, hst, hle, hon, w054873, w674725, -⟩ :=
    w181343.mono (show cF ≤ w175595 + cF + 2 by omega)
  have hip := hF w s g w845738 w927910 q₀ hq₀ w474728 l L w717807 hL a m hm hst hle hon w054873 q w674725 Q hQ w119461 J B X hBX
  obtain ⟨⟨⟨w441559, -⟩, -⟩, -⟩ := w181343.mono (show 2 ≤ w175595 + cF + 2 by omega)
  have hT := s.w487912
  have w404670 : 0 < s.T := by linarith
  have w307765 : (0 : ℝ) < Q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne Q)
  have w201064 : (0 : ℝ) < Q₂ := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne Q₂)
  have w094685 : (1 : ℝ) ≤ q := by exact_mod_cast NeZero.one_le
  have w071167 : q ≤ Q := by
    have h1 : (q : ℝ) ≤ q * s.T ^ 10 := le_mul_of_one_le_right (by linarith) (one_le_pow₀ (by linarith))
    exact_mod_cast h1.trans hQ
  have w005963 : s.τ ≤ (s.T ^ 12)⁻¹ := by
    have h1 : s.e / s.T ≤ (s.T ^ 3)⁻¹ := by
      rw [div_le_iff₀ w404670]
      have h3 : s.T ^ 3 = s.T ^ 2 * s.T := by ring
      calc s.e ≤ (s.T ^ 2)⁻¹ := w441559
        _ = (s.T ^ 3)⁻¹ * s.T := by rw [h3, mul_inv, mul_assoc, inv_mul_cancel₀ w404670.ne', mul_one]
    calc s.τ ≤ (s.e / s.T) ^ 4 := s.w840497
      _ ≤ ((s.T ^ 3)⁻¹) ^ 4 := pow_le_pow_left₀ (div_nonneg s.w126749.le w404670.le) h1 4
      _ = (s.T ^ 12)⁻¹ := by rw [inv_pow, ← pow_mul]
  have hτ1 : s.τ ≤ 1 := w005963.trans (inv_le_one_of_one_le₀ (one_le_pow₀ (by linarith)))
  have w829011 : Q ≤ Q₂ := by
    have : (Q : ℝ) ≤ Q₂ := by nlinarith [s.w282656]
    exact_mod_cast this
  obtain ⟨D, w575570, w793388⟩ := w264918 (ZMod Q₂) hBX.1
  have w553871 : Indep B X := (w250976.1 hBX).2.2
  have w955620 : w369767 B := w063112.w812984 hBX
  have w815779 : w369767 X := w063112.w949131 hBX
  have hXD : Indep X D := w793388.symm.mono (w063112.w240671 B X) (w063112.w656511 D)
  have w762869 : Indep B (v908891 X D) := (Indep.v084743 w793388 w553871).2.mono (w063112.w656511 B) (fun ω ω' h => by
      simp only [v908891, Prod.mk.injEq] at h ⊢; exact ⟨h.2, h.1⟩)
  have w015004 : w369767 fun ω => (B ω, X ω, D ω) :=
    w250976.2 ⟨w955620, w250976.2 ⟨w815779, w575570, hXD⟩, w762869⟩
  set V : w131897 → ZMod Q := v156606 B (w136914 X) with w885043
  have w205671 : w704569 V (v908891 B X) :=
    w063112.w733382 (v908891 B X) (fun p : ZMod Q × ZMod q => p.1 + ((p.2.val : ℤ) : ZMod Q))
  have w406998 : w369767 V := w063112.w812984 (hBX.w153800 (fun x : ZMod q => ((x.val : ℤ) : ZMod Q)))
  have w415589 : Indep V D := w793388.symm.mono w205671 (w063112.w656511 D)
  set ι : ZMod Q → ZMod Q₂ := fun b => ((b.val : ℕ) : ZMod Q₂) with hι
  set V₃ : w131897 → ZMod Q₂ := fun ω => D ω + ι (V ω) with hV₃
  have w162653 : w369767 V₃ := (Indep.w381272 w575570 w415589.symm (fun v => Equiv.addRight (ι v))).1
  set B'' : w131897 → ZMod Q₂ := fun ω => D ω + ι (B ω) with w975661
  set V₂ : w131897 → ZMod Q₂ := v156606 B'' (w136914 X) with hV₂
  have w835734 : w369767 V₂ := by
    have h := (Indep.w381272 w575570 w793388
      (fun p : ZMod Q × ZMod q => Equiv.addRight (ι p.1 + ((p.2.val : ℤ) : ZMod Q₂)))).1
    have heq : V₂ = fun ω => (Equiv.addRight (ι (B ω) + (((X ω).val : ℤ) : ZMod Q₂))) (D ω) := by
      funext ω
      simp only [hV₂, w975661, v156606, w136914, Equiv.coe_addRight]
      ring
    rw [heq]
    exact h
  have hcast : ∀ n : ℕ, n < Q₂ → ((n : ZMod Q₂)).val = n := fun n hn => by
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt hn]
  have hunit := v476208.w991921 w J₂ J' (w856897 := 1) le_rfl (fun P _ => Nat.coprime_one_left P) w575570.1
    (by
      show (Fintype.card (ZMod Q₂) : ℝ) ≤ Real.exp (4 * s.T)
      rw [ZMod.card]
      calc (Q₂ : ℝ) = Real.exp (Real.log Q₂) := (Real.exp_log w201064).symm
        _ ≤ Real.exp (4 * s.T) := Real.exp_le_exp.2 (by linarith))
    w406998 w415589 (fun d : ZMod Q₂ => ((d.val : ℕ) : ℤ)) w162653 (by
      refine (w883580.w961856.w283086 (B := fun ω => Q₂ - Q ≤ (D ω).val) fun ω h => ?_).trans ?_
      · by_contra hlt
        push_neg at hlt
        apply h
        have hVl : (V ω).val < Q := ZMod.val_lt _
        have w166992 : (ι (V ω)).val = (V ω).val := hcast _ (by omega)
        have w081924 : (D ω + ι (V ω)).val = (D ω).val + (V ω).val := by
          rw [ZMod.val_add_of_lt (by rw [w166992]; omega), w166992]
        have key : (((D ω + ι (V ω)).val : ℕ) : ℤ) = (((D ω).val : ℕ) : ℤ) + ((1 : ℕ) : ℤ) * (((V ω).val : ℕ) : ℤ) := by
          rw [w081924]; push_cast; ring
        exact key
      · refine (w883580.w961856.w386162 w575570 (Q₂ - Q)).trans ?_
        rw [Nat.sub_sub_self w829011]
        show (Q : ℝ) / Q₂ ≤ s.τ / 4
        rw [div_le_div_iff₀ w201064 (by norm_num)]
        linarith)
  rw [hJ'] at hunit
  have w069565 : v780494 (fun ω => w136914 V₃ ω ≠ w136914 V₂ ω) ≤ (q : ℝ) / Q := by
    refine (w883580.w961856.w283086 (B := fun ω => Q - q ≤ (B ω).val) fun ω h => ?_).trans ?_
    · by_contra hlt
      push_neg at hlt
      apply h
      have w168011 : (X ω).val < q := ZMod.val_lt _
      have hx : ((((X ω).val : ℤ) : ZMod Q)).val = (X ω).val := by
        rw [Int.cast_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
      have hV : (V ω).val = (B ω).val + (X ω).val := by
        show (B ω + (((X ω).val : ℤ) : ZMod Q)).val = _
        rw [ZMod.val_add_of_lt (by rw [hx]; omega), hx]
      have h32 : V₃ ω = V₂ ω := by
        show D ω + ι (V ω) = D ω + ι (B ω) + (((X ω).val : ℤ) : ZMod Q₂)
        simp only [hι, hV, Nat.cast_add, Int.cast_natCast]
        ring
      show (((V₃ ω).val : ℕ) : ℤ) = (((V₂ ω).val : ℕ) : ℤ)
      rw [h32]
    · refine (w883580.w961856.w386162 w955620 (Q - q)).trans ?_
      rw [Nat.sub_sub_self w071167]
  have w972157 : (q : ℝ) / Q ≤ (s.T ^ 10)⁻¹ := by
    rw [div_le_iff₀ w307765]
    have w957931 : 0 < s.T ^ 10 := by positivity
    calc (q : ℝ) = (s.T ^ 10)⁻¹ * (q * s.T ^ 10) := by
          rw [mul_comm (q : ℝ), ← mul_assoc, inv_mul_cancel₀ w957931.ne', one_mul]
      _ ≤ (s.T ^ 10)⁻¹ * Q := mul_le_mul_of_nonneg_left hQ (by positivity)
  have w287814 : (q : ℝ) / Q ≤ 1 / 4 := by
    have h4 : (4 : ℝ) ≤ s.T ^ 10 := le_trans (by linarith) (le_self_pow₀ (by linarith) (by norm_num))
    exact w972157.trans (by rw [one_div]; exact inv_anti₀ (by norm_num) h4)
  have w472331 := w883580.w178017.w514595.w979577 w J₂ J₂ w162653 w835734 w287814 w069565
  have hd : dist (J.Y V ⊞₂ w851296 w.A.tow058570 D) (J₂.Y V₂ ⊞₂ w851296 w.A.tow058570 D) ≤
      50 * ((4 * s.T) ^ (k + 1))⁻¹ + (20 * ((4 * s.T) ^ (k + 1))⁻¹ +
        20 * w176568 (2 * ((q : ℝ) / Q) + 2 * s.τ) (4 * s.T)) := by
    have h2 : dist (J₂.Y V₃ ⊞₂ w851296 w.A.tow058570 D) (J₂.Y V₂ ⊞₂ w851296 w.A.tow058570 D) ≤
        dist (J₂.Y V₃) (J₂.Y V₂) := by
      have := w933315 (J₂.Y V₃) (w851296 w.A.tow058570 D) (J₂.Y V₂) (w851296 w.A.tow058570 D)
      simpa using this
    calc dist (J.Y V ⊞₂ w851296 w.A.tow058570 D) (J₂.Y V₂ ⊞₂ w851296 w.A.tow058570 D)
        ≤ dist (J.Y V ⊞₂ w851296 w.A.tow058570 D) (J₂.Y V₃ ⊞₂ w851296 w.A.tow058570 D) +
          dist (J₂.Y V₃ ⊞₂ w851296 w.A.tow058570 D) (J₂.Y V₂ ⊞₂ w851296 w.A.tow058570 D) := dist_triangle _ _ _
      _ ≤ _ := add_le_add (by rw [dist_comm]; exact hunit) (h2.trans w472331)
  have ha0 : (J.Y V).v463997 = 0 := J.mean V w406998
  have w741467 : v050344 (v908891 B X) (J.Y V) := v050344.mono (J.fix V w406998) w205671
  have w902466 : (J₂.Y V₂).v463997 = 0 := J₂.mean V₂ w835734
  have w238949 : v050344 (v908891 (fun ω => D ω + ι (B ω)) X) (J₂.Y V₂) :=
    v050344.mono (J₂.fix V₂ w835734)
      (w063112.w733382 (v908891 B'' X) (fun p : ZMod Q₂ × ZMod q => p.1 + ((p.2.val : ℤ) : ZMod Q₂)))
  have w613740 := (v476208.w037057 w.A w015004 ι ha0 w741467 w902466 w238949 hd hip).2.2
  have hH : H B = Real.log Q := by rw [w955620.H, ZMod.card]
  rw [hH] at w613740
  exact w613740

theorem w623048 (hS : w416668) :
    ∃ c : ℕ, ∀ (w : w883580.w178017) (s : w816080) (g : w566519) (q₀ l L m : ℕ) (a : ℕ → ℝ → ℝ≥0) (q : ℕ) [NeZero q],
      w192698 c s g q₀ l L m a q →
      ∀ (Q : ℕ) [NeZero Q], (q : ℝ) * s.T ^ 10 ≤ Q → Real.log Q ≤ s.T / 2 →
      ∀ (J : w.w514595 s Q a) (B : w131897 → ZMod Q) (X : w131897 → ZMod q), w369767 (v908891 B X) →
        dist (J.Y (v156606 B (w136914 X)) ⊞₂ w851296 w.A.tow058570 B)
          (w831599 X (J.Y (v156606 B (w136914 X)) ⊞₂ w851296 w.A.tow058570 B) ⊞₂ w851296 w.A.tow058570 B) ≤ (4 * s.T)⁻¹ := by
  obtain ⟨c, hc⟩ := w245020 hS 4 5
  refine ⟨c + 2, ?_⟩
  intro w s g q₀ l L m a q _ w181343 Q _ hQ w119461 J B X hBX
  refine (hc w s g q₀ l L m a q (w181343.mono (by omega)) Q hQ w119461 J B X hBX).trans ?_
  obtain ⟨⟨⟨w441559, -⟩, -⟩, -⟩ := w181343.mono (show 2 ≤ c + 2 by omega)
  have hT := s.w487912
  have w404670 : 0 < s.T := by linarith
  have w307765 : (0 : ℝ) < Q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne Q)
  have w005963 : s.τ ≤ (s.T ^ 12)⁻¹ := by
    have h1 : s.e / s.T ≤ (s.T ^ 3)⁻¹ := by
      rw [div_le_iff₀ w404670]
      have h3 : s.T ^ 3 = s.T ^ 2 * s.T := by ring
      calc s.e ≤ (s.T ^ 2)⁻¹ := w441559
        _ = (s.T ^ 3)⁻¹ * s.T := by rw [h3, mul_inv, mul_assoc, inv_mul_cancel₀ w404670.ne', mul_one]
    calc s.τ ≤ (s.e / s.T) ^ 4 := s.w840497
      _ ≤ ((s.T ^ 3)⁻¹) ^ 4 := pow_le_pow_left₀ (div_nonneg s.w126749.le w404670.le) h1 4
      _ = (s.T ^ 12)⁻¹ := by rw [inv_pow, ← pow_mul]
  have w972157 : (q : ℝ) / Q ≤ (s.T ^ 10)⁻¹ := by
    rw [div_le_iff₀ w307765]
    have w957931 : 0 < s.T ^ 10 := by positivity
    calc (q : ℝ) = (s.T ^ 10)⁻¹ * (q * s.T ^ 10) := by
          rw [mul_comm (q : ℝ), ← mul_assoc, inv_mul_cancel₀ w957931.ne', one_mul]
      _ ≤ (s.T ^ 10)⁻¹ * Q := mul_le_mul_of_nonneg_left hQ (by positivity)
  have w146387 : (1 : ℝ) ≤ Q := by exact_mod_cast NeZero.one_le
  exact w355752.w494927 hT (by positivity) w972157 s.w282656.le w005963 (by positivity) le_rfl le_rfl
    (Real.log_nonneg w146387) (by linarith)

theorem w091379 (hS : w416668) (c₁ : ℕ) :
    ∃ c : ℕ, ∀ (w : w883580.w178017) (s : w816080) (g : w566519) (q₀ l L m : ℕ) (a : ℕ → ℝ → ℝ≥0) (q : ℕ) [NeZero q],
      w192698 c s g q₀ l L m a q →
      ∀ (Q : ℕ) [NeZero Q], (q : ℝ) * s.T ^ c ≤ Q → Real.log Q ≤ s.T / 2 →
      ∀ (J : w.w514595 s Q a) (B : w131897 → ZMod Q) (X : w131897 → ZMod q), w369767 (v908891 B X) →
        dist (J.Y (v156606 B (w136914 X)) ⊞₂ w851296 w.A.tow058570 B)
          (w831599 X (J.Y (v156606 B (w136914 X)) ⊞₂ w851296 w.A.tow058570 B) ⊞₂ w851296 w.A.tow058570 B) ≤ (s.T ^ c₁)⁻¹ := by
  obtain ⟨c, hc⟩ := w245020 hS (2 * c₁ + 2) (2 * c₁ + 2)
  refine ⟨c + 8 * c₁ + 10, ?_⟩
  intro w s g q₀ l L m a q _ w181343 Q _ hQ w119461 J B X hBX
  have hT := s.w487912
  have w404670 : 0 < s.T := by linarith
  have w857782 : (1 : ℝ) ≤ s.T := by linarith
  have w307765 : (0 : ℝ) < Q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne Q)
  have w871645 : (q : ℝ) * s.T ^ (8 * c₁ + 10) ≤ Q :=
    le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ w857782 (by omega)) (by positivity)) hQ
  have w586426 : (q : ℝ) * s.T ^ 10 ≤ Q :=
    le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ w857782 (by omega)) (by positivity)) hQ
  refine (hc w s g q₀ l L m a q (w181343.mono (by omega)) Q w586426 w119461 J B X hBX).trans ?_
  obtain ⟨⟨⟨heC, -⟩, -⟩, -⟩ := w181343.mono (show 8 * c₁ + 10 ≤ c + 8 * c₁ + 10 by omega)
  have hτ : s.τ ≤ (s.T ^ (8 * c₁ + 10))⁻¹ := by
    have he0 := s.w126749
    have h1 : s.e / s.T ≤ s.e := div_le_self he0.le w857782
    have he1 : s.e ≤ 1 := s.w174030.trans (by rw [div_le_one w404670]; exact w857782)
    have h2 : (s.e / s.T) ^ 4 ≤ s.e / s.T :=
      pow_le_of_le_one (by positivity) (h1.trans he1) (by norm_num)
    exact s.w840497.trans (h2.trans (h1.trans heC))
  have w972157 : (q : ℝ) / Q ≤ (s.T ^ (8 * c₁ + 10))⁻¹ := by
    rw [div_le_iff₀ w307765]
    have w022437 : 0 < s.T ^ (8 * c₁ + 10) := by positivity
    calc (q : ℝ) = (s.T ^ (8 * c₁ + 10))⁻¹ * (q * s.T ^ (8 * c₁ + 10)) := by
          rw [mul_comm (q : ℝ), ← mul_assoc, inv_mul_cancel₀ w022437.ne', one_mul]
      _ ≤ (s.T ^ (8 * c₁ + 10))⁻¹ * Q := mul_le_mul_of_nonneg_left w871645 (by positivity)
  have w146387 : (1 : ℝ) ≤ Q := by exact_mod_cast NeZero.one_le
  exact w355752.w225752 c₁ hT (by positivity) w972157 s.w282656.le hτ (by positivity) le_rfl le_rfl
    (Real.log_nonneg w146387) (by linarith)

end w920300.w614766
