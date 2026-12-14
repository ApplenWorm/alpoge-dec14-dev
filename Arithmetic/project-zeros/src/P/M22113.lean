module

public import P.M46973
public import P.M45220
public import P.M52460
public import P.M92972

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace w920300.v468098.v811615

open w883580 w357961 w357961.w080701 w903466 w920300.v477383 w920300.w502244

private theorem w221561 {n a : ℕ} (h : a < 2 ^ (n + 1)) : a / 2 < 2 ^ n := by
  rw [pow_succ] at h
  generalize 2 ^ n = N at h ⊢
  omega

private theorem w370801 {n a b : ℕ} (h : a < 2 ^ n) (hb : b ≤ 1) : 2 * a + b < 2 ^ (n + 1) := by
  rw [pow_succ]
  generalize 2 ^ n = N at h ⊢
  omega

private theorem w823258 {n : ℕ} (l : Fin (2 ^ (n + 1))) : l.val / 2 < 2 ^ n := w221561 l.isLt

private theorem w375758 {n : ℕ} (i : Fin (2 ^ n)) : 2 * i.val < 2 ^ (n + 1) := w370801 (b := 0) i.isLt (by norm_num)

private theorem w655387 {n : ℕ} (i : Fin (2 ^ n)) : 2 * i.val + 1 < 2 ^ (n + 1) := w370801 i.isLt le_rfl

private def w209140 (σ : Type) (n : ℕ) : σ × Fin (2 ^ (n + 1)) ≃ (σ × Fin (2 ^ n)) ⊕ (σ × Fin (2 ^ n)) where
  toFun x := if x.2.val % 2 = 0 then Sum.inl (x.1, ⟨x.2.val / 2, w823258 x.2⟩)
    else Sum.inr (x.1, ⟨x.2.val / 2, w823258 x.2⟩)
  invFun := Sum.elim (fun y => (y.1, ⟨2 * y.2.val, w375758 y.2⟩))
    (fun y => (y.1, ⟨2 * y.2.val + 1, w655387 y.2⟩))
  left_inv := by
    rintro ⟨a, l⟩
    by_cases hl : l.val % 2 = 0
    · simp only [hl, ite_true, Sum.elim_inl]
      exact Prod.ext rfl (Fin.ext (by simp only; omega))
    · simp only [hl, ite_false, Sum.elim_inr]
      exact Prod.ext rfl (Fin.ext (by simp only; omega))
  right_inv := by
    rintro (⟨a, i⟩ | ⟨a, i⟩)
    · have h1 : (2 * i.val) % 2 = 0 := by omega
      simp only [Sum.elim_inl, h1, ite_true]
      exact congrArg Sum.inl (Prod.ext rfl (Fin.ext (by simp only; omega)))
    · have h1 : ¬ (2 * i.val + 1) % 2 = 0 := by omega
      simp only [Sum.elim_inr, h1, ite_false]
      exact congrArg Sum.inr (Prod.ext rfl (Fin.ext (by simp only; omega)))

private def v971065 (σ : Type) : σ × Fin (2 ^ 0) ≃ σ where
  toFun := Prod.fst
  invFun x := (x, ⟨0, by norm_num⟩)
  left_inv := by
    rintro ⟨a, l⟩
    exact Prod.ext rfl (Fin.ext (by have := l.isLt; simp only [pow_zero] at this ⊢; omega))
  right_inv := fun _ => rfl

private theorem w476252 (a b : ℝ≥0) : 2 * min (min 1 (a - b)) (1 / 2) = min 1 (2 * a - 2 * b) := by
  rw [← NNReal.coe_inj]
  simp only [NNReal.coe_mul, NNReal.coe_min, NNReal.coe_sub_def, NNReal.coe_one, NNReal.coe_ofNat,
    NNReal.coe_div]
  simp only [min_def, max_def]
  split_ifs <;> linarith

private theorem w454083 (a b : ℝ≥0) : 2 * (min 1 (a - b) - 1 / 2) = min 1 (2 * a - (2 * b + 1)) := by
  rw [← NNReal.coe_inj]
  simp only [NNReal.coe_mul, NNReal.coe_min, NNReal.coe_sub_def, NNReal.coe_one, NNReal.coe_ofNat,
    NNReal.coe_div, NNReal.coe_add]
  simp only [min_def, max_def]
  split_ifs <;> linarith

private theorem w696479 {σ : Type} (P : σ → w189047) (n : ℕ) :
    (fun a => w394737 (w356284 n P) (w209140 σ n a)) = w356284 (n + 1) P := by
  funext x j k
  obtain ⟨x, l⟩ := x
  have hp : (2 : ℝ≥0) ^ (n + 1) * P x j k = 2 * ((2 : ℝ≥0) ^ n * P x j k) := by ring
  by_cases hl : l.val % 2 = 0
  · have e1 : l.val = 2 * (l.val / 2) := by omega
    have w667311 : ((l.val : ℕ) : ℝ≥0) = 2 * ((l.val / 2 : ℕ) : ℝ≥0) := by
      calc ((l.val : ℕ) : ℝ≥0) = ((2 * (l.val / 2) : ℕ) : ℝ≥0) := congrArg _ e1
        _ = 2 * ((l.val / 2 : ℕ) : ℝ≥0) := by push_cast; ring
    simp only [w209140, Equiv.coe_fn_mk, hl, ite_true, w394737, Sum.elim_inl, w773381, w391350, w356284]
    rw [hp, w667311]
    exact w476252 _ _
  · have e1 : l.val = 2 * (l.val / 2) + 1 := by omega
    have w667311 : ((l.val : ℕ) : ℝ≥0) = 2 * ((l.val / 2 : ℕ) : ℝ≥0) + 1 := by
      calc ((l.val : ℕ) : ℝ≥0) = ((2 * (l.val / 2) + 1 : ℕ) : ℝ≥0) := congrArg _ e1
        _ = 2 * ((l.val / 2 : ℕ) : ℝ≥0) + 1 := by push_cast; ring
    simp only [w209140, Equiv.coe_fn_mk, hl, ite_false, w394737, Sum.elim_inr, w773381, w161837, w356284]
    rw [hp, w667311]
    exact w454083 _ _

private theorem w320113 {σ : Type} {P : σ → w189047} {m : ℕ} {k₀ k₁ : ℤ} (hP : ∀ α, (P α).v364617 m k₀ k₁) :
    w356284 0 P = fun a => P (v971065 σ a) := by
  funext x j k
  obtain ⟨x, l⟩ := x
  have hl : (l : ℕ) = 0 := by have := l.isLt; simp only [pow_zero] at this; omega
  simp only [w356284, pow_zero, one_mul, hl, Nat.cast_zero, tsub_zero, v971065, Equiv.coe_fn_mk]
  exact min_eq_right ((hP x).2.1 j k)

private theorem w303803 {X B : ℝ} {n h₀ : ℕ} (hn : n ≤ h₀) (hB : 0 ≤ B) (h : 2 ^ h₀ * X ≤ B) :
    2 ^ n * X ≤ B := by
  rcases le_total 0 X with hX | hX
  · exact le_trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hn) hX) h
  · exact le_trans (mul_nonpos_of_nonneg_of_nonpos (by positivity) hX) hB

theorem w686462 : ∃ c : ℕ, ∀ {w : w883580.w178017} {sc : w816080} {h η : ℝ} {m : ℕ} {k₀ k₁ : ℤ} {lo U zc z : ℝ}
    {σ : Type} [Fintype σ] [DecidableEq σ] {P : σ → w189047} {D R o ε S S₁ w480636 : ℝ} (e j h₀ : ℕ),
    w648824.w841544 sc → sc.e ≤ (sc.T ^ c)⁻¹ → w332475 w sc h η m k₀ k₁ lo (U + 30 * Real.log sc.T) zc →
    (∀ α, (P α).v364617 m k₀ k₁) → zc ≤ Real.log ((2 ^ (e - 2 * j * h₀) : ℕ) : ℝ) → e * Real.log 2 ≤ z → 1 ≤ z →
    2 ^ (h₀ + 1) * (Fintype.card σ : ℝ) * z ≤ sc.T ^ (1 / 1000 : ℝ) → v477383.w142918 S S₁ w480636 →
    2 ^ (h₀ + 1) * (Fintype.card σ : ℝ) * z ≤ S₁ →
    2 ^ h₀ * (10 ^ 5 * (Real.sqrt (2 ^ h₀ * Fintype.card σ * z) * Real.log S₁ + 1)) ≤ S₁ →
    10 ^ 12 * (S₁ ^ 6 * Real.log S) ≤ S → 2 ^ h₀ * R ≤ S₁ / 16 →
    2 ^ h₀ * (D + 50 * S₁ ^ 6 * Real.log S) ≤ S / 10 ^ 11 →
    e * Real.log 2 + (30 * h₀ + 60) * Real.log sc.T ≤ U →
    lo + (c + 30) * Real.log sc.T ≤ U - 30 * h₀ * Real.log sc.T → zc ≤ lo → 1 ≤ Fintype.card σ → U + 30 * Real.log sc.T ≤ sc.T ^ (1 / 1000 : ℝ) →
    2 ^ h₀ * (R + 5000 * Real.sqrt (2 ^ h₀ * Fintype.card σ * z) * Real.log S₁ + w480636) ≤ S₁ / 8 → sc.T ^ 10 ≤ (2 : ℝ) ^ j → (2 : ℝ) ^ j ≤ 2 * sc.T ^ 10 →
    2 * j * h₀ ≤ e →
    ∀ s : v568754 w sc h η P (fun _ => 2 ^ e) D R o ε,
      ∃ s' : v568754 w sc h η (w356284 h₀ P) (fun _ => 2 ^ (e - 2 * j * h₀)) (2 ^ h₀ * (D + 50 * S₁ ^ 6 * Real.log S))
          (2 ^ h₀ * (R + 5000 * Real.sqrt (2 ^ h₀ * Fintype.card σ * z) * Real.log S₁ + w480636))
          (2 ^ h₀ * (o + 70 * w480636)) (2 ^ h₀ * (ε + 4 * o₁ sc)),
        ∀ δ : ℝ, w648824.w974681 sc (w858600 h η P) s.y lo U δ →
          w648824.w974681 sc (w858600 h η (w356284 h₀ P)) s'.y lo (U - 30 * h₀ * Real.log sc.T) (2 ^ h₀ * (δ + 4 * o₁ sc)) := by
  obtain ⟨c, hc⟩ := w806846
  refine ⟨c, ?_⟩
  intro w sc h η m k₀ k₁ lo U zc z σ w249129 w873795 P D R o ε S S₁ w480636 e j h₀ hT hce hSup w034648 w100591 w134867 w922698 w270907 w181890
    hS1 hsq hS w662659 hD w721042 hlo w275866 w617200 hUT w999325 hj1 hj2 w765171 s
  have w857782 : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num)) hT.1
  have w404670 : (0 : ℝ) ≤ sc.T := by linarith
  have w154330 : 0 ≤ Real.log sc.T := Real.log_nonneg w857782
  have w108443 : (10 : ℝ) ^ 9 ≤ S₁ := w181890.w890057
  have w444984 : (1 : ℝ) ≤ S₁ := le_trans (by norm_num) w108443
  have w521074 : (0 : ℝ) < S₁ := by linarith
  have hL : 0 ≤ Real.log S₁ := Real.log_nonneg w444984
  have w228254 : (100 : ℝ) ≤ S := w181890.w414919
  have w871604 : (0 : ℝ) < S := by linarith
  have w702144 : 0 ≤ Real.log S := Real.log_nonneg (by linarith)
  have hδr : 0 ≤ w480636 := le_trans (by positivity) w181890.w458423
  have ho₁ : 0 ≤ o₁ sc := by
    unfold o₁ w648824.v670591
    exact Real.rpow_nonneg w404670 _
  have hK : 0 ≤ 50 * S₁ ^ 6 * Real.log S := by positivity
  have w333658 : (0 : ℝ) ≤ z := by linarith
  have hcz : (0 : ℝ) ≤ (Fintype.card σ : ℝ) * z := mul_nonneg (Nat.cast_nonneg _) w333658
  have hA : ∀ n n' : ℕ, n ≤ n' → 5000 * Real.sqrt (2 ^ n * Fintype.card σ * z) * Real.log S₁ ≤
      5000 * Real.sqrt (2 ^ n' * Fintype.card σ * z) * Real.log S₁ := by
    intro n n' hnn
    have h1 : (2 : ℝ) ^ n * Fintype.card σ * z ≤ 2 ^ n' * Fintype.card σ * z := by
      rw [mul_assoc, mul_assoc]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hnn) hcz
    have h2 := Real.sqrt_le_sqrt h1
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2 (by norm_num)) hL
  have w671926 : ∀ n : ℕ, 0 ≤ 5000 * Real.sqrt (2 ^ n * Fintype.card σ * z) * Real.log S₁ := fun n => by
    positivity
  have key : ∀ n : ℕ, n ≤ h₀ → ∀ k : ℕ, k = e - 2 * j * n →
      ∃ s' : v568754 w sc h η (w356284 n P) (fun _ => 2 ^ k)
          (2 ^ n * D + (2 ^ n - 1) * (50 * S₁ ^ 6 * Real.log S))
          (2 ^ n * R + (2 ^ n - 1) * (5000 * Real.sqrt (2 ^ n * Fintype.card σ * z) * Real.log S₁ + w480636))
          (2 ^ n * o + (2 ^ n - 1) * (70 * w480636)) (2 ^ n * ε + (2 ^ n - 1) * (4 * o₁ sc)),
        ∀ δ : ℝ, w648824.w974681 sc (w858600 h η P) s.y lo U δ →
          w648824.w974681 sc (w858600 h η (w356284 n P)) s'.y lo (U - 30 * n * Real.log sc.T)
            (2 ^ n * δ + (2 ^ n - 1) * (4 * o₁ sc)) := by
    intro n
    induction n with
    | zero =>
      intro _ k hk
      obtain rfl : k = e := by simpa using hk
      rw [w320113 w034648]
      obtain ⟨s₁, hs₁⟩ := w920300.v468098.w784141.w166959 (v971065 σ) s
      obtain ⟨s₂, hs₂⟩ := v568754.mono (D' := 2 ^ 0 * D + (2 ^ 0 - 1) * (50 * S₁ ^ 6 * Real.log S))
        (R' := 2 ^ 0 * R + (2 ^ 0 - 1) * (5000 * Real.sqrt (2 ^ 0 * Fintype.card σ * z) * Real.log S₁ + w480636))
        (o' := 2 ^ 0 * o + (2 ^ 0 - 1) * (70 * w480636)) (ε' := 2 ^ 0 * ε + (2 ^ 0 - 1) * (4 * o₁ sc))
        (by simp) (by simp) (by simp) (by simp) s₁
      refine ⟨s₂, fun δ hδ => ?_⟩
      rw [hs₂]
      exact w004620 (by simp) (by simp) (hs₁ lo U δ hδ)
    | succ n ih =>
      intro hn k hk
      have hn' : n ≤ h₀ := Nat.le_of_succ_le hn
      obtain ⟨w669737, hsn⟩ := ih hn' (e - 2 * j * n) rfl
      obtain rfl : k = e - 2 * j * n - 2 * j := by rw [hk, Nat.sub_sub, mul_add, mul_one]
      have hmul : 2 * j * n + 2 * j ≤ e := by
        have := (Nat.mul_le_mul_left (2 * j) hn).trans w765171
        rwa [mul_add, mul_one] at this
      have hpn : (2 : ℝ) ^ n ≤ 2 ^ h₀ := pow_le_pow_right₀ (by norm_num) hn'
      have w778847 : (1 : ℝ) ≤ 2 ^ n := one_le_pow₀ (by norm_num)
      have w499031 : (1 : ℝ) ≤ 2 ^ h₀ := one_le_pow₀ (by norm_num)
      have w226167 : ((n + 1 : ℕ) : ℝ) ≤ h₀ := by exact_mod_cast hn
      have hcard : ((Fintype.card (σ × Fin (2 ^ n)) : ℕ) : ℝ) = 2 ^ n * Fintype.card σ := by
        rw [Fintype.card_prod, Fintype.card_fin]; push_cast; ring
      have w998374 : 0 ≤ 30 * (n : ℝ) * Real.log sc.T := by positivity
      have w913680 : w332475 w sc h η m k₀ k₁ lo (U - 30 * n * Real.log sc.T + 30 * Real.log sc.T) zc :=
        w332475.mono (by linarith) hSup
      have w827055 : zc ≤ Real.log ((2 ^ (e - 2 * j * n - 2 * j) : ℕ) : ℝ) := by
        refine w100591.trans (Real.log_le_log (by positivity) ?_)
        have hle : e - 2 * j * h₀ ≤ e - 2 * j * n - 2 * j := by
          rw [Nat.sub_sub]
          exact Nat.sub_le_sub_left (by have := Nat.mul_le_mul_left (2 * j) hn; rwa [mul_add, mul_one] at this) e
        exact_mod_cast Nat.pow_le_pow_right (by norm_num) hle
      have w660486 : ((e - 2 * j * n : ℕ) : ℝ) * Real.log 2 ≤ z :=
        le_trans (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.sub_le e _)
          (Real.log_nonneg (by norm_num))) w134867
      have w978033 : (2 : ℝ) ^ n * ((Fintype.card σ : ℝ) * z) ≤ 2 ^ h₀ * ((Fintype.card σ : ℝ) * z) :=
        mul_le_mul_of_nonneg_right hpn hcz
      have w893753 : 2 * ((Fintype.card (σ × Fin (2 ^ n)) : ℕ) : ℝ) * z ≤ sc.T ^ (1 / 1000 : ℝ) := by
        rw [hcard]
        rw [pow_succ] at w270907
        linarith
      have w994390 : 2 * ((Fintype.card (σ × Fin (2 ^ n)) : ℕ) : ℝ) * z ≤ S₁ := by
        rw [hcard]
        rw [pow_succ] at hS1
        linarith
      have w893184 : 10 ^ 5 * Real.sqrt (((Fintype.card (σ × Fin (2 ^ n)) : ℕ) : ℝ) * z) * Real.log S₁ ≤ S₁ := by
        rw [hcard]
        have h1 := hA n h₀ hn'
        have h2 : 0 ≤ 10 ^ 5 * (Real.sqrt (2 ^ h₀ * Fintype.card σ * z) * Real.log S₁ + 1) := by positivity
        have h3 := mul_le_mul_of_nonneg_right w499031 h2
        linarith
      have w201026 : 2 ^ n * R + (2 ^ n - 1) * (5000 * Real.sqrt (2 ^ n * Fintype.card σ * z) * Real.log S₁ + w480636)
          ≤ S₁ / 8 := by
        have h1 := hA n h₀ hn'
        have h2 := w671926 n
        have h3 : 2 ^ n * (R + 5000 * Real.sqrt (2 ^ h₀ * Fintype.card σ * z) * Real.log S₁ + w480636) ≤ S₁ / 8 :=
          w303803 hn' (by positivity) w999325
        have h4 : (2 ^ n - 1) * (5000 * Real.sqrt (2 ^ n * Fintype.card σ * z) * Real.log S₁ + w480636) ≤
            2 ^ n * (5000 * Real.sqrt (2 ^ h₀ * Fintype.card σ * z) * Real.log S₁ + w480636) := by
          have := mul_le_mul_of_nonneg_left (add_le_add_right h1 w480636) (by positivity : (0 : ℝ) ≤ 2 ^ n)
          linarith
        linarith
      have w547519 : 2 ^ n * D + (2 ^ n - 1) * (50 * S₁ ^ 6 * Real.log S) ≤ S / 10 ^ 11 := by
        have h3 : 2 ^ n * (D + 50 * S₁ ^ 6 * Real.log S) ≤ S / 10 ^ 11 := w303803 hn' (by positivity) hD
        linarith
      have w456738 : ((e - 2 * j * n : ℕ) : ℝ) * Real.log 2 + 60 * Real.log sc.T ≤
          U - 30 * n * Real.log sc.T := by
        have h1 : ((e - 2 * j * n : ℕ) : ℝ) ≤ e := by exact_mod_cast Nat.sub_le e _
        have h2 := mul_le_mul_of_nonneg_right h1 (Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2))
        have h3 : (n : ℝ) ≤ h₀ := by exact_mod_cast hn'
        have h4 := mul_le_mul_of_nonneg_right h3 w154330
        linarith
      have w577142 : lo + (c + 30) * Real.log sc.T ≤ U - 30 * n * Real.log sc.T - 30 * Real.log sc.T := by
        have h4 := mul_le_mul_of_nonneg_right w226167 w154330
        push_cast at h4
        linarith
      have w272562 : U - 30 * n * Real.log sc.T + 30 * Real.log sc.T ≤ sc.T ^ (1 / 1000 : ℝ) := by linarith
      have w219160 : 2 * j ≤ e - 2 * j * n := Nat.le_sub_of_add_le (by rw [add_comm]; exact hmul)
      have w203449 : 1 ≤ Fintype.card (σ × Fin (2 ^ n)) := by
        rw [Fintype.card_prod, Fintype.card_fin]; exact Nat.mul_pos w617200 (Nat.two_pow_pos _)
      obtain ⟨s₁, -, hs₁⟩ := hc (U := U - 30 * n * Real.log sc.T) (e - 2 * j * n) j hT hce w913680
        (w538324 n w034648) w827055 w660486 w922698 w893753 w181890 w994390 w893184 hS w201026 w547519 w456738 w577142 w275866 w203449 w272562 hj1 hj2 w219160 w669737
      obtain ⟨s₂, hs₂⟩ := w920300.v468098.w784141.w166959 (w209140 σ n) s₁
      rw [← w696479 P n]
      have w551013 : 2 * (2 ^ n * R + (2 ^ n - 1) * (5000 * Real.sqrt (2 ^ n * Fintype.card σ * z) * Real.log S₁ + w480636))
          + 5000 * Real.sqrt (((Fintype.card (σ × Fin (2 ^ n)) : ℕ) : ℝ) * z) * Real.log S₁ + w480636 ≤
          2 ^ (n + 1) * R + (2 ^ (n + 1) - 1) *
            (5000 * Real.sqrt (2 ^ (n + 1) * Fintype.card σ * z) * Real.log S₁ + w480636) := by
        rw [hcard]
        have h1 := hA n (n + 1) (Nat.le_succ n)
        have h2 : (0 : ℝ) ≤ 2 ^ (n + 1) - 1 := by rw [pow_succ]; linarith
        have h3 := mul_le_mul_of_nonneg_left (add_le_add_right h1 w480636) h2
        rw [pow_succ] at h3 ⊢
        linarith
      obtain ⟨s₃, hs₃⟩ := v568754.mono (D' := 2 ^ (n + 1) * D + (2 ^ (n + 1) - 1) * (50 * S₁ ^ 6 * Real.log S))
        (o' := 2 ^ (n + 1) * o + (2 ^ (n + 1) - 1) * (70 * w480636))
        (ε' := 2 ^ (n + 1) * ε + (2 ^ (n + 1) - 1) * (4 * o₁ sc))
        (le_of_eq (by rw [pow_succ]; ring)) w551013 (le_of_eq (by rw [pow_succ]; ring))
        (le_of_eq (by rw [pow_succ]; ring)) s₂
      refine ⟨s₃, fun δ hδ => ?_⟩
      rw [hs₃]
      exact w004620 (le_of_eq (by push_cast; ring)) (le_of_eq (by rw [pow_succ]; ring))
        (hs₂ lo _ _ (hs₁ _ (hsn δ hδ)))
  obtain ⟨sf, w827350⟩ := key h₀ le_rfl (e - 2 * j * h₀) rfl
  have w499031 : (1 : ℝ) ≤ 2 ^ h₀ := one_le_pow₀ (by norm_num)
  obtain ⟨sg, hsg⟩ := v568754.mono
    (D' := 2 ^ h₀ * (D + 50 * S₁ ^ 6 * Real.log S))
    (R' := 2 ^ h₀ * (R + 5000 * Real.sqrt (2 ^ h₀ * Fintype.card σ * z) * Real.log S₁ + w480636))
    (o' := 2 ^ h₀ * (o + 70 * w480636)) (ε' := 2 ^ h₀ * (ε + 4 * o₁ sc))
    (by linarith) (by linarith [w671926 h₀]) (by linarith) (by linarith) sf
  refine ⟨sg, fun δ hδ => ?_⟩
  rw [hsg]
  exact w004620 le_rfl (by linarith) (w827350 δ hδ)

end w920300.v468098.v811615
