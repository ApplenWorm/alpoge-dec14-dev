module
public import P.M03453
public import P.M97304
public import P.M45275
public import P.M58125

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace w920300.w280223

open w883580 w357961 w357961.w080701 w903466 w920300.v477383 w920300.w047857 w920300.v468098
open w357961.w080701.w063112

private theorem w206424 {X : Type} [MetricSpace X] [w903466 X] [v767560 X] {ι : Type}
    (s : Finset ι) (u v : ι → X) : dist (w381257 s u) (w381257 s v) ≤ ∑ i ∈ s, dist (u i) (v i) := by
  unfold w381257
  rw [← Finset.sum_map_toList]
  induction s.toList with
  | nil => simp
  | cons i l ih =>
    simp only [List.map_cons, List.foldr_cons, List.sum_cons]
    exact (w933315 _ _ _ _).trans (add_le_add le_rfl ih)

private theorem w806817 {w : w883580.w178017} {σ : Type} [Fintype σ] [DecidableEq σ] {Γ : σ → Type}
    [∀ α, Fintype (Γ α)] {S δ : ℝ} (hS : 100 ≤ S) (w386953 : 1 / S ≤ δ) (hδ₁ : δ ≤ 1) (ω : v052466)
    (hΛ : S ^ 70 ≤ ω.Λ) (hN : (Fintype.card σ : ℝ) ≤ S) {F : ∀ α, w889322 w (Γ α)} {R D o : ℝ}
    (hRS : R ≤ S) (w868476 : D ≤ S) (h : ∀ α, v542217 (F α) R D o) :
    v542217 (w889322.v361912 F) (Fintype.card σ * R + δ)
      (Fintype.card σ * D + 2 * 10 ^ 5 * Fintype.card σ * (Fintype.card σ * R + 1) * Real.log S)
      (Fintype.card σ * o + δ) := by
  intro X hX
  have w598021 : ∀ α, w369767 fun o => X o α := fun α =>
    ((w834876 (E := fun α o => X o α)).1 hX).1 α
  have h' : ∀ α, ∃ v, IsRat w.d v R D ∧ dist v ((F α).Y fun o => X o α) ≤ o := fun α => h α _ (w598021 α)
  choose u hu hdu using h'
  obtain ⟨v, w573381, w672845, -⟩ := w529899 w.w727006 ω hS w386953 hδ₁ Finset.univ
    (by rw [Finset.card_univ]; exact hN) (u := u) (R := fun _ => R) (B := fun _ => D)
    (fun i _ => hu i) (fun _ _ => hRS) (fun _ _ => w868476) hΛ
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at w573381 w672845
  refine ⟨v, w573381, ?_⟩
  have hsum : dist (w381257 Finset.univ u) (w381257 Finset.univ fun α => (F α).Y fun o => X o α) ≤
      Fintype.card σ * o := by
    refine (w206424 _ _ _).trans ?_
    calc ∑ α, dist (u α) ((F α).Y fun o => X o α) ≤ ∑ _α : σ, o := Finset.sum_le_sum fun α _ => hdu α
      _ = Fintype.card σ * o := by simp
  have w631905 := dist_triangle v (w381257 Finset.univ u) (w381257 Finset.univ fun α => (F α).Y fun o => X o α)
  show dist v (w381257 Finset.univ fun α => (F α).Y fun o => X o α) ≤ Fintype.card σ * o + δ
  linarith

private theorem w089672 {T G m ρ a p : ℝ} (hT : 10 ^ 6 ≤ T) (hG : T ^ 3 ≤ G) (hm0 : 0 ≤ m)
    (hm : m ≤ T ^ (1 / 1000 : ℝ)) (w653026 : 1 ≤ ρ) (hρ : ρ ≤ 2 * T) (ha0 : 0 ≤ a) (hp0 : 0 ≤ p)
    (hap : a + p ≤ 2 * T) :
    ρ ≤ G ^ 2 ∧ m * G + (G ^ 2)⁻¹ ≤ G ^ 2 ∧
    m * G + 2 * 10 ^ 5 * m * (m * G + 1) * Real.log (G ^ 16) ≤ G ^ 16 / 10 ^ 9 ∧
    a + p ≤ G ^ 2 ∧ T ≤ G ^ 2 ∧
    ρ * (m * G + (G ^ 2)⁻¹) + (G ^ 2)⁻¹ + 20 * (a + p + 1) * T * (1 + Real.log (T / (G ^ 2)⁻¹)) + a + 2 ≤
      G ^ 2 / 4 ∧
    ρ * (m * G + 2 * 10 ^ 5 * m * (m * G + 1) * Real.log (G ^ 16)) + (G ^ 2) ^ 6 * Real.log (G ^ 16) +
      (a + 2) * (G ^ 2) ^ 6 * Real.log (G ^ 16) ≤ G ^ 16 / 10 ^ 9 ∧
    ρ⁻¹ ≤ G ^ 2 ∧
    ρ⁻¹ * (ρ * (m * G + (G ^ 2)⁻¹) + (G ^ 2)⁻¹ + 20 * (a + p + 1) * T * (1 + Real.log (T / (G ^ 2)⁻¹)) + a + 2) +
      (G ^ 2)⁻¹ ≤ G ^ 2 ∧
    ρ⁻¹ * (ρ * (m * (1 / T) + (G ^ 2)⁻¹) + (G ^ 2)⁻¹ + (2 * (a + p) + a + 3) * (G ^ 2)⁻¹) + (G ^ 2)⁻¹ ≤
      T ^ (-((1 / 3 : ℝ) ^ 6)) := by
  have w857782 : (1 : ℝ) ≤ T := by linarith
  have w404670 : (0 : ℝ) < T := by linarith
  have w944431 : T ≤ T ^ 2 := le_self_pow₀ w857782 (by norm_num)
  have w802989 : T ^ 3 = T * T ^ 2 := by ring
  have w850987 : 1000 * T ^ 2 ≤ G :=
    calc 1000 * T ^ 2 ≤ T * T ^ 2 := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = T ^ 3 := by ring
      _ ≤ G := hG
  have w743664 : T ≤ G := by linarith [pow_two_nonneg T]
  have w999533 : 2 * T ≤ G := by linarith [pow_two_nonneg T]
  have w417284 : (1 : ℝ) ≤ G := by linarith
  have w736210 : (0 : ℝ) < G := by linarith
  have w633919 : G ≤ G ^ 2 := le_self_pow₀ w417284 (by norm_num)
  have w045047 : (0 : ℝ) < G ^ 2 := by positivity
  have w522544 : (0 : ℝ) < (G ^ 2)⁻¹ := by positivity
  have w037486 : (G ^ 2)⁻¹ * G ^ 2 = 1 := inv_mul_cancel₀ w045047.ne'
  have w447426 : (1 : ℝ) ≤ G ^ 2 := one_le_pow₀ w417284
  have hδ1 : (G ^ 2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ w447426
  have w834989 : G ^ 2 = G * G := by ring
  have w459353 : m ≤ T := hm.trans (by
    calc T ^ (1 / 1000 : ℝ) ≤ T ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le w857782 (by norm_num)
      _ = T := Real.rpow_one _)
  have w817782 : Real.log G ≤ G := (Real.log_le_sub_one_of_pos w736210).trans (by linarith)
  have w154330 : Real.log T ≤ T := (Real.log_le_sub_one_of_pos w404670).trans (by linarith)
  have w473723 : Real.log (G ^ 16) ≤ 16 * G := by rw [Real.log_pow]; push_cast; linarith
  have w002150 : 0 ≤ Real.log (G ^ 16) := Real.log_nonneg (one_le_pow₀ w417284)
  have w945605 : Real.log (T / (G ^ 2)⁻¹) ≤ 3 * G := by
    rw [div_inv_eq_mul, Real.log_mul w404670.ne' w045047.ne', Real.log_pow]; push_cast; linarith
  have w978779 : 0 ≤ Real.log (T / (G ^ 2)⁻¹) :=
    Real.log_nonneg (by rw [div_inv_eq_mul]; nlinarith)
  have w763151 : m * G ≤ T * G := mul_le_mul_of_nonneg_right w459353 w736210.le
  have w016378 : 0 ≤ T * G := by positivity
  have hD1 : m * G + 2 * 10 ^ 5 * m * (m * G + 1) * Real.log (G ^ 16) ≤ 7 * 10 ^ 6 * (T ^ 2 * G ^ 2) := by
    have e1 : (1 : ℝ) ≤ T * G := one_le_mul_of_one_le_of_one_le w857782 w417284
    have e2 : m * G + 1 ≤ 2 * (T * G) := by linarith
    have w694113 : 2 * 10 ^ 5 * m * (m * G + 1) * Real.log (G ^ 16) ≤ 2 * 10 ^ 5 * T * (2 * (T * G)) * (16 * G) := by
      have : 0 ≤ m * G + 1 := by positivity
      gcongr
    have w033666 : T * G ≤ T ^ 2 * G ^ 2 := mul_le_mul w944431 w633919 w736210.le (by positivity)
    have w574061 : 2 * 10 ^ 5 * T * (2 * (T * G)) * (16 * G) = 6400000 * (T ^ 2 * G ^ 2) := by ring
    linarith
  have w316677 : 0 ≤ m * G + 2 * 10 ^ 5 * m * (m * G + 1) * Real.log (G ^ 16) := by positivity
  have w529805 : T ^ 2 * G ^ 2 ≤ G ^ 4 := by
    have : T ^ 2 ≤ G ^ 2 := pow_le_pow_left₀ w404670.le w743664 2
    calc T ^ 2 * G ^ 2 ≤ G ^ 2 * G ^ 2 := mul_le_mul_of_nonneg_right this (by positivity)
      _ = G ^ 4 := by ring
  have w394784 : G ^ 4 ≤ G ^ 14 := pow_le_pow_right₀ w417284 (by norm_num)
  have w633365 : (10 : ℝ) ^ 18 ≤ G ^ 2 := by
    have w911673 : ((10 : ℝ) ^ 6) ^ 3 ≤ T ^ 3 := pow_le_pow_left₀ (by norm_num) hT 3
    have : (10 : ℝ) ^ 18 ≤ G := by norm_num at w911673 ⊢; linarith
    linarith
  have w594416 : (G ^ 2) ^ 6 * Real.log (G ^ 16) ≤ 16 * G ^ 13 := by
    have : (G ^ 2) ^ 6 * Real.log (G ^ 16) ≤ (G ^ 2) ^ 6 * (16 * G) :=
      mul_le_mul_of_nonneg_left w473723 (by positivity)
    calc (G ^ 2) ^ 6 * Real.log (G ^ 16) ≤ (G ^ 2) ^ 6 * (16 * G) := this
      _ = 16 * G ^ 13 := by ring
  have w800085 : G ^ 13 ≤ G ^ 14 := pow_le_pow_right₀ w417284 (by norm_num)
  have w560478 : 10 ^ 9 * (10 ^ 8 * G ^ 14) ≤ G ^ 16 := by
    have e : G ^ 16 = 10 ^ 18 * G ^ 14 + (G ^ 2 - 10 ^ 18) * G ^ 14 := by ring
    have : (0 : ℝ) ≤ (G ^ 2 - 10 ^ 18) * G ^ 14 := mul_nonneg (by linarith) (by positivity)
    nlinarith
  have w870891 : ρ * (m * G + (G ^ 2)⁻¹) + (G ^ 2)⁻¹ + 20 * (a + p + 1) * T * (1 + Real.log (T / (G ^ 2)⁻¹)) + a + 2 ≤
      250 * (T ^ 2 * G) := by
    have f1 : ρ * (m * G + (G ^ 2)⁻¹) ≤ 2 * T * (T * G + 1) :=
      mul_le_mul hρ (by linarith) (by positivity) (by linarith)
    have f2 : 20 * (a + p + 1) * T * (1 + Real.log (T / (G ^ 2)⁻¹)) ≤ 20 * (3 * T) * T * (4 * G) := by
      gcongr
      · linarith
      · linarith
    have w207706 : T ≤ T ^ 2 * G := le_trans w944431 (le_mul_of_one_le_right (by positivity) w417284)
    have w611070 : 2 * T * (T * G + 1) = 2 * (T ^ 2 * G) + 2 * T := by ring
    have w189500 : 20 * (3 * T) * T * (4 * G) = 240 * (T ^ 2 * G) := by ring
    linarith
  have w121251 : 250 * (T ^ 2 * G) ≤ G ^ 2 / 4 := by
    have : 1000 * T ^ 2 * G ≤ G * G := mul_le_mul_of_nonneg_right w850987 w736210.le
    have e : 250 * (T ^ 2 * G) = (1000 * T ^ 2 * G) / 4 := by ring
    rw [e, w834989]
    linarith
  have w094685 : 2 * T * G ≤ G * G := mul_le_mul_of_nonneg_right w999533 w736210.le
  have w290127 : 0 ≤ ρ * (m * G + (G ^ 2)⁻¹) + (G ^ 2)⁻¹ + 20 * (a + p + 1) * T * (1 + Real.log (T / (G ^ 2)⁻¹)) +
      a + 2 := by positivity
  have w286652 : ρ⁻¹ * (ρ * (m * G + (G ^ 2)⁻¹) + (G ^ 2)⁻¹ + 20 * (a + p + 1) * T * (1 + Real.log (T / (G ^ 2)⁻¹)) +
      a + 2) ≤ ρ * (m * G + (G ^ 2)⁻¹) + (G ^ 2)⁻¹ + 20 * (a + p + 1) * T * (1 + Real.log (T / (G ^ 2)⁻¹)) + a + 2 :=
    mul_le_of_le_one_left w290127 (inv_le_one_of_one_le₀ w653026)
  refine ⟨by linarith, by linarith, ?_, by linarith, by linarith, w870891.trans w121251, ?_, ?_, by linarith, ?_⟩
  · rw [le_div_iff₀ (by norm_num)]
    linarith
  · have g1 : ρ * (m * G + 2 * 10 ^ 5 * m * (m * G + 1) * Real.log (G ^ 16)) ≤ (2 * T) * (7 * 10 ^ 6 * G ^ 4) :=
      mul_le_mul hρ (hD1.trans (by linarith)) w316677 (by linarith)
    have g2 : (a + 2) * (G ^ 2) ^ 6 * Real.log (G ^ 16) ≤ (2 * T + 2) * (16 * G ^ 13) := by
      rw [mul_assoc]
      exact mul_le_mul (by linarith) w594416 (by positivity) (by linarith)
    have w731638 : T * G ^ 4 ≤ G ^ 14 := by
      have e : G ^ 5 ≤ G ^ 14 := pow_le_pow_right₀ w417284 (by norm_num)
      have e' : T * G ^ 4 ≤ G * G ^ 4 := mul_le_mul_of_nonneg_right w743664 (by positivity)
      have e'' : G * G ^ 4 = G ^ 5 := by ring
      linarith
    have w120277 : (2 * T) * (7 * 10 ^ 6 * G ^ 4) = 14000000 * (T * G ^ 4) := by ring
    have w393090 : (2 * T + 2) * (16 * G ^ 13) = 32 * (T * G ^ 13) + 32 * G ^ 13 := by ring
    have w969539 : T * G ^ 13 ≤ G ^ 14 := by
      have : G ^ 14 = G * G ^ 13 := by ring
      rw [this]; exact mul_le_mul_of_nonneg_right w743664 (by positivity)
    rw [le_div_iff₀ (by norm_num)]
    linarith
  · exact (inv_le_one_of_one_le₀ w653026).trans w447426
  ·
    have w401770 : (0 : ℝ) < ρ := by linarith
    have hY : 0 ≤ (G ^ 2)⁻¹ + (2 * (a + p) + a + 3) * (G ^ 2)⁻¹ := by positivity
    have w456038 : ρ⁻¹ * (ρ * (m * (1 / T) + (G ^ 2)⁻¹) + (G ^ 2)⁻¹ + (2 * (a + p) + a + 3) * (G ^ 2)⁻¹) =
        m * (1 / T) + (G ^ 2)⁻¹ + ρ⁻¹ * ((G ^ 2)⁻¹ + (2 * (a + p) + a + 3) * (G ^ 2)⁻¹) := by
      field_simp
      ring
    have w475049 : ρ⁻¹ * ((G ^ 2)⁻¹ + (2 * (a + p) + a + 3) * (G ^ 2)⁻¹) ≤
        (G ^ 2)⁻¹ + (2 * (a + p) + a + 3) * (G ^ 2)⁻¹ :=
      mul_le_of_le_one_left hY (inv_le_one_of_one_le₀ w653026)
    have w303567 : (2 * (a + p) + a + 3) * (G ^ 2)⁻¹ ≤ (6 * T + 3) * (G ^ 2)⁻¹ :=
      mul_le_mul_of_nonneg_right (by linarith) w522544.le
    have w824431 : (12 * T) * (G ^ 2)⁻¹ ≤ 1 / T := by
      rw [le_div_iff₀ w404670]
      have : 12 * T * T ≤ G ^ 2 := by linarith [pow_two T, w944431]
      calc 12 * T * (G ^ 2)⁻¹ * T = (12 * T * T) * (G ^ 2)⁻¹ := by ring
        _ ≤ G ^ 2 * (G ^ 2)⁻¹ := mul_le_mul_of_nonneg_right this w522544.le
        _ = 1 := by rw [mul_comm]; exact w037486
    have w353047 : ρ⁻¹ * (ρ * (m * (1 / T) + (G ^ 2)⁻¹) + (G ^ 2)⁻¹ + (2 * (a + p) + a + 3) * (G ^ 2)⁻¹) + (G ^ 2)⁻¹ ≤
        (m + 1) / T := by
      rw [w456038]
      have : m * (1 / T) + 1 / T = (m + 1) / T := by ring
      have w903400 : (G ^ 2)⁻¹ ≤ T * (G ^ 2)⁻¹ := le_mul_of_one_le_left w522544.le w857782
      have w727708 : (6 * T + 3) * (G ^ 2)⁻¹ = 6 * (T * (G ^ 2)⁻¹) + 3 * (G ^ 2)⁻¹ := by ring
      have w586233 : (12 * T) * (G ^ 2)⁻¹ = 12 * (T * (G ^ 2)⁻¹) := by ring
      linarith
    refine w353047.trans ?_
    have hx : (1 / 2 : ℝ) + 1 / 1000 ≤ 1 - (1 / 3 : ℝ) ^ 6 := by norm_num
    have w318454 : T ^ ((1 / 2 : ℝ) + 1 / 1000) ≤ T ^ (1 - (1 / 3 : ℝ) ^ 6) :=
      Real.rpow_le_rpow_of_exponent_le w857782 hx
    rw [Real.rpow_add w404670] at w318454
    have hsq : (2 : ℝ) ≤ T ^ (1 / 2 : ℝ) := by
      rw [← Real.sqrt_eq_rpow]
      exact (Real.le_sqrt' (by norm_num)).2 (by linarith)
    have w400513 : (1 : ℝ) ≤ T ^ (1 / 1000 : ℝ) := Real.one_le_rpow w857782 (by norm_num)
    have w869344 : 2 * T ^ (1 / 1000 : ℝ) ≤ T ^ (1 / 2 : ℝ) * T ^ (1 / 1000 : ℝ) :=
      mul_le_mul_of_nonneg_right hsq (by linarith)
    have hm1 : m + 1 ≤ T ^ (1 - (1 / 3 : ℝ) ^ 6) := by linarith
    rw [show -((1 / 3 : ℝ) ^ 6) = (1 - (1 / 3 : ℝ) ^ 6) - 1 by ring, Real.rpow_sub w404670, Real.rpow_one]
    exact div_le_div_of_nonneg_right hm1 w404670.le

theorem w440294 : ∃ c : ℕ, ∀ {w : w883580.w178017} {sc : w816080} {Φ : Type} [Fintype Φ] [DecidableEq Φ] {h η β : ℝ} {r : ℕ}
    {k₀ : ℤ} {Θ z lo U w683295 US zc δ δ₁ o e Λ : ℝ} {Q Q' : ℕ} [NeZero Q] [NeZero Q'] {st : w386538 Φ β r → ℕ → ℝ → ℝ≥0},
    v037641 h η β r k₀ → w111917 c Θ w sc h η β r Φ k₀ z lo U w683295 US zc δ δ₁ o e Λ → Real.log Q ≤ sc.T →
    ∀ ζ : ∀ x : w386538 Φ β r, w551197 w sc Q (st x), (∀ x, w648824.w464626 (ζ x)) → ∀ i : Fin 3,
    w790130 (w803705 (β := β) (some (w592841 i)) Q' (w889322.v361912 fun x => (ζ x).tow889322)) (sc.G ^ 2) (w648824.v670591 sc 6) := by
  refine ⟨3000, ?_⟩
  intro w sc Φ _ _ h η β r k₀ Θ z lo U w683295 US zc δ δ₁ o e Λ Q Q' _ _ st w821411 w907243 hQ ζ hζ i
  have env := w907243.env
  have w879478 : (100 : ℝ) ≤ sc.T := sc.w487912
  have w857782 : (1 : ℝ) ≤ sc.T := by linarith
  have w404670 : (0 : ℝ) < sc.T := by linarith
  set G := sc.G with w281082
  set T := sc.T with w954161
  have w240912 : (10 : ℝ) ^ 6 ≤ T := le_trans (pow_le_pow_right₀ (by norm_num) (by norm_num)) env.w350050.1
  have w420040 : (1 : ℝ) ≤ h := le_trans (one_le_pow₀ w857782) env.w935568
  have w743664 : T ^ 3 ≤ G :=
    calc T ^ 3 ≤ T ^ 3000 := pow_le_pow_right₀ w857782 (by norm_num)
      _ ≤ (h * T) ^ 3000 := pow_le_pow_left₀ w404670.le (le_mul_of_one_le_left w404670.le w420040) _
      _ ≤ G := env.w919198
  have w417284 : (1 : ℝ) ≤ G := le_trans (one_le_pow₀ w857782) w743664
  have w736210 : (0 : ℝ) < G := by linarith
  have w473959 : (10 : ℝ) ^ 18 ≤ G := by
    have w911673 : ((10 : ℝ) ^ 6) ^ 3 ≤ T ^ 3 := pow_le_pow_left₀ (by norm_num) w240912 3
    norm_num at w911673 ⊢
    linarith
  have w646187 : G ^ 3000 ≤ sc.ω.Λ := env.w694232
  have w459353 : (Fintype.card (w386538 Φ β r) : ℝ) ≤ T ^ (1 / 1000 : ℝ) := env.w219237
  have hm0 : (0 : ℝ) ≤ Fintype.card (w386538 Φ β r) := Nat.cast_nonneg _
  have w910656 : T ^ (1 / 1000 : ℝ) ≤ T := by
    calc T ^ (1 / 1000 : ℝ) ≤ T ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le w857782 (by norm_num)
      _ = T := Real.rpow_one _
  have w814361 := w821411.w751549
  have w054397 := w821411.w496059
  have w758833 : (20 : ℝ) ≤ Θ := by
    have : (20 : ℝ) ≤ 1 / β := by rw [le_div_iff₀ w814361]; linarith
    linarith [w907243.w146718]
  have w671688 : Θ ≤ T := by
    have h1 : Θ ≤ Θ ^ 3000 := le_self_pow₀ (by linarith) (by norm_num)
    linarith [env.w412723]
  have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast w821411.w879364
  have w492960 : 2 * (r : ℝ) ≤ w021946 β r := by
    have h1 : 60 * (r : ℝ) / β ≤ (w021946 β r : ℝ) := by unfold w021946; exact Nat.le_ceil _
    have h2 : 60 * (r : ℝ) ≤ 60 * (r : ℝ) / β := by
      rw [le_div_iff₀ w814361]; nlinarith
    linarith
  have w544917 : (w021946 β r : ℝ) ≤ T := le_trans w907243.w776342 w671688
  have w770969 : ((w288658 β r : ℝ≥0) : ℝ) = (w021946 β r : ℝ) + 2 * r := by simp [w288658]
  have hpc : (((2 * r : ℝ≥0)) : ℝ) = 2 * r := by push_cast; ring
  have key := w089672 (T := T) (G := G) (m := (Fintype.card (w386538 Φ β r) : ℝ))
    (ρ := ((w288658 β r : ℝ≥0) : ℝ)) (a := (w021946 β r : ℝ)) (p := (((2 * r : ℝ≥0)) : ℝ)) w240912 w743664 hm0 w459353
    (by rw [w770969]; linarith) (by rw [w770969]; linarith) (Nat.cast_nonneg _) (by rw [hpc]; positivity)
    (by rw [hpc]; linarith)
  obtain ⟨w456038, w475049, w303567, w824431, w353047, w629055, w839076, w670006, w085402, w136445⟩ := key
  have w688451 : G ≤ G ^ 2 := le_self_pow₀ w417284 (by norm_num)
  have w667348 : G ≤ G ^ 16 := le_self_pow₀ w417284 (by norm_num)
  have w045047 : (0 : ℝ) < G ^ 2 := by positivity
  have w181890 : w142918 (G ^ 16) (G ^ 2) (G ^ 2)⁻¹ :=
    { w414919 := by linarith
      w890057 := by  linarith only [w473959, w688451]
      w163366 := pow_le_pow_right₀ w417284 (by norm_num)
      w252365 := le_of_eq (by rw [← pow_mul])
      w458423 := by rw [one_div]
      w922889 := inv_le_one_of_one_le₀ (one_le_pow₀ w417284)
      w644784 := ⟨sc.ω, by
        rw [← pow_mul]
        exact (pow_le_pow_right₀ w417284 (by omega)).trans w646187⟩ }
  have hcell : ∀ x, v542217 (ζ x).tow889322 G G (1 / T) := fun x X hX => (hζ x).approx X hX
  have hpi := w806817 (S := G ^ 16) (δ := (G ^ 2)⁻¹) (by linarith)
    (by rw [one_div]; exact inv_anti₀ (by positivity) (pow_le_pow_right₀ w417284 (by norm_num)))
    w181890.w922889 sc.ω (by rw [← pow_mul]; exact (pow_le_pow_right₀ w417284 (by omega)).trans w646187)
    (by linarith [le_trans (le_self_pow₀ w857782 (by norm_num : (3 : ℕ) ≠ 0)) w743664]) w667348 w667348 hcell
  have hH : Real.log (∏ _α : w386538 Φ β r, (Q : ℝ)) ≤ T ^ 2 := by
    rw [Finset.prod_const, Finset.card_univ, Real.log_pow]
    have : (Fintype.card (w386538 Φ β r) : ℝ) * Real.log Q ≤ T * T :=
      mul_le_mul (w459353.trans w910656) hQ (Real.log_natCast_nonneg Q) w404670.le
    nlinarith
  have h2 := w949402 w181890 (w288658 β r : ℝ≥0) w456038 w475049 w303567 hpi
  have h3 := v173046.w080899 (q' := fun _ : w386538 Φ β r => Q') w181890 (some (w592841 i)) (2 * r : ℝ≥0) w824431
    (σ := T) w857782 w353047 hH (w629055.trans (by linarith)) w839076 h2
  have h4 := w949402 w181890 ((w288658 β r : ℝ≥0)⁻¹) (by rw [NNReal.coe_inv]; exact w670006) (w629055.trans (by linarith)) w839076 h3
  unfold w803705
  refine w920300.w502244.w325189 (w975957 h4 (by rw [NNReal.coe_inv]; exact w085402) le_rfl ?_)
  rw [NNReal.coe_inv]
  exact w136445

end w920300.w280223
