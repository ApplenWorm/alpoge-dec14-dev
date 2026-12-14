module

public import P.M09839
public import P.M03453
public import P.M48164
public import P.M94457
public import P.M22007
public import P.M82320
public import P.M99192
public import P.M15877
public import P.M58997
public import P.M23067

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace w920300.v468098.w137839.w373631
open w883580 w357961 w357961.w080701 w903466 w920300.v477383

theorem w100262 {w : w883580.w178017} {sc : w816080} {σ : Type} [Fintype σ] [DecidableEq σ] {q : σ → ℕ}
    [∀ α, NeZero (q α)] {τ' e e' : ℝ} {y : w889322 w (∀ α, ZMod (q α))}
    {yp : ∀ P : Nat.Primes, (w131897 → σ → ZMod ((P : ℕ) ^ sc.n)) → (w.core P).W'.M.F}
    (h : v359527.v922859 sc τ' y yp e) (he : e ≤ e') : v359527.v922859 sc τ' y yp e' :=
  fun X hX => v052466.w953472.mono _ (h X hX) he fun _ _ hP E hE hτ => (hP E hE hτ).trans he

theorem w067751 {sc : w816080} (w890153 : w648824.w841544 sc) (w369358 : (3 : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ)) :
    20 / sc.T ≤ w648824.v670591 sc 1 := by
  have w857782 : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num)) w890153.1
  have w404670 : (0 : ℝ) < sc.T := by linarith
  have w353514 : (27 : ℝ) ≤ (sc.T ^ (1 / 1000 : ℝ)) ^ (3 : ℕ) := by
    have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 3) w369358 3
    norm_num at this ⊢
    linarith
  rw [← Real.rpow_natCast, ← Real.rpow_mul w404670.le] at w353514
  have hle : sc.T ^ ((1 / 1000 : ℝ) * ((3 : ℕ) : ℝ)) ≤ sc.T ^ (2 / 3 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le w857782 (by norm_num)
  have he : w648824.v670591 sc 1 = sc.T ^ (2 / 3 : ℝ) / sc.T := by
    unfold w648824.v670591
    rw [show sc.T ^ (2 / 3 : ℝ) / sc.T = sc.T ^ (2 / 3 : ℝ) * sc.T ^ (-1 : ℝ) by
      rw [Real.rpow_neg_one, div_eq_mul_inv], ← Real.rpow_add w404670]
    norm_num
  rw [he]
  exact div_le_div_of_nonneg_right (by linarith) w404670.le

end w920300.v468098.w137839.w373631

namespace w920300.v468098.w137839

open w883580 w357961 w357961.w080701 w903466 w920300.v477383 w920300.w047857 w920300.v468098 w920300.v173046.w658928

theorem w885820 : ∃ c : ℕ, ∀ {w : w883580.w178017} {sc : w816080} {h η β : ℝ} {r : ℕ} {Φ : Type} [Fintype Φ]
    [DecidableEq Φ] {k₀ : ℤ} {Θ z lo U w683295 US zc : ℝ} {w272274 Q : ℕ} [NeZero w272274] [NeZero Q],
    v037641 h η β r k₀ → w111917 c Θ w sc h η β r Φ k₀ z lo U w683295 US zc 0 0 0 0 0 → w923560 β r sc w683295 US w272274 Q →
    ∀ (w196975 : ∀ x : w386538 Φ β r, w.w514595 sc w272274 (w763547 h η β r k₀ (x.1.2 : ℕ) (x.2 : ℕ))) (α : Φ × Fin (r + 1)),
      v359527.v922859 sc (sc.τ / sc.T) (w683382 h η β r k₀ Q w196975 α) (fun P => w045136 h η β r k₀ w sc.n (α.2 : ℕ) P)
          (11 * w648824.v670591 sc 6) ∧
        v477383.v542217 (w683382 h η β r k₀ Q w196975 α) (sc.G ^ 4) (sc.G ^ 30) (4 * w648824.v670591 sc 5) := by
  obtain ⟨cS, hS⟩ := w920300.v468098.w948924.v632250
  refine ⟨max 1000 cS, ?_⟩
  intro w sc h η β r Φ _ _ k₀ Θ z lo U w683295 US zc w272274 Q _ _ hN hR hSd w196975 α
  have hRS := hR.mono (le_max_right 1000 cS)
  obtain ⟨w369358, w421401, w449538, w528228, w251034, w133927, h2t, w337467⟩ := hS hN hRS.env hRS.w776342 hRS.w146718
  obtain ⟨w556976, w920749, w746351, w550375, w538395⟩ := hSd
  have w890153 : w648824.w841544 sc := hR.env.w350050
  have w404670 : 0 < sc.T := lt_of_lt_of_le (by positivity) w890153.1
  have w857782 : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num)) w890153.1
  obtain ⟨w132305, w815833, w022663, -, -, -⟩ := w170040 w890153
  have w726358 : w648824.v670591 sc 7 ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos w857782 (by norm_num)
  have w439291 : 0 ≤ w648824.v670591 sc 6 := Real.rpow_nonneg w404670.le _
  have w910656 : (1 : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) := Real.one_le_rpow w857782 (by norm_num)
  have w775733 : w648824.v670591 sc 5 ≤ w648824.v670591 sc 6 / 200 := le_trans (le_mul_of_one_le_left w337467 w910656) w132305
  have w196250 : (0 : ℝ) < w272274 := Nat.cast_pos.mpr (NeZero.pos w272274)
  have w307765 : (0 : ℝ) < Q := Nat.cast_pos.mpr (NeZero.pos Q)
  have hr1 : (1 : ℝ) ≤ (w021946 β r : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) (w021946 β r)]
  have w714690 : (Q : ℝ) ≤ w272274 := by
    refine le_trans ?_ w556976
    have h4 : (1 : ℝ) ≤ 4 ^ w021946 β r := one_le_pow₀ (by norm_num)
    have w957931 : (1 : ℝ) ≤ sc.T ^ 10 := one_le_pow₀ w857782
    have h1 : (1 : ℝ) ≤ 4 ^ w021946 β r * ((w021946 β r : ℝ) + 1) * sc.T ^ 10 := by
      have := mul_le_mul h4 hr1 zero_le_one (by linarith)
      have := mul_le_mul this w957931 zero_le_one (by linarith)
      linarith
    nlinarith
  have w173574 : 0 ≤ Real.log w272274 := Real.log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne w272274))
  have w522455 : Real.log w272274 ≤ sc.T ^ (1 / 1000 : ℝ) := by linarith
  have w178202 : Real.log Q ≤ Real.log w272274 := Real.log_le_log w307765 w714690
  have w203211 : Real.log w272274 + Real.log Q ≤ sc.T ^ (1 / 1000 : ℝ) := by linarith
  have w119461 : Real.log Q ≤ sc.T ^ (1 / 1000 : ℝ) := by linarith
  have w414016 : sc.T ≤ sc.T ^ 2 := by nlinarith
  have w023893 : 10 * sc.Y ^ sc.n * sc.T ≤ sc.τ * Q := by
    rcases le_or_gt 0 (sc.Y ^ sc.n) with hy | hy
    · nlinarith
    · nlinarith [sc.w282656]
  have w846707 : 0 < w714283 h β r := NNReal.coe_pos.mp (w404670.trans_le w421401)
  have w401770 : (0 : ℝ) < w288658 β r := Nat.cast_pos.mpr (by have := hN.w879364; unfold w288658; omega)
  have w832663 : 0 ≤ w841399 h * w288658 β r := mul_nonneg (by unfold w841399; linarith [hN.h_pos]) w401770.le
  have w592256 : ((w714283 h β r : ℝ≥0) : ℝ) = w841399 h * w288658 β r := Real.coe_toNNReal _ w832663
  have w417284 : (1 : ℝ) ≤ sc.G := w857782.trans (w421401.trans w449538)
  have w216720 : (4 : ℝ) ≤ sc.T :=
    le_trans (by norm_num : (4 : ℝ) ≤ 10) (le_trans (le_self_pow₀ (by norm_num) (by norm_num)) w890153.1)
  have w394784 : (4 : ℝ) ≤ sc.G := w216720.trans (w421401.trans w449538)
  have w167635 : w318935 w592841 (0, 1) := by
    refine ⟨by decide, fun v => ?_⟩
    fin_cases v <;> simp [w592841]
  have hnd : ∀ (i : Fin 3) (u : ℤ), (some (w592841 i) : v617641) = some u → |u| ≤ 2 := by
    intro i u hu
    obtain rfl := Option.some.inj hu
    fin_cases i <;> simp [w592841] <;> norm_num
  have w240261 : (∀ i, (|w592841 i| : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ)) ∧ (|(0 : ℤ)| : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) ∧
      (|(1 : ℤ)| : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) :=
    ⟨fun i => by fin_cases i <;> simp [w592841] <;> linarith, by simp <;> linarith, by simp <;> linarith⟩
  have hnm : (Fintype.card (Unit × Fin (w021946 β r + 1)) : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) := by
    have hr : (1 : ℝ) ≤ r := by exact_mod_cast hN.w879364
    have w492960 : (((2 * r : ℝ≥0)) : ℝ) = 2 * (r : ℝ) := by push_cast; ring
    have hi : (0 : ℝ) ≤ (((w288658 β r : ℝ≥0)⁻¹ : ℝ≥0) : ℝ) := NNReal.coe_nonneg _
    simp only [Fintype.card_prod, Fintype.card_unit, Fintype.card_fin, one_mul, Nat.cast_add, Nat.cast_one]
    linarith [w251034, w492960, hi, hr]
  have w853793 : (3 : ℝ) ^ w021946 β r * ((w021946 β r : ℝ) + 1) * (Q : ℝ) * sc.T ^ 10 ≤ w272274 := by
    refine le_trans ?_ w556976
    have w341115 : (3 : ℝ) ^ w021946 β r ≤ 4 ^ w021946 β r := pow_le_pow_left₀ (by norm_num) (by norm_num) _
    have hp : 0 ≤ ((w021946 β r : ℝ) + 1) * (Q : ℝ) * sc.T ^ 10 := by positivity
    have h := mul_le_mul_of_nonneg_right w341115 hp
    calc (3 : ℝ) ^ w021946 β r * ((w021946 β r : ℝ) + 1) * (Q : ℝ) * sc.T ^ 10
        = 3 ^ w021946 β r * (((w021946 β r : ℝ) + 1) * (Q : ℝ) * sc.T ^ 10) := by ring
      _ ≤ 4 ^ w021946 β r * (((w021946 β r : ℝ) + 1) * (Q : ℝ) * sc.T ^ 10) := h
      _ = 4 ^ w021946 β r * ((w021946 β r : ℝ) + 1) * sc.T ^ 10 * (Q : ℝ) := by ring
  have hceil : w841399 h * w288658 β r * sc.G ^ 2 ≤ (w119364 h β r sc : ℝ) := by
    unfold w119364
    push_cast
    linarith [Nat.le_ceil (w841399 h * w288658 β r * sc.G ^ 2)]
  have w307251 : sc.G ^ 2 ≤ (w119364 h β r sc : ℝ) / ((w714283 h β r : ℝ≥0) : ℝ) := by
    rw [le_div_iff₀ (NNReal.coe_pos.mpr w846707), w592256]
    linarith
  have w889387 : (w119364 h β r sc : ℝ) ≤ sc.G ^ 4 := by
    have hc := Nat.ceil_lt_add_one (mul_nonneg w832663 (sq_nonneg sc.G))
    have w279579 : w841399 h * w288658 β r ≤ sc.G := w592256 ▸ w449538
    have h3 : w841399 h * w288658 β r * sc.G ^ 2 ≤ sc.G ^ 3 := by
      have := mul_le_mul_of_nonneg_right w279579 (sq_nonneg sc.G)
      exact this.trans_eq (by ring)
    have h4 : sc.G ^ 3 + 3 ≤ sc.G ^ 4 := by
      have hg3 : (1 : ℝ) ≤ sc.G ^ 3 := one_le_pow₀ w417284
      have w954857 : 4 * sc.G ^ 3 ≤ sc.G * sc.G ^ 3 := mul_le_mul_of_nonneg_right w394784 (by positivity)
      have w033666 : sc.G ^ 4 = sc.G * sc.G ^ 3 := by ring
      linarith
    unfold w119364
    push_cast
    linarith
  have ho : ∀ i : Fin 3, w790130 (w889322.smul ((w288658 β r : ℝ≥0)⁻¹) (v173046.v493246 (fun _ : Unit × Fin (w021946 β r + 1) => Q)
      (some (w592841 i)) (2 * r : ℝ≥0) (v173046.w782227 (2 * r : ℝ≥0) fun b : Unit × Fin (w021946 β r + 1) => w196975 (α, b.2))))
      ((w119364 h β r sc : ℝ) / ((w714283 h β r : ℝ≥0) : ℝ)) (w648824.v670591 sc 5) := fun i =>
    w963775.w186290 (v173046.w341179 w890153 (some (w592841 i)) (hnd i) (2 * r : ℝ≥0)
      ((w288658 β r : ℝ≥0)⁻¹) w251034 (fun b : Unit × Fin (w021946 β r + 1) => w196975 (α, b.2)) (Q' := fun _ => Q)
      (fun _ => w023893) (fun _ => w203211) hnm) w307251
  have w132971 := v173046.w834328 (k := 3) w890153 w073045 le_rfl (by push_cast; linarith) w167635 w240261
    (w714283 h β r) w421401 w449538 (w119364 h β r sc) w889387 w528228 (fun i => some (w592841 i)) hnd
    (fun _ => (w288658 β r : ℝ≥0)⁻¹) (fun _ => (2 * r : ℝ≥0)) (fun _ => w251034)
    (g := fun _ b => w763547 h η β r k₀ (α.2 : ℕ) (b.2 : ℕ)) (fun _ b => (w196975 (α, b.2)).w321324)
    (fun _ b => (w196975 (α, b.2)).le_one) hnm (Q := fun _ _ => w272274) (fun _ _ => w522455) (Q' := fun _ => Q)
    (fun _ b => w196975 (α, b.2)) (fun _ _ _ => w853793) (fun _ => w023893) (o := w648824.v670591 sc 5) ho
  have w448493 := w881301 w890153 w073045 le_rfl (by push_cast; linarith) w167635 w240261 (w714283 h β r) w421401 w449538
    (w119364 h β r sc) w889387 _ ho fun i => w521067 w890153 (some (w592841 i)) (hnd i) ((w288658 β r : ℝ≥0)⁻¹)
      (2 * r : ℝ≥0) w251034 (fun b : Unit × Fin (w021946 β r + 1) => w196975 (α, b.2)) (Q' := fun _ => Q) (fun _ _ => w853793)
      (fun _ => w023893) (fun _ => w522455) hnm
  have he1 := w373631.w067751 w890153 w369358
  refine ⟨w373631.w100262 w132971 ?_, v477383.w975957 w448493 le_rfl le_rfl ?_⟩
  · linarith
  · linarith

end w920300.v468098.w137839
