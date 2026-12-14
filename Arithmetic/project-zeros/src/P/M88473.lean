module

public import P.M94363
public import P.M56952
public import P.M99822
public import P.M56410
public import P.M00699
public import P.M43779
public import P.M52460
public import P.M96343
public import P.M44972
public import P.M90396
public import P.M04769

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace w920300.v468098.w167928

open w883580 w357961 w357961.w080701 w903466 w920300.v477383 w920300.w502244

theorem w443209 {Φ : Type} [Fintype Φ] [DecidableEq Φ] (β : ℝ) (r h₀ N₂ : ℕ) :
    (Fintype.card ((Fin (v426013.w809580 β r h₀) × (Φ × Fin N₂)) × Fin (r + 1)) : ℝ) =
      2 ^ h₀ * Fintype.card (w386538 Φ β r × Fin N₂) := by
  simp only [Fintype.card_prod, Fintype.card_fin]
  simp only [w386538, Fintype.card_prod, Fintype.card_fin, v426013.w809580]
  push_cast
  ring

theorem w110759 {Φ : Type} [Fintype Φ] [DecidableEq Φ] (β : ℝ) (r h₀ N₂ N₃ N₄ : ℕ) :
    (Fintype.card ((Fin (v426013.w809580 β r h₀) × Fin (Fintype.card Φ * N₂ * N₃ * N₄)) × Fin (r + 1)) : ℝ) =
      N₄ * Fintype.card (((Fin (v426013.w809580 β r h₀) × (Φ × Fin N₂)) × Fin (r + 1)) × Fin N₃) := by
  simp only [Fintype.card_prod, Fintype.card_fin]
  push_cast
  ring

theorem w338047 {h N₃ N₄ w023567 w696482 E₁ K n L X : ℝ} (hh : 0 ≤ h) (hN₃ : 1 ≤ N₃) (w563458 : 1 ≤ N₄) (w534046 : 1 ≤ w023567)
    (hK : 0 ≤ K) (hE : 0 ≤ E₁) (hn : 2 ≤ n) (hX : X ≤ N₃ * (h * w696482 * L + h * w023567 * (E₁ + K * n ^ 2))) :
    N₄ * X + h ≤ h * (N₃ * N₄ * w696482 * L) + h * (N₄ * (w023567 * N₃)) * ((K + 1) * (E₁ + n ^ 2)) := by
  have h1 : N₄ * X ≤ N₄ * (N₃ * (h * w696482 * L + h * w023567 * (E₁ + K * n ^ 2))) :=
    mul_le_mul_of_nonneg_left hX (by linarith)
  have hQ : 1 ≤ N₄ * (w023567 * N₃) := one_le_mul_of_one_le_of_one_le w563458 (one_le_mul_of_one_le_of_one_le w534046 hN₃)
  have hq : 1 ≤ N₄ * (w023567 * N₃) * (K * E₁ + n ^ 2) :=
    one_le_mul_of_one_le_of_one_le hQ (by nlinarith [mul_nonneg hK hE])
  have h2 : h ≤ h * (N₄ * (w023567 * N₃) * (K * E₁ + n ^ 2)) := le_mul_of_one_le_right hh hq
  have e : h * (N₃ * N₄ * w696482 * L) + h * (N₄ * (w023567 * N₃)) * ((K + 1) * (E₁ + n ^ 2)) =
      N₄ * (N₃ * (h * w696482 * L + h * w023567 * (E₁ + K * n ^ 2))) + h * (N₄ * (w023567 * N₃) * (K * E₁ + n ^ 2)) := by ring
  rw [e]
  linarith

set_option maxHeartbeats 800000 in
theorem w153073 (hH : w416668) : ∃ w269188 C₀ : ℕ, ∃ C : ℝ, 1 ≤ C ∧ ∀ ce : ℕ, w269188 ≤ ce → ∃ c : ℕ,
    ∀ {B x w743383 Θ : ℝ} {w : w883580.w178017} {sc : w816080} {h η β : ℝ} {r : ℕ} {Φ : Type} [Fintype Φ] [DecidableEq Φ]
      [Nonempty Φ] {k₀ : ℤ} {h₀ N₂ N₃ N₄ eA w052785 G' : ℕ} {E₁ D R o ε : ℝ},
    1 ≤ x → w456370 ce c C₀ B x w743383 Θ sc h η (Fintype.card (w386538 Φ β r × Fin N₂)) → v037641 h η β r k₀ →
    r ≤ sc.n → 1 ≤ N₂ → (2 : ℝ) ^ h₀ ≤ Θ → (r * eA : ℝ) ≤ 2 ^ h₀ →
    100 * (h₀ + 1) * Real.log (h * sc.T) ≤ sc.n →
    Θ ^ 300 ≤ N₃ → (N₃ : ℝ) ≤ Θ ^ 301 → Θ ^ 700 ≤ N₄ → (N₄ : ℝ) ≤ sc.T ^ (1 / 2000 : ℝ) → (100 * Real.log sc.T) ^ 2 ≤ sc.n →
    w052785 + (G' + 1) * r + 3 * sc.n ≤ eA → 3 * sc.n * Real.log sc.Y + sc.n ≤ eA * Real.log 2 →
    (eA : ℝ) * Real.log 2 ≤ w743383 → 5 * sc.n ≤ w052785 →
    0 ≤ R → R ≤ Θ → 0 ≤ D → D ≤ h * Θ → 0 ≤ o → o ≤ sc.T ^ (-(3 / 5 : ℝ)) → 0 ≤ E₁ →
    D ≤ h * (∑ p : w386538 Φ β r × Fin N₂, w189047.wt (w934859 (β := β) h η p.1) η r 0 (w771498.w355499 η)) * (eA * Real.log 2) +
      h * Fintype.card (w386538 Φ β r × Fin N₂) * E₁ →
    0 ≤ ε → 2 ^ h₀ * (ε + η) + Real.sqrt (sc.n / 2 ^ h₀) ≤ 1 / 2 →
    (2 ^ h₀ * (ε + η) + Real.sqrt (sc.n / 2 ^ h₀)) * sc.n * ((eA : ℝ) * Real.log 2) ^ 2 ≤ (sc.n : ℝ) ^ 2 →
    v568754 w sc h η (fun p : w386538 Φ β r × Fin N₂ => w934859 (β := β) h η p.1) (fun _ => 2 ^ eA) D R o ε →
    Nonempty (w771498.w992209 w sc h η r (Λ := Fin (v426013.w809580 β r h₀) × Fin (Fintype.card Φ * N₂ * N₃ * N₄))
      (fun α => v426013.w137773 η β r h₀ α.1) (fun s => w052785 + (G' + 1) * s) (C * (E₁ + sc.n ^ 2)) sc.n
      (Θ ^ 100 * Real.sqrt (N₃ * N₄) * (o + sc.T ^ (-(9 / 10 : ℝ))))
      (2 ^ h₀ * (ε + η) + Real.sqrt (sc.n / 2 ^ h₀) + 3 * η)) := by
  obtain ⟨w634582, w714307, hS⟩ := w938135 hH
  obtain ⟨w390472, w041501, w954241, w784561, hR⟩ := w955424 hH
  obtain ⟨w561660, w226231, CC, -, hC⟩ := w872962 hH
  obtain ⟨w308147, hF⟩ := w707852 1
  refine ⟨w634582 + w390472 + w561660 + w308147, w714307 + w041501 + w226231 + 1, 4 + 2 * w954241, by linarith, fun ce hce => ?_⟩
  obtain ⟨cS, hS'⟩ := hS ce (by omega)
  obtain ⟨w229224, hR'⟩ := hR ce (by omega)
  obtain ⟨w591178, hC'⟩ := hC ce (by omega)
  obtain ⟨cF, hF'⟩ := hF ce (by omega)
  refine ⟨cS * 3 + w229224 * 12 + w591178 * 350 + cF + 602000 + ⌈w954241⌉₊, ?_⟩
  intro B x w743383 Θ w sc h η β r Φ _ _ _ k₀ h₀ N₂ N₃ N₄ eA w052785 G' E₁ D R o ε hx hst hN hrn hN₂ w660882 w718090 w463900
    hN₃ w767841 w563458 w976450 w272055 he w981415 w675488 he₀ w221876 w199998 hD0 w398151 w116903 ho w371426 w102958 hε0 hs hsn s0
  have hT : (100 : ℝ) ≤ sc.T := sc.w487912
  have w857782 : (1 : ℝ) ≤ sc.T := by linarith
  have w420040 : (1 : ℝ) ≤ h := (one_le_pow₀ w857782).trans hst.w370779.w712866
  have hΘ : (100 : ℝ) ≤ Θ := hst.step.ge
  have w650868 : (1 : ℝ) ≤ Θ := by linarith
  have w458178 : 0 < η := hst.w890138
  have w932457 : η ≤ 1 / 10000 := hst.step.w536597
  have hn2 : (2 : ℝ) ≤ sc.n := by exact_mod_cast hst.step.w917391
  have w671688 : Θ ^ 602000 ≤ sc.T := (pow_le_pow_right₀ w650868 (by omega)).trans hst.step.pow_le
  have hcard : (Fintype.card (w386538 Φ β r × Fin N₂) : ℝ) ≤ Θ := hst.step.names
  have w119855 : (1 : ℝ) ≤ 2 ^ h₀ := one_le_pow₀ (by norm_num)
  obtain ⟨-, -, w112154, w908082, w726002, -⟩ := hF' hx (hst.mono hx (by omega) (by omega) le_rfl)
  have w108215 : 1 ≤ Real.log sc.Y := by
    rw [Real.le_log_iff_exp_le (by linarith)]; linarith [Real.exp_one_lt_d9]
  have w311977 : 1 ≤ Real.log (h * sc.T) := by
    rw [Real.le_log_iff_exp_le (by linarith)]; linarith [Real.exp_one_lt_d9]
  have w075696 : (sc.n : ℝ) ≤ Θ := by
    have := mul_le_mul_of_nonneg_left w108215 (Nat.cast_nonneg (α := ℝ) sc.n)
    linarith [hst.w370372, hst.w183412]
  have w621878 : ((cS * 3 + w229224 * 12 + w591178 * 350 + cF + 602000 + ⌈w954241⌉₊ : ℕ) : ℝ) ≤ sc.n := by
    have := hst.w731378
    have h0 : (0 : ℝ) ≤ ((cS * 3 + w229224 * 12 + w591178 * 350 + cF + 602000 + ⌈w954241⌉₊ : ℕ) : ℝ) := Nat.cast_nonneg _
    exact (le_mul_of_one_le_right h0 w311977).trans this
  have w397254 : w954241 ≤ Θ := by
    have h1 : w954241 ≤ (⌈w954241⌉₊ : ℝ) := Nat.le_ceil w954241
    have h2 : (⌈w954241⌉₊ : ℝ) ≤ ((cS * 3 + w229224 * 12 + w591178 * 350 + cF + 602000 + ⌈w954241⌉₊ : ℕ) : ℝ) := by
      exact_mod_cast (by omega : ⌈w954241⌉₊ ≤ cS * 3 + w229224 * 12 + w591178 * 350 + cF + 602000 + ⌈w954241⌉₊)
    linarith
  have : NeZero N₂ := ⟨by omega⟩
  have : NeZero (v426013.w809580 β r h₀) := ⟨by unfold v426013.w809580; positivity⟩
  have w891545 : (1 : ℝ) ≤ N₃ := le_trans (one_le_pow₀ w650868) hN₃
  have w641967 : (1 : ℝ) ≤ N₄ := le_trans (one_le_pow₀ w650868) w563458
  have : NeZero N₃ := ⟨by intro h0; rw [h0] at w891545; norm_num at w891545⟩
  obtain ⟨w122121, w095102, w687105, w144416⟩ := w703493.w099409 hT hΘ w671688 w116903 ho w891545 w767841 w641967
  have w077309 : w456370 ce cS w714307 B x w743383 (Θ ^ 3) sc h η (2 ^ (h₀ + 1) * Fintype.card (w386538 Φ β r × Fin N₂)) := by
    refine w456370.pow hx (by norm_num) ?_ (hst.mono hx (by omega) (by omega) le_rfl)
    push_cast
    have h2 : (2 : ℝ) ^ (h₀ + 1) ≤ 2 * Θ := by rw [pow_succ]; linarith
    calc (2 : ℝ) ^ (h₀ + 1) * (Fintype.card (w386538 Φ β r × Fin N₂) : ℝ) ≤ (2 * Θ) * Θ :=
          mul_le_mul h2 hcard (Nat.cast_nonneg _) (by linarith)
      _ ≤ Θ * Θ * Θ :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) (by linarith)) (by linarith)
      _ = Θ ^ 3 := by ring
  have w316566 : ε ≤ 1 / 2 := by
    have hs1 : (2 : ℝ) ^ h₀ * ε ≤ 1 / 2 := by
      have := Real.sqrt_nonneg ((sc.n : ℝ) / 2 ^ h₀)
      have := mul_nonneg (by positivity : (0 : ℝ) ≤ 2 ^ h₀) w458178.le
      have := mul_add ((2 : ℝ) ^ h₀) ε η
      linarith
    exact (le_mul_of_one_le_left hε0 w119855).trans hs1
  have hU := Real.rpow_nonneg (by linarith : (0 : ℝ) ≤ sc.T) (1 / 1000 : ℝ)
  have h7 : 7 * sc.n ≤ eA := by omega
  obtain ⟨e', w083123, w772279, s1, -⟩ := hS' (P := fun p : w386538 Φ β r × Fin N₂ => w934859 (β := β) h η p.1) (m := r)
    (U := sc.T ^ (1 / 1000 : ℝ) / 2) hx w077309 (fun α => w437411 hN α.1) hrn (by linarith) le_rfl w221876
    (w199998.trans (le_self_pow₀ w650868 (by norm_num))) hD0
    (w398151.trans (mul_le_mul_of_nonneg_left (le_self_pow₀ w650868 (by norm_num)) (by linarith))) w116903
    (ho.trans (Real.rpow_le_rpow_of_exponent_le w857782 (by norm_num))) hε0 (by linarith) w675488 h7 w463900 s0
  obtain ⟨s1'⟩ := w703493.w340907 hN s1
  have w963336 : (e' : ℝ) ≤ eA := by exact_mod_cast w083123
  have w206658 : (eA : ℝ) ≤ e' + sc.n := by exact_mod_cast w772279
  have w667311 : Real.log 2 < 1 := by linarith [Real.log_two_lt_d9]
  have w746835 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have w220706 := w443209 (Φ := Φ) β r h₀ N₂
  have w717674 : (Fintype.card ((Fin (v426013.w809580 β r h₀) × (Φ × Fin N₂)) × Fin (r + 1)) : ℝ) ≤ Θ ^ 2 := by
    rw [w220706, sq]; exact mul_le_mul w660882 hcard (Nat.cast_nonneg _) (by linarith)
  have w462438 : w456370 ce w229224 w041501 B x w743383 (Θ ^ 12) sc h η
      (Fintype.card ((Fin (v426013.w809580 β r h₀) × (Φ × Fin N₂)) × Fin (r + 1))) :=
    w456370.pow hx (by norm_num) (w717674.trans (pow_le_pow_right₀ w650868 (by norm_num)))
      (hst.mono hx (by omega) (by omega) le_rfl)
  have w706330 : 2 ^ h₀ * (D + h) ≤ h * Θ ^ 12 := by
    calc (2 : ℝ) ^ h₀ * (D + h) ≤ Θ * (2 * h * Θ) :=
          mul_le_mul w660882 (by have := mul_le_mul_of_nonneg_left w650868 (by linarith : (0 : ℝ) ≤ h); linarith)
            (by linarith) (by linarith)
      _ = h * (2 * Θ ^ 2) := by ring
      _ ≤ h * Θ ^ 12 := by
        refine mul_le_mul_of_nonneg_left ?_ (by linarith)
        calc 2 * Θ ^ 2 ≤ Θ * Θ ^ 2 := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
          _ = Θ ^ 3 := by ring
          _ ≤ Θ ^ 12 := pow_le_pow_right₀ w650868 (by norm_num)
  have w965737 : 0 ≤ Θ ^ 3 * o + sc.T ^ (-(9 / 10 : ℝ)) :=
    add_nonneg (mul_nonneg (by positivity) w116903) (Real.rpow_nonneg (by linarith) _)
  have w460233 : 0 ≤ 2 ^ h₀ * (ε + η) + Real.sqrt (sc.n / 2 ^ h₀) :=
    add_nonneg (mul_nonneg (by positivity) (by linarith)) (Real.sqrt_nonneg _)
  have w082648 : ∀ α : (Fin (v426013.w809580 β r h₀) × (Φ × Fin N₂)) × Fin (r + 1),
      5 * sc.n ≤ w052785 + (G' + 1) * (α.2 : ℕ) := fun α => he₀.trans (Nat.le_add_right _ _)
  have hfe : ∀ α : (Fin (v426013.w809580 β r h₀) × (Φ × Fin N₂)) × Fin (r + 1),
      w052785 + (G' + 1) * (α.2 : ℕ) + 2 * sc.n ≤ e' := by
    intro α
    have := Nat.mul_le_mul_left (G' + 1) (Nat.lt_succ_iff.1 α.2.2)
    omega
  have w155323 := mul_le_mul_of_nonneg_left w667311.le (Nat.cast_nonneg (α := ℝ) sc.n)
  have w925119 := mul_le_mul_of_nonneg_right w206658 w746835.le
  obtain ⟨s2⟩ := hR' (P := w771498.w323308 r fun t : Fin (v426013.w809580 β r h₀) × (Φ × Fin N₂) => v426013.w137773 η β r h₀ t.1)
    (m := r) (f := fun α => w052785 + (G' + 1) * (α.2 : ℕ)) N₃ hx w462438 (by positivity) (le_of_eq (by ring))
    (mul_nonneg (by positivity) (by linarith)) w706330 w965737 w122121 hrn
    ((mul_le_mul_of_nonneg_right w963336 w746835.le).trans w675488) (by linarith) w460233 hs
    (fun α => (w703493.w063784 hN α).1) w082648 hfe
    (by calc (Θ ^ 12) ^ 25 = Θ ^ 300 := by ring
          _ ≤ _ := hN₃) w095102 s1'
  have hwt := fun α : (Fin (v426013.w809580 β r h₀) × (Φ × Fin N₂)) × Fin (r + 1) => w703493.w063784 (h₀ := h₀) (N₂ := N₂) hN α
  set w850611 : ℝ := ∑ α : (Fin (v426013.w809580 β r h₀) × (Φ × Fin N₂)) × Fin (r + 1), w189047.wt (w771498.w323308 r (fun t : Fin (v426013.w809580 β r h₀) × (Φ × Fin N₂) => v426013.w137773 η β r h₀ t.1) α) η r 0 (w771498.w355499 η) with hWr
  set w696482 : ℝ := ∑ α : (Fin (v426013.w809580 β r h₀) × (Φ × Fin N₂)) × Fin (r + 1), w189047.wt (w771498.w323308 r (fun t : Fin (v426013.w809580 β r h₀) × (Φ × Fin N₂) => v426013.w137773 η β r h₀ t.1) α) η r 0 (w771498.w355499 η) * ((w052785 + (G' + 1) * (α.2 : ℕ) : ℕ) : ℝ)
    with w716797
  have hsum : ∑ α : (Fin (v426013.w809580 β r h₀) × (Φ × Fin N₂)) × Fin (r + 1), w189047.wt (w771498.w323308 r (fun t : Fin (v426013.w809580 β r h₀) × (Φ × Fin N₂) => v426013.w137773 η β r h₀ t.1) α) η r 0 (w771498.w355499 η) *
      ((e' : ℝ) - ((w052785 + (G' + 1) * (α.2 : ℕ) : ℕ) : ℝ)) = e' * w850611 - w696482 := by
    rw [hWr, w716797, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun α _ => by ring
  have w309609 : (1 : ℝ) ≤ Fintype.card (w386538 Φ β r × Fin N₂) := by exact_mod_cast Fintype.card_pos
  have w819561 : 0 ≤ w850611 := Finset.sum_nonneg fun α _ => (hwt α).2.1
  have w725777 : w850611 ≤ r * (2 ^ h₀ * Fintype.card (w386538 Φ β r × Fin N₂)) := by
    rw [← w220706, hWr]
    calc _ ≤ ∑ _α : (Fin (v426013.w809580 β r h₀) × (Φ × Fin N₂)) × Fin (r + 1), (r : ℝ) := Finset.sum_le_sum fun α _ => (hwt α).2.2
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
  have w131537 : w696482 ≤ e' * w850611 := by
    rw [w716797, hWr, Finset.mul_sum]
    refine Finset.sum_le_sum fun α _ => ?_
    rw [mul_comm (e' : ℝ)]
    have hle : w052785 + (G' + 1) * (α.2 : ℕ) ≤ e' := by have := hfe α; omega
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast hle) (hwt α).2.1
  have hW := w703493.w049680 (Φ := Φ) (h₀ := h₀) (N₂ := N₂) hN
  obtain ⟨w750152, w737061⟩ := w703493.w676503 (h := h) (n := sc.n) (r := r) (eA := eA) (e' := e') (H := 2 ^ h₀)
    (M₀ := Fintype.card (w386538 Φ β r × Fin N₂)) (N₃ := N₃) (w850611 := w850611) (w696482 := w696482) (E₁ := E₁) (D := D)
    (ε₁ := 2 ^ h₀ * (ε + η) + Real.sqrt (sc.n / 2 ^ h₀)) (C₂ := w954241) (Θ := Θ)
    w420040 hn2 (Nat.cast_nonneg _) (by exact_mod_cast hrn) w371426 w891545 w309609 w119855 (by linarith) (by linarith) w963336
    (Nat.cast_nonneg _) w460233 hsn w102958 hW w718090 w819561 w725777 w131537 hΘ w398151 w660882 hcard w767841 w075696 w397254
  rw [← w220706, ← hsum] at w737061 w750152
  obtain ⟨s2', -⟩ := v568754.mono (le_max_left _ (0 : ℝ)) le_rfl le_rfl le_rfl s2
  have w643469 : (Fintype.card (((Fin (v426013.w809580 β r h₀) × (Φ × Fin N₂)) × Fin (r + 1)) × Fin N₃) : ℝ) ≤ Θ ^ 350 := by
    rw [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul]
    calc _ ≤ Θ ^ 2 * Θ ^ 301 := mul_le_mul w717674 w767841 (Nat.cast_nonneg _) (by positivity)
      _ = Θ ^ 303 := by ring
      _ ≤ Θ ^ 350 := pow_le_pow_right₀ w650868 (by norm_num)
  have w207975 : w456370 ce w591178 w226231 B x w743383 (Θ ^ 350) sc h η (Fintype.card (((Fin (v426013.w809580 β r h₀) × (Φ × Fin N₂)) × Fin (r + 1)) × Fin N₃)) :=
    w456370.pow hx (by norm_num) w643469 (hst.mono hx (by omega) (by omega) le_rfl)
  have hsq : Real.sqrt N₃ ≤ Θ ^ 151 := by
    rw [show Θ ^ 151 = Real.sqrt ((Θ ^ 151) ^ 2) from (Real.sqrt_sq (by positivity)).symm]
    refine Real.sqrt_le_sqrt (w767841.trans ?_)
    rw [← pow_mul]; exact pow_le_pow_right₀ w650868 (by norm_num)
  have w043364 : (Θ ^ 12) ^ 13 * Real.sqrt N₃ ≤ Θ ^ 350 := by
    calc _ ≤ (Θ ^ 12) ^ 13 * Θ ^ 151 := mul_le_mul_of_nonneg_left hsq (by positivity)
      _ = Θ ^ 307 := by ring
      _ ≤ Θ ^ 350 := pow_le_pow_right₀ w650868 (by norm_num)
  have hfA : ∀ p : ((Fin (v426013.w809580 β r h₀) × (Φ × Fin N₂)) × Fin (r + 1)) × Fin N₃, ((w052785 + (G' + 1) * (p.1.2 : ℕ) : ℕ) : ℝ) * Real.log 2 ≤ w743383 := fun p => by
    have hle : w052785 + (G' + 1) * (p.1.2 : ℕ) ≤ eA := by have := hfe p.1; omega
    exact (mul_le_mul_of_nonneg_right (by exact_mod_cast hle) w746835.le).trans w675488
  have w731517 : 0 ≤ N₃ * (h * w696482 * Real.log 2 + h * (Fintype.card ((Fin (v426013.w809580 β r h₀) × (Φ × Fin N₂)) × Fin (r + 1)) : ℝ) *
      (E₁ + (3 + 2 * w954241) * sc.n ^ 2)) := by
    have w050021 : 0 ≤ w696482 := Finset.sum_nonneg fun α _ => mul_nonneg (hwt α).2.1 (Nat.cast_nonneg _)
    have hK0 : 0 ≤ (3 + 2 * w954241) * (sc.n : ℝ) ^ 2 := mul_nonneg (by linarith) (by positivity)
    exact mul_nonneg (by linarith) (add_nonneg (mul_nonneg (mul_nonneg (by linarith) w050021) w746835.le)
      (mul_nonneg (mul_nonneg (by linarith) (by positivity)) (by linarith)))
  obtain ⟨w624511⟩ := hC' (P := fun p : ((Fin (v426013.w809580 β r h₀) × (Φ × Fin N₂)) × Fin (r + 1)) × Fin N₃ => w771498.w323308 r (fun t : Fin (v426013.w809580 β r h₀) × (Φ × Fin N₂) => v426013.w137773 η β r h₀ t.1) p.1) (m := r)
    (f := fun p : ((Fin (v426013.w809580 β r h₀) × (Φ × Fin N₂)) × Fin (r + 1)) × Fin N₃ => w052785 + (G' + 1) * (p.1.2 : ℕ)) N₄ hx w207975 (by positivity) w043364
    (le_max_right _ _) (max_le w737061 (by positivity))
    (add_nonneg (mul_nonneg (Real.sqrt_nonneg _) w965737) (Real.rpow_nonneg (by linarith) _)) w687105 hrn hfA
    (by linarith) (by linarith) (fun p => (hwt p.1).1) (fun p => w082648 p.1)
    (by calc (Θ ^ 350) ^ 2 = Θ ^ 700 := by ring
          _ ≤ _ := w563458) w976450 w272055 s2'
  obtain ⟨w886459⟩ := w703493.w071548 (fun s => w052785 + (G' + 1) * s) w624511
  refine ⟨(v568754.mono ?_ ?_ ?_ ?_ w886459).choose⟩
  · have hS : ∑ α : (Fin (v426013.w809580 β r h₀) × Fin (Fintype.card Φ * N₂ * N₃ * N₄)) × Fin (r + 1), w189047.wt (w771498.w323308 r (fun t : Fin (v426013.w809580 β r h₀) × Fin (Fintype.card Φ * N₂ * N₃ * N₄) => v426013.w137773 η β r h₀ t.1) α) η r 0 (w771498.w355499 η) *
        ((w052785 + (G' + 1) * (α.2 : ℕ) : ℕ) : ℝ) * Real.log 2 = N₃ * N₄ * w696482 * Real.log 2 := by
      rw [← Finset.sum_mul, w716797]
      congr 1
      exact w703493.w532747 (fun s => w052785 + (G' + 1) * s)
    have w534046 : (1 : ℝ) ≤ Fintype.card ((Fin (v426013.w809580 β r h₀) × (Φ × Fin N₂)) × Fin (r + 1)) := by
      rw [w220706]; exact one_le_mul_of_one_le_of_one_le w119855 w309609
    have hc3 : (Fintype.card (((Fin (v426013.w809580 β r h₀) × (Φ × Fin N₂)) × Fin (r + 1)) × Fin N₃) : ℝ) = Fintype.card ((Fin (v426013.w809580 β r h₀) × (Φ × Fin N₂)) × Fin (r + 1)) * N₃ := by
      rw [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul]
    simp only [w771498.w330231]
    rw [hS, w110759 β r h₀ N₂ N₃ N₄, hc3]
    refine (w338047 (h := h) (w696482 := w696482) (K := 3 + 2 * w954241) (L := Real.log 2) (by linarith) w891545 w641967 w534046 (by linarith) w371426 hn2
      ?_).trans (le_of_eq ?_)
    · exact max_le w750152 w731517
    · ring
  · rw [w110759 β r h₀ N₂ N₃ N₄]
  · exact w144416
  · exact le_of_eq (by ring)

end w920300.v468098.w167928
