module
public import P.M03453
public import P.M64885
public import P.M67933

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace w920300.v468098.w210008

open w883580 w357961 w357961.w080701 w357961.w560388 w903466 w920300.w047857 w920300.v468098 w920300.w651662

theorem w427238 {r : ℕ} {η : ℝ} {k₀ : ℤ} (hr : 1 ≤ r) {ω : w189047} {i : ℕ}
    (hle : ∀ j k, ω j k ≤ v599355.w929785 r η k₀ i j k) : (∀ j k, ω j k ≤ 1) ∧ ∀ j k, r ≤ j → ω j k = 0 := by
  have hr0 : (0 : ℝ) < r := by exact_mod_cast hr
  refine ⟨fun j k => ?_, fun j k hj => ?_⟩
  · refine (hle j k).trans ?_
    unfold v599355.w929785 v599355.v407895
    have hx : (0 : ℝ) ≤ ((i : ℝ) + j) / r := by positivity
    split_ifs
    · exact Real.toNNReal_le_one.mpr (by linarith)
    · exact le_refl _
    · exact zero_le_one
    · exact zero_le_one
  · refine le_antisymm ((hle j k).trans (le_of_eq ?_)) (by positivity)
    have hrj : (r : ℝ) ≤ j := by exact_mod_cast hj
    have hx : (1 : ℝ) - ((i : ℝ) + j) / r ≤ 0 := by
      rw [sub_nonpos, le_div_iff₀ hr0]
      have : (0 : ℝ) ≤ i := Nat.cast_nonneg i
      linarith
    have w693883 : ¬ j < r := by omega
    unfold v599355.w929785 v599355.v407895
    split_ifs <;> simp_all

theorem w971041 {h η : ℝ} (hh : 0 < h) (hη : 0 < η) {T : w189047}
    (hT : ∀ j k, ¬ v599355.w864605 η k → T j k = 0) {μ : ℝ} (hμ : μ < 6 / 5 * h) (j : ℕ) :
    T.w321324 h η j μ = 0 := by
  unfold w189047.w321324
  split_ifs with h0
  · apply hT
    intro hB
    have hk : (((⌈Real.log (μ / h) / η⌉ - 1 : ℤ)) : ℝ) < Real.log (μ / h) / η := by
      push_cast
      linarith [Int.ceil_lt_add_one (Real.log (μ / h) / η)]
    have h1 : (((⌈Real.log (μ / h) / η⌉ - 1 : ℤ)) : ℝ) * η < Real.log (μ / h) := (lt_div_iff₀ hη).mp hk
    have h2 : Real.exp ((((⌈Real.log (μ / h) / η⌉ - 1 : ℤ)) : ℝ) * η) < μ / h := by
      calc Real.exp ((((⌈Real.log (μ / h) / η⌉ - 1 : ℤ)) : ℝ) * η) < Real.exp (Real.log (μ / h)) :=
            Real.exp_lt_exp.mpr h1
        _ = μ / h := Real.exp_log (div_pos h0 hh)
    have h3 : μ / h < 6 / 5 := by
      rw [div_lt_iff₀ hh]
      linarith
    linarith [hB.1]
  · rfl

theorem w835135 : ∃ c : ℕ, ∀ {w : w883580.w178017} {sc : w816080} {h η β : ℝ} {r : ℕ} {Φ : Type} [Fintype Φ]
    [DecidableEq Φ] {k₀ : ℤ} {Θ z lo U w683295 US zc : ℝ} {w914655 : Φ × Fin (r + 1) → w189047},
    v037641 h η β r k₀ → w111917 c Θ w sc h η β r Φ k₀ z lo U w683295 US zc 0 0 0 0 0 →
    (∀ α j k, (w914655 α j k : ℝ) ≤ r * ((w914655 α j k : ℝ) - w914655 α (j + 1) k)) →
    (∀ α j k, w914655 α j k ≤ v599355.w929785 r η k₀ α.2 j k) → (∀ α j k, ¬ v599355.w864605 η k → w914655 α j k = 0) →
    ∀ P ∈ sc.ω.S, ∀ α : Φ × Fin (r + 1), ∃ L : w325693 (P : ℕ) sc.n, (L.a : ℝ) = w841399 h ∧
      L.b = (w914655 α).w321324 h η ∧ L.c = w189047.w321324 (fun j k => (r : ℝ≥0) * w914655 α j k) h η ∧
      ∀ j μ, μ ∉ w118222 (L.a : ℝ) → L.b j μ = 0 ∧ L.c j μ = 0 := by
  obtain ⟨c, hc⟩ := w066339
  refine ⟨c, ?_⟩
  intro w sc h η β r Φ _ _ k₀ Θ z lo U w683295 US zc w914655 hN hR hst hle hb P hP α
  obtain ⟨w700684, w546538⟩ := w427238 hN.w879364 (hle α)
  obtain ⟨_, hp2, h2, w743437, -⟩ := hc hN hR P hP
  haveI : Fact (P : ℕ).Prime := ⟨P.2⟩
  have hh := hN.h_pos
  have hη := hN.w890138
  have w532320 : (k₀ : ℝ) * η ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by exact_mod_cast hN.w721048) hη.le
  have w354342 : h * Real.exp (k₀ * η) ≤ h := mul_le_of_le_one_right hh.le (Real.exp_le_one_iff.mpr w532320)
  obtain ⟨L, ha, -, -, hbL, w916902⟩ := w954423 hN (p := (P : ℕ)) (n := sc.n) (lo := 2) le_rfl hp2 hR.r_le
    (by linarith) (fun μ h1 h3 => w743437 μ (by linarith) (by linarith)) (hst α) w700684 w546538 (hb α)
  refine ⟨L, ha, hbL, w916902, fun j μ hμ => ?_⟩
  have hμ' : μ < 6 / 5 * h := by
    simp only [w118222, Set.mem_setOf_eq, not_le] at hμ
    rw [ha] at hμ
    unfold w841399 at hμ
    norm_num at hμ
    linarith
  refine ⟨?_, ?_⟩
  · rw [hbL]
    exact w971041 hh hη (hb α) hμ' j
  · rw [w916902]
    exact w971041 hh hη (fun j k hk => by simp [hb α j k hk]) hμ' j

end w920300.v468098.w210008
