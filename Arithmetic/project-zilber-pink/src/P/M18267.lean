module
public import P.M67883
public import P.M17813

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace w883580.Field.v690086.w993584
open w357961 w357961.w080701 w903466 w883580 w883580.Field w883580.Field.v690086

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem w892092 (c₂ cF : ℕ) (hc₂ : 1 ≤ c₂) : ∃ c₀ : ℕ, ∀ (w : w178017 L) (sc : w816080) (g : w566519),
    w.w451918 c₀ sc g → sc.T⁻¹ ≤ g.η → ∃ sc₂ : w816080, w960510 w sc sc₂ g c₂ cF := by
  obtain ⟨c, hc⟩ := w067703 L (4 * c₂ + 54 + cF) 30 (by omega) (by norm_num)
  refine ⟨c, fun w sc g hR hη => ?_⟩
  obtain ⟨sc', hω, hn, hlo, hY, hT, hτ, w665466, w533035, he, -, hG, hFG, hR'⟩ := hc w sc g hR
  have w783926 : (1 : ℝ) ≤ sc'.T := by linarith [sc'.w487912]
  have w677255 : 0 < sc'.T := by linarith
  have w462571 : ∀ {a b : ℕ}, a ≤ b → sc'.T ^ a ≤ sc'.T ^ b := fun h => pow_le_pow_right₀ w783926 h
  have hinv : ∀ {a b : ℕ}, a ≤ b → (sc'.T ^ b)⁻¹ ≤ (sc'.T ^ a)⁻¹ :=
    fun h => inv_anti₀ (by positivity) (w462571 h)
  have w369139 : 0 ≤ sc'.G := by linarith [sc'.w935568]
  have w670316 : sc'.T ^ (4 * c₂ + 54 + cF) ≤ g.β := hR'.2.1.2.2.1
  obtain ⟨⟨-, -, h3, h4, h5, w911673, h7, w376869⟩, w875379, w916902⟩ :=
    w178017.w819806.w635123 w hR'.2 w783926 (show c₂ ≤ 4 * c₂ + 54 + cF by omega)
  obtain ⟨-, ⟨hK, w491383, -⟩⟩ := hR.1
  let sc₂ : w816080 :=
    { sc' with
      e := (sc'.T ^ c₂)⁻¹
      w126749 := by positivity
      w174030 := by
        rw [one_div]
        simpa using hinv (a := 1) (b := c₂) hc₂
      w840497 := by
        calc sc'.τ ≤ (sc'.T ^ (4 * c₂ + 54 + cF))⁻¹ := w533035
          _ ≤ (sc'.T ^ ((c₂ + 1) * 4))⁻¹ := hinv (by omega)
          _ = ((sc'.T ^ c₂)⁻¹ / sc'.T) ^ 4 := by
            rw [div_eq_mul_inv, ← mul_inv, ← pow_succ, inv_pow, ← pow_mul]
      w659948 := by
        refine le_trans ?_ sc'.w659948
        refine pow_le_pow_left₀ (div_nonneg w369139 (by positivity)) ?_ 20
        exact div_le_div_of_nonneg_left w369139 sc'.w126749 (he ▸ hinv (by omega)) }
  have w879478 : (100 : ℝ) ≤ sc.T := sc.w487912
  have w735590 : 0 < sc.T := by linarith
  have w857782 : (1 : ℝ) ≤ sc.T := by linarith [sc.w487912]
  have w823810 : 0 ≤ Real.log sc.T := Real.log_nonneg w857782
  have w154330 : Real.log sc.T ≤ sc.T := (Real.log_le_sub_one_of_pos w735590).trans (by linarith)
  have w117014 := g.w890138
  have w799847 := g.w551512
  have w198273 : g.η⁻¹ ≤ sc.T := (inv_le_comm₀ w735590 w117014).1 hη
  have hm1 : (⌈Real.log sc.T / g.η⌉₊ : ℝ) < Real.log sc.T / g.η + 1 :=
    Nat.ceil_lt_add_one (div_nonneg w823810 w117014.le)
  have w157548 : Real.log sc.T / g.η ≤ sc.T * sc.T := by
    rw [div_eq_mul_inv]
    exact mul_le_mul w154330 w198273 (inv_nonneg.2 w117014.le) w735590.le
  have w423438 : ((w477810 g sc.T).K : ℝ) = (g.K : ℝ) + (⌈Real.log sc.T / g.η⌉₊ : ℝ) := by
    simp [w477810]
  have w967419 : sc.T ^ 3 ≤ sc.T ^ 30 := pow_le_pow_right₀ w857782 (by norm_num)
  have w574167 : ((w477810 g sc.T).K : ℝ) ≤ sc'.T := by
    rw [w423438, hT]
    have : sc.T + sc.T * sc.T + 1 ≤ sc.T ^ 3 := by nlinarith
    linarith
  have w569671 : Real.exp ((w477810 g sc.T).K * (w477810 g sc.T).η) ≤ sc'.T := by
    have w018422 : (w477810 g sc.T).η = g.η := rfl
    rw [w423438, w018422, hT, add_mul, Real.exp_add]
    have w212918 : (⌈Real.log sc.T / g.η⌉₊ : ℝ) * g.η ≤ Real.log sc.T + g.η := by
      have := mul_le_mul_of_nonneg_right hm1.le w117014.le
      rwa [add_mul, div_mul_cancel₀ _ w117014.ne', one_mul] at this
    have hE : Real.exp ((⌈Real.log sc.T / g.η⌉₊ : ℝ) * g.η) ≤ 3 * sc.T := by
      calc Real.exp ((⌈Real.log sc.T / g.η⌉₊ : ℝ) * g.η) ≤ Real.exp (Real.log sc.T + g.η) :=
            Real.exp_le_exp.2 w212918
        _ = sc.T * Real.exp g.η := by rw [Real.exp_add, Real.exp_log w735590]
        _ ≤ sc.T * 3 := by
            gcongr
            calc Real.exp g.η ≤ Real.exp 1 := Real.exp_le_exp.2 (by linarith)
              _ ≤ 3 := (Real.exp_one_lt_d9.trans (by norm_num)).le
        _ = 3 * sc.T := by ring
    calc Real.exp (g.K * g.η) * Real.exp ((⌈Real.log sc.T / g.η⌉₊ : ℝ) * g.η) ≤ sc.T * (3 * sc.T) :=
          mul_le_mul w491383 hE (Real.exp_pos _).le w735590.le
      _ ≤ sc.T ^ 3 := by nlinarith
      _ ≤ sc.T ^ 30 := w967419
  have w641503 : w386538 c₂ sc₂ (w477810 g sc.T) sc₂.T := ⟨w574167, w569671, h3, h4, h5, w911673, h7, w376869⟩
  have w736210 : 0 ≤ sc.G := by linarith [sc.w935568]
  have w195375 : 1 ≤ g.β := (one_le_pow₀ w783926).trans w670316
  have w813904 : 1 ≤ g.β * sc'.T := one_le_mul_of_one_le_of_one_le w195375 w783926
  refine ⟨sc₂, ⟨hω, hn, hlo, hY, hT⟩, rfl, ⟨hτ, w665466, w533035.trans (hinv (by omega))⟩,
    (mul_le_mul_of_nonneg_right (w462571 (by omega)) w736210).trans hG,
    (pow_le_pow_right₀ w813904 (by omega)).trans hFG, ?_⟩
  exact ⟨⟨⟨le_rfl, w665466⟩, w641503⟩, w641503, w875379, w916902⟩

end w883580.Field.v690086.w993584
