module
public import P.M54296
public import P.M53687
public import P.M31082
public import P.M61922

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace w920300.v307400.w101321

open w883580 w357961 w357961.w080701 w903466 w920300.w502244 w920300.v307400

theorem w655334 (hS : w416668) (c₁ : ℕ) :
    ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c → ∀ (w : w883580.w178017) (sc : w816080) (g : w566519), w111917 c sc g → (g.β * sc.T) ^ c ≤ sc.G →
    ∀ {Pl w776805 σ : Type} [Fintype Pl] [Fintype w776805] [Fintype σ] [DecidableEq σ] (e : w561867 Pl w776805 σ)
      (st : σ → ℕ → ℝ → ℝ≥0) (m l L q₀ : ℕ) (N Q : σ → ℕ) [∀ α, NeZero (N α)] [∀ α, NeZero (Q α)] (H : ℝ),
      w780015 c sc g e st m l L q₀ N Q H →
    ∀ (J : ∀ α, w.w514595 sc (Q α) (st α)) (u : ℤ), (|u| : ℝ) ≤ H → ∀ ρ : ℝ, sc.G ^ 5 ≤ ρ →
      v477383.w790130 (w153456.w884070 e (fun α => (J α).tow223076.tow889322) u N) ρ (sc.T ^ c₁)⁻¹ := by
  refine ⟨c₁ + 4, fun c hc w sc g w106278 hG Pl w776805 σ _ _ _ _ e st m l L q₀ N Q _ _ H w181343 J u hu ρ hρ => ?_⟩
  intro X hX
  have hT : (100 : ℝ) ≤ sc.T := sc.w487912
  have w743664 : sc.T ≤ sc.G := sc.w935568
  have w857782 : (1 : ℝ) ≤ sc.T := by linarith
  have w337249 : (0 : ℝ) < sc.T := by linarith
  have hcard : (Fintype.card σ : ℝ) ≤ sc.T := by
    refine w181343.card_le.trans ?_
    calc sc.T ^ ((1 : ℝ) / 100) ≤ sc.T ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le w857782 (by norm_num)
      _ = sc.T := Real.rpow_one _
  have hV : w369767 fun o => w961946 (X o).1 (X o).2 := v477383.w723595 w876560 X hX
  have hB : w369767 fun o => (X o).1 := v477383.w723595 v477383.w668252 X hX
  set R₀ : ℕ := ⌈(Fintype.card σ : ℝ) * (sc.G + 2)⌉₊ with w218164
  have hR₀ : (Fintype.card σ : ℝ) * (((1 : ℝ≥0) : ℝ) * sc.G + 2) ≤ R₀ := by
    simpa using Nat.le_ceil ((Fintype.card σ : ℝ) * (sc.G + 2))
  obtain ⟨u₁, hu₁, hd₁⟩ := w920300.w502244.w084382.w929443 J (e.w381272 u) (e.w259327 u) one_pos hR₀
    _ hV
  set e₂ : ℝ := (sc.T ^ (c₁ + 1))⁻¹ with w259362
  have he₂ : 0 < e₂ := by positivity
  have w048978 : e₂ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ w857782)
  have w252779 : w357961.w080701.H (fun o => (X o).1) ≤ sc.T ^ 2 := by
    rw [w369767.H hB, Fintype.card_pi]
    simp only [ZMod.card]
    rw [Nat.cast_prod, Real.log_prod (fun α _ => by exact_mod_cast NeZero.ne (Q α))]
    calc ∑ α, Real.log (Q α) ≤ ∑ _α : σ, sc.T / 100 := Finset.sum_le_sum fun α _ => w181343.w328857 α
      _ = Fintype.card σ * (sc.T / 100) := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ ≤ sc.T * sc.T := by nlinarith
      _ = sc.T ^ 2 := by ring
  obtain ⟨w188269, hu₂, hd₂⟩ := w883580.w443747 w hB.1 w857782 he₂ w048978 w252779
  have hβ : sc.T ^ c ≤ g.β := w106278.2.2.2.1
  have w195375 : 1 ≤ g.β := (one_le_pow₀ w857782).trans hβ
  have w568790 : sc.T ^ c ≤ sc.G :=
    (pow_le_pow_left₀ w337249.le (by nlinarith) c).trans hG
  have w148024 : sc.T ^ (c₁ + 4) ≤ sc.G := (pow_le_pow_right₀ w857782 (by omega)).trans w568790
  have w094430 : 0 < sc.T ^ (c₁ + 1) := by positivity
  have w836543 : sc.T⁻¹ ≤ 1 / 100 := by
    rw [inv_eq_one_div]; exact one_div_le_one_div_of_le (by norm_num) hT
  refine ⟨u₁ ⊞₂ w188269, ?_, ?_⟩
  · have w736210 : 0 ≤ sc.G := by linarith
    have w288365 : (R₀ : ℝ) ≤ Fintype.card σ * (sc.G + 2) + 1 :=
      (Nat.ceil_lt_add_one (mul_nonneg (Nat.cast_nonneg _) (by linarith))).le
    have w367731 : 10 * sc.T ^ 2 / e₂ = 10 * sc.T ^ (c₁ + 3) := by
      rw [w259362, div_inv_eq_mul]; ring
    have w199058 : 10 * sc.T ^ (c₁ + 3) ≤ sc.G / 10 := by
      have : sc.T ^ (c₁ + 4) =     sc.T * sc.T ^ (c₁ + 3) := by ring
      have h0 : 0 ≤ sc.T ^ (c₁     + 3) := by positivity
      nlinarith
    have w344235 : (Fintype.card σ : ℝ) * (sc.G + 2) ≤ sc.G * (sc.G + 2) :=
      mul_le_mul_of_nonneg_right   (hcard.trans w743664) (by linarith)
    have w534712 : sc.G ^ 2 * 100 ^ 3 ≤ sc.G ^ 5 := by
      have : (100 : ℝ) ^ 3 ≤ sc.G  ^ 3 := pow_le_pow_left₀ (by norm_num) (by linarith) 3
      have h2 : 0 ≤ sc.G ^ 2 :=    by positivity
      nlinarith
    refine w357961.w080701.w032032.mono (hu₁.box hu₂.range) ?_
    rw [w367731, NNReal.coe_one, div_one]
    nlinarith
  · have hY : (w153456.w884070 e (fun α => (J α).tow223076.tow889322) u N).Y X =
        (w479061 e (fun α => (J α).tow223076.tow889322) u).Y (fun o => w961946 (X o).1 (X o).2) ⊞₂
          w851296 w.A.tow058570 (fun o => (X o).1) := by
      show _ ⊞₂ (1 : ℝ≥0) • _ = _
      rw [one_smul]
      rfl
    rw [hY]
    refine (w357961.w903466.w933315 _ _ _ _).trans ?_
    have w089973 : dist u₁ ((w479061 e (fun α => (J α).tow223076.tow889322) u).Y (fun o => w961946 (X o).1 (X o).2)) ≤
        Fintype.card σ * sc.e := hd₁
    have w682459 : sc.e ≤ (sc.T ^ (c₁ + 4))⁻¹ :=
      w106278.1.1.trans (inv_anti₀ (by positivity) (pow_le_pow_right₀ w857782 (by omega)))
    have hsplit : (sc.T ^ (c₁ + 4))⁻¹ = (sc.T ^ (c₁ + 1))⁻¹ * sc.T⁻¹ * sc.T⁻¹ * sc.T⁻¹ := by
      rw [show c₁ + 4 = c₁ + 1 + 1 + 1 + 1 by omega, pow_succ, pow_succ, pow_succ, mul_inv, mul_inv, mul_inv]
    have w453431 : (sc.T ^ (c₁ + 1))⁻¹ = (sc.T ^ c₁)⁻¹ * sc.T⁻¹ := by rw [pow_succ, mul_inv]
    have w414016 : sc.T * sc.T⁻¹ = 1 := mul_inv_cancel₀ w337249.ne'
    have hA : 0 ≤ (sc.T ^ c₁)⁻¹ := by positivity
    have w179835 : 0 ≤ sc.T⁻¹ := by positivity
    have h1 : (Fintype.card σ : ℝ) * sc.e ≤ sc.T * (sc.T ^ (c₁ + 4))⁻¹ :=
      mul_le_mul hcard w682459 sc.w126749.le w337249.le
    rw [hsplit, w453431] at h1
    rw [w259362, w453431] at hd₂
    have h3 : sc.T * ((sc.T ^ c₁)⁻¹ * sc.T⁻¹ * sc.T⁻¹ * sc.T⁻¹ * sc.T⁻¹) =
        (sc.T ^ c₁)⁻¹ * sc.T⁻¹ * sc.T⁻¹ * sc.T⁻¹ := by
      rw [show sc.T * ((sc.T ^ c₁)⁻¹ * sc.T⁻¹ * sc.T⁻¹ * sc.T⁻¹ * sc.T⁻¹) =
        (sc.T * sc.T⁻¹) * ((sc.T ^ c₁)⁻¹ * sc.T⁻¹ * sc.T⁻¹ * sc.T⁻¹) by ring, w414016, one_mul]
    rw [h3] at h1
    have w074880 : (sc.T ^ c₁)⁻¹ * sc.T⁻¹ ≤ (sc.T ^ c₁)⁻¹ * (1 / 100) := mul_le_mul_of_nonneg_left w836543 hA
    have w071012 : (sc.T ^ c₁)⁻¹ * sc.T⁻¹ * sc.T⁻¹ * sc.T⁻¹ ≤ (sc.T ^ c₁)⁻¹ * sc.T⁻¹ := by
      have w254759 : sc.T⁻¹ * sc.T⁻¹ ≤ 1 := by nlinarith
      have : 0 ≤ (sc.T ^ c₁)⁻¹ * sc.T⁻¹ := mul_nonneg hA w179835
      calc (sc.T ^ c₁)⁻¹ * sc.T⁻¹ * sc.T⁻¹ * sc.T⁻¹ = ((sc.T ^ c₁)⁻¹ * sc.T⁻¹) * (sc.T⁻¹ * sc.T⁻¹) := by ring
        _ ≤ ((sc.T ^ c₁)⁻¹ * sc.T⁻¹) * 1 := mul_le_mul_of_nonneg_left w254759 this
        _ = _ := mul_one _
    linarith

end w920300.v307400.w101321
