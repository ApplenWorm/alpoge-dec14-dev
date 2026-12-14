module

public import P.M71440
public import P.M75473
public import P.M45647
public import P.M20950

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace w920300.v468098.w167928

open w883580 w357961 w357961.w080701 w903466 w920300.v477383 w920300.w502244

structure w456370 (ce c C₀ : ℕ) (B x w743383 Θ : ℝ) (sc : w816080) (h η : ℝ) (M : ℕ) : Prop where
  w370779 : w665743.w864537 ce c B x sc h
  step : v599355.v274379 c Θ sc h η M
  w625377 : 100 ≤ w743383
  w183412 : w743383 ≤ Θ
  w890138 : 0 < η
  w551512 : η ≤ w743383 ^ (-(C₀ : ℝ))
  w370372 : sc.n * Real.log sc.Y ≤ w743383
  hT : Real.log (h * sc.T) ≤ w743383
  w731378 : c * Real.log (h * sc.T) ≤ sc.n

theorem w456370.mono {ce c c' C₀ C₀' : ℕ} {B x w743383 Θ : ℝ} {sc : w816080} {h η : ℝ} {M M' : ℕ} (hx : 1 ≤ x)
    (hc : c' ≤ c) (hC : C₀' ≤ C₀) (hM : M' ≤ M) (s : w456370 ce c C₀ B x w743383 Θ sc h η M) :
    w456370 ce c' C₀' B x w743383 Θ sc h η M' := by
  have hT : (1 : ℝ) ≤ sc.T := le_trans (by norm_num) sc.w487912
  have hh : (1 : ℝ) ≤ h := (one_le_pow₀ hT).trans s.w370779.w712866
  have w646872 : 0 ≤ Real.log (h * sc.T) := Real.log_nonneg (by nlinarith)
  have hΘ : (1 : ℝ) ≤ Θ := le_trans (by norm_num) s.step.ge
  have w796717 : (1 : ℝ) ≤ w743383 := le_trans (by norm_num) s.w625377
  refine ⟨v426013.w924820 hx hc s.w370779, { s.step with
      pow_le := (pow_le_pow_right₀ hΘ hc).trans s.step.pow_le
      names := (Nat.cast_le.mpr hM).trans s.step.names }, s.w625377, s.w183412, s.w890138, ?_, s.w370372, s.hT, ?_⟩
  · refine s.w551512.trans (Real.rpow_le_rpow_of_exponent_le w796717 ?_)
    have : (C₀' : ℝ) ≤ C₀ := Nat.cast_le.mpr hC
    linarith
  · have : (c' : ℝ) ≤ c := Nat.cast_le.mpr hc
    nlinarith [s.w731378]

theorem w456370.pow {ce c C₀ j : ℕ} {B x w743383 Θ : ℝ} {sc : w816080} {h η : ℝ} {M M' : ℕ} (hx : 1 ≤ x) (hj : 1 ≤ j)
    (hM : (M' : ℝ) ≤ Θ ^ j) (s : w456370 ce (c * j) C₀ B x w743383 Θ sc h η M) :
    w456370 ce c C₀ B x w743383 (Θ ^ j) sc h η M' := by
  have hT : (1 : ℝ) ≤ sc.T := le_trans (by norm_num) sc.w487912
  have hh : (1 : ℝ) ≤ h := (one_le_pow₀ hT).trans s.w370779.w712866
  have w646872 : 0 ≤ Real.log (h * sc.T) := Real.log_nonneg (by nlinarith)
  have hΘ : (1 : ℝ) ≤ Θ := le_trans (by norm_num) s.step.ge
  have w227212 : Θ ≤ Θ ^ j := le_self_pow₀ hΘ (by omega)
  have hcj : c ≤ c * j := Nat.le_mul_of_pos_right c hj
  refine ⟨v426013.w924820 hx hcj s.w370779, { s.step with
      ge := s.step.ge.trans w227212
      pow_le := by rw [← pow_mul, mul_comm]; exact s.step.pow_le
      names := hM
      eta := s.step.eta.trans w227212
      w370372 := s.step.w370372.trans w227212
      hT := s.step.hT.trans w227212 }, s.w625377, s.w183412.trans w227212, s.w890138, s.w551512, s.w370372, s.hT, ?_⟩
  have : (c : ℝ) ≤ ((c * j : ℕ) : ℝ) := Nat.cast_le.mpr hcj
  nlinarith [s.w731378]

structure w564646 (w : w883580.w178017) (sc : w816080) (h η β : ℝ) (r : ℕ) (Φ : Type) [Fintype Φ] [DecidableEq Φ]
    (w914655 : Φ × Fin (r + 1) → w189047) (k₀ : ℤ) (e e₂ : ℕ) (D R o S Λ em lo U δ δ₁ : ℝ) where
  u : w889322 w (Box fun _ : w386538 Φ β r => 2 ^ e)
  rat : v542217 u R D o
  mod : v974137 u S Λ em
  abv : w648824.w974681 sc (fun x : w386538 Φ β r => (w459410 (β := β) h η w914655 x).w321324 h η) u lo U δ
  upper : ∀ ζ : ∀ x : w386538 Φ β r, w551197 w sc (2 ^ e₂) ((w053920 (β := β) h η k₀ x).w321324 h η), (∀ x, w648824.w464626 (ζ x)) →
    Le w961946 u (w889322.v361912 fun x => (ζ x).tow889322) (δ₁ * Real.sqrt (Fintype.card (w386538 Φ β r)))

structure w045493 (w : w883580.w178017) (sc : w816080) (h η : ℝ) (σ : Type) [Fintype σ] [DecidableEq σ] (θ : ℝ≥0)
    (K P : σ → w189047) (e ex e₃ : ℕ) (D R o ε S Λ em lo U δ δ₁ : ℝ) where
  st : v568754 w sc h η (Sum.elim (w391350 θ K) P) (Sum.elim (fun _ : σ => 2 ^ e) (fun _ : σ => 2 ^ ex)) D R o ε
  mod : v974137 st.y S Λ em
  w403448 : ∀ (w935852 : σ → ℕ) [∀ i, NeZero (w935852 i)], (∀ i, ((2 ^ ex : ℕ) : ℝ) * sc.T ^ 10 ≤ w935852 i) →
    (∀ i, lo ≤ Real.log (w935852 i) ∧ Real.log (w935852 i) ≤ U) → ∀ J : ∀ i, w.w514595 sc (w935852 i) (w858600 h η P i),
      Le w571212 (w889322.v361912 fun i => (J i).tow223076.tow889322) st.y (δ * Real.sqrt (Fintype.card σ))
  upper : ∀ w748354 : ∀ i, w551197 w sc (2 ^ e₃) (w858600 h η P i), (∀ i, w648824.w464626 (w748354 i)) →
    Le w612134 st.y (w889322.v361912 fun i => (w748354 i).tow889322) (δ₁ * Real.sqrt (Fintype.card σ))

end w920300.v468098.w167928
