import P.M36907
import P.M50779
import P.M08141

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w439130.w906888
open w357961 NumberField Module v896959

namespace w750358

variable {A : v746865} {F : Type} [Field F] [NumberField F] {ω : Basis (Fin (finrank ℚ F)) ℤ (𝓞 F)}
  {B : w585747 A F} {e : Basis (w209440 F) ℤ (𝓞 F × 𝓞 F)}

private theorem w822142 (m n : ℕ) (hn : 0 < n) :
    w894435 (m * (2 * n)) ≤ 2 * n * (w894435 m + m * (1 + Real.log n)) := by
  unfold w894435
  rcases m.eq_zero_or_pos with rfl | hm
  · simp
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have w463900 : Real.log (2 * ((m * (2 * n) : ℕ) : ℝ)) = Real.log 2 + Real.log (2 * m) + Real.log n := by
    push_cast
    rw [show (2 : ℝ) * (m * (2 * n)) = 2 * (2 * m) * n by ring, Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity)]
  rw [w463900]
  have h2 : Real.log 2 ≤ 1 := (Real.log_two_lt_d9.trans (by norm_num)).le
  have hmn : (0 : ℝ) ≤ m * n := by positivity
  push_cast
  nlinarith [mul_le_mul_of_nonneg_left h2 hmn]

private theorem w534464 (he : w814285 e) {ι κ : Type}
    (t : Matrix κ ι (𝓞 F)) {c : ℝ} (ht : ∀ k i, w168457 (t k i) ≤ c) (k : κ × w209440 F) (i : ι × w209440 F) :
    (w544267 e t k i).natAbs ≤ ⌈Real.exp (c + 8 * (1 + Real.log (finrank ℚ F)) ^ 2)⌉₊ := by
  have hh : house ((t k.1 i.1 : 𝓞 F) : F) ≤ Real.exp (w168457 (t k.1 i.1)) := by
    rw [w168457, Real.exp_log (by positivity)]
    exact le_max_right _ _
  have h := (w338589 e he t k i).trans
    (mul_le_mul_of_nonneg_left (hh.trans (Real.exp_le_exp.2 (ht k.1 i.1))) (Real.exp_pos _).le)
  rw [← Real.exp_add, add_comm (8 * _)] at h
  have h' : ((w544267 e t k i).natAbs : ℝ) ≤ ⌈Real.exp (c + 8 * (1 + Real.log (finrank ℚ F)) ^ 2)⌉₊ := by
    rw [Nat.cast_natAbs, Int.cast_abs]
    exact h.trans (Nat.le_ceil _)
  exact_mod_cast h'

private theorem w189765 {x : ℝ} (hx : 0 ≤ x) : Real.log (⌈Real.exp x⌉₊ : ℝ) ≤ x + Real.log 2 := by
  have h1 : (1 : ℝ) ≤ Real.exp x := Real.one_le_exp hx
  have hpos : (0 : ℝ) < ⌈Real.exp x⌉₊ := by exact_mod_cast Nat.ceil_pos.2 (by linarith)
  have hle : (⌈Real.exp x⌉₊ : ℝ) ≤ 2 * Real.exp x := by
    have := Nat.ceil_lt_add_one (zero_le_one.trans h1)
    linarith
  calc Real.log (⌈Real.exp x⌉₊ : ℝ) ≤ Real.log (2 * Real.exp x) := Real.log_le_log hpos hle
    _ = x + Real.log 2 := by rw [Real.log_mul two_ne_zero (Real.exp_pos x).ne', Real.log_exp, add_comm]

theorem w839992 (d : v622112 A) (w857491 : w145946 (ω := ω) B) (he : w814285 e) :
    w879090 (w911095 w857491.tow419459 e d he) := by
  intro ι κ _ _ t S c s hS hc ht
  set w721986 := w857491.tow419459
  have hD : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos (R := ℚ) (M := F)
  have hD' : (finrank ℚ F : ℝ≥0∞) ≠ 0 := by exact_mod_cast (Module.finrank_pos (R := ℚ) (M := F)).ne'
  set Y := w842399 w721986 e S
  have hY : A.v968609 Y := w405565 w721986 e hS
  have hsum := d.summable (w544267 e t) Y hY
  have hidx : ∀ ℓ, A.w546686 ℓ (w544267 e t) Y = 2 * ((finrank ℚ F : ℝ≥0∞) * B.w901952 ℓ t S) := fun ℓ => by
    rw [w330558, w388678 w857491]
  have hfin : ∀ ℓ, B.w901952 ℓ t S ≠ ∞ := fun ℓ htop => v746865.w892656 ℓ hsum (by
    rw [hidx, htop, ENNReal.mul_top hD', ENNReal.mul_top two_ne_zero])
  refine ⟨hfin, ?_⟩
  have w688553 : ∀ ℓ, A.w884184 ℓ (w544267 e t) Y = 2 * finrank ℚ F * (B.w901952 ℓ t S).toReal := fun ℓ => by
    rw [v746865.w868590, hidx, ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_ofNat,
      mul_assoc]
  have hs : ∑ ℓ ∈ s, Real.log ℓ * A.w884184 ℓ (w544267 e t) Y ≤ A.v918804 (w544267 e t) Y :=
    (v746865.w337974 hsum).sum_le_tsum s fun ℓ _ =>
      mul_nonneg (Real.log_natCast_nonneg _) ENNReal.toReal_nonneg
  have hs' : ∑ ℓ ∈ s, Real.log ℓ * A.w884184 ℓ (w544267 e t) Y =
      2 * finrank ℚ F * ∑ ℓ ∈ s, Real.log ℓ * (B.w901952 ℓ t S).toReal := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun ℓ _ => ?_
    rw [w688553]
    ring
  set x : ℝ := c + 8 * (1 + Real.log (finrank ℚ F)) ^ 2
  have hx : 0 ≤ x := by positivity
  have hq : ⌈Real.exp x⌉₊ ≠ 0 := (Nat.ceil_pos.2 (Real.exp_pos x)).ne'
  have hvol := w748890.w204477 d hY hq (w534464 he t ht)
  rw [v622112.w907786, ← w695420 w721986 e t S, ← w590100 w721986 e t S, w388026] at hvol
  have w463900 := w189765 hx
  have hl : Real.log 2 ≤ (1 + Real.log (finrank ℚ F)) ^ 2 := by
    have h2 : Real.log 2 ≤ 1 := (Real.log_two_lt_d9.trans (by norm_num)).le
    have h1 : 0 ≤ Real.log (finrank ℚ F) := Real.log_natCast_nonneg _
    nlinarith
  have w142431 : Real.log (⌈Real.exp x⌉₊ : ℝ) ≤ c + w155948 F := by
    unfold w155948
    linarith
  have hlg := w322504.w847496 (S.map (v341367 t) : B.M.Sub κ)
  have w728137 := mul_le_mul_of_nonneg_left w142431 (mul_nonneg (by positivity : (0 : ℝ) ≤ 2 * finrank ℚ F) hlg)
  have hcard : Fintype.card (ι × w209440 F) + Fintype.card (κ × w209440 F) =
      (Fintype.card ι + Fintype.card κ) * (2 * finrank ℚ F) := by
    simp only [Fintype.card_prod, Fintype.card_sum, Fintype.card_fin]
    ring
  have w575453 := w822142 (Fintype.card ι + Fintype.card κ) (finrank ℚ F) Module.finrank_pos
  rw [← hcard] at w575453
  push_cast at w575453
  simp only [w665183]
  set D : ℝ := (finrank ℚ F : ℝ)
  set σ := ∑ ℓ ∈ s, Real.log ℓ * (B.w901952 ℓ t S).toReal
  set R := w322504.w553964 (S.map (v341367 t) : B.M.Sub κ) * (c + w155948 F) +
      2 * (w894435 (Fintype.card ι + Fintype.card κ) + (Fintype.card ι + Fintype.card κ) * (1 + Real.log D))
  have key : 2 * D * (d.deg Y / (2 * D) - d.deg (w842399 w721986 e (S ⊓ v747052.Sub.v663963 (v341367 t) ⊥)) / (2 * D) -
      d.deg (w842399 w721986 e (S.map (v341367 t))) / (2 * D) + σ) ≤ 2 * D * R := by
    have e1 : 2 * D * (d.deg Y / (2 * D) - d.deg (w842399 w721986 e (S ⊓ v747052.Sub.v663963 (v341367 t) ⊥)) / (2 * D) -
        d.deg (w842399 w721986 e (S.map (v341367 t))) / (2 * D) + σ) = d.deg Y -
        d.deg (w842399 w721986 e (S ⊓ v747052.Sub.v663963 (v341367 t) ⊥)) -
        d.deg (w842399 w721986 e (S.map (v341367 t))) + 2 * D * σ := by
      field_simp
    rw [e1]
    have w316332 : 2 * D * R = 2 * D * w322504.w553964 (S.map (v341367 t) : B.M.Sub κ) * (c + w155948 F) +
        2 * (2 * D * (w894435 (Fintype.card ι + Fintype.card κ) +
          (Fintype.card ι + Fintype.card κ) * (1 + Real.log D))) := by
      ring
    rw [w316332]
    linarith
  exact le_of_mul_le_mul_left key (by positivity)

end w750358

end w439130.w906888
