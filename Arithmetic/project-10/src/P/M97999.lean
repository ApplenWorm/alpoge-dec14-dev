module

public import P.M44771
public import P.M71103

@[expose] public section

open MeasureTheory
open scoped BigOperators
noncomputable section
namespace w357961
namespace w529903
open v746865 v747052.Sub Matrix
open w903466 (w530770 w044525)
variable {A : v746865} (d : v622112 A) {ι ι' κ : Type} [Fintype ι] [Fintype ι'] [Fintype κ]

theorem w132699 {S : A.M.Sub ι} {V : A.M.Sub ι'} (hS : A.v968609 S) (hV : A.v968609 V) (t : Matrix κ ι ℚ)
    {g : Matrix ι ι' ℚ} (hg : w027489 g 1) (h : (V.map g : A.M.Sub ι) ≤ S) {x : ℚ} (hx : 1 ≤ |x|) :
    d.w921249 (w550236 S V) (fromCols t (x • (t * g))) ≤ d.w921249 S t + w322504.w553964 V * Real.log |(x : ℝ)| +
      4 * w894435 (2 * Fintype.card ι + Fintype.card ι') := by
  classical
  have le : V.map (t * g) ≤ S.map t := (v747052.Sub.v708928 t g V).ge.trans (v146988 t h)
  have add := v454453 d hS (w999643 hS hV) (t := t) (t' := fromCols t (t * g)) (g := fromCols 1 g) one_pos
    (by rintro k (i | i); exacts [w999214 k i, hg k i])
    (by rw [w182493, v747052.Sub.v117787]; exact sup_le le_rfl h)
    (by rw [mul_fromCols, Matrix.mul_one, sub_self, v306500]; exact le_top)
    (by rw [w182493, sup_eq_left.2 le])
  have raise := v081207 d hS hV le hx
  have := w818903 (show Fintype.card ι + Fintype.card ι' ≤ 2 * Fintype.card ι + Fintype.card ι' by omega)
  rw [Real.log_one, mul_zero, add_zero, Fintype.card_sum, ← add_assoc, ← two_mul] at add
  linarith

theorem w029918 (e : ι ≃ ι') {S : A.M.Sub ι} (hS : A.v968609 S) (t : Matrix κ ι' ℚ) :
    d.w921249 (v639631 e S) t = d.w921249 S (t.submatrix id e) := by
  rw [← d.w135930 e (Equiv.refl κ) hS]
  congr 1
  ext k i
  simp

def w637687 (n : ℕ) : Fin n ⊕ Unit ≃ Fin (n + 1) where
  toFun := Sum.elim Fin.castSucc fun _ => Fin.last n
  invFun := Fin.lastCases (.inr ()) .inl
  left_inv := by rintro (i | i) <;> simp
  right_inv i := by cases i using Fin.lastCases <;> simp

abbrev w719260 (U : ℕ → A.M.Sub Unit) (n : ℕ) : A.M.Sub (Fin (n + 1)) := w904492.w264436 fun i => U i
def row (r : ℕ → ℚ) (n : ℕ) : Matrix Unit (Fin (n + 1)) ℚ := fun _ i => r i

variable {U : ℕ → A.M.Sub Unit} {r : ℕ → ℚ} {x : ℚ}

theorem w841647 (hU : A.v968609 (U 0)) (hr : r 0 ≠ 0) :
    d.w921249 (w719260 U 0) (row r 0) = w322504.w553964 (U 0) * Real.log |(r 0 : ℝ)| := by
  have e₁ : w719260 U 0 = v639631 (Equiv.ofUnique Unit (Fin 1)) (U 0) := w998530 fun y => by
    rw [w380618, w805911, Fin.forall_fin_one]; rfl
  have e₂ : (row r 0).submatrix id (Equiv.ofUnique Unit (Fin 1)) = r 0 • 1 := by
    ext k i; simp [row]
  rw [e₁, w029918 d _ hU, e₂, d.w372065 hU _ hr, d.w092019 hU, v747052.Sub.v117787, zero_add]

theorem w329551 (hU : ∀ i, A.v968609 (U i)) (anti : Antitone U) (hr : ∀ i, r (i + 1) = x * r i)
    (hx : 1 ≤ |x|) (n : ℕ) : d.w921249 (w719260 U (n + 1)) (row r (n + 1)) ≤ d.w921249 (w719260 U n) (row r n) +
      w322504.w553964 (U (n + 1)) * Real.log |(x : ℝ)| + 4 * w894435 (2 * (n + 1) + 1) := by
  let g : Matrix (Fin (n + 1)) Unit ℚ := Matrix.of fun i _ => if i = Fin.last n then 1 else 0
  have hT : A.v968609 (w719260 U n) := w739496 fun _ => hU _
  have e₁ : w719260 U (n + 1) = v639631 (w637687 (n + 1)) (w550236 (w719260 U n) (U (n + 1))) := w998530 fun y => by
    rw [w380618, w805911, w509559, w380618, Fin.forall_fin_succ']; rfl
  have e₂ : (row r (n + 1)).submatrix id (w637687 (n + 1)) = fromCols (row r n) (x • (row r n * g)) := by
    ext k (i | i) <;> simp [row, w637687, g, mul_apply, hr]
  have hg : w027489 g 1 := fun k i => by simp only [g, of_apply]; split_ifs <;> simp
  have le : (U (n + 1)).map g ≤ w719260 U n := by
    rintro _ ⟨u, hu, rfl⟩
    refine w380618.2 fun j => ?_
    by_cases h : j = Fin.last n
    · have : (fun _ : Unit => v089970 A.M.W g u j) = u := by ext; simp [w830422, g, h]
      rw [this, h]
      exact anti n.le_succ hu
    · have : (fun _ : Unit => v089970 A.M.W g u j) = 0 := by ext; simp [w830422, g, h]
      rw [this]
      exact (U j).1.zero_mem
  have := w132699 d hT (hU (n + 1)) (row r n) hg le hx
  rwa [Fintype.card_fin, Fintype.card_unit, ← e₂, ← w029918 d _ (w999643 hT (hU _)), ← e₁] at this

theorem w210744 (hU : ∀ i, A.v968609 (U i)) (anti : Antitone U) (hr₀ : r 0 ≠ 0) (hr : ∀ i, r (i + 1) = x * r i)
    (hx : 1 ≤ |x|) (n : ℕ) : d.w921249 (w719260 U n) (row r n) ≤ w322504.w553964 (U 0) * Real.log |(r 0 : ℝ)| +
      (∑ i ∈ Finset.range n, w322504.w553964 (U (i + 1))) * Real.log |(x : ℝ)| + n * (4 * w894435 (2 * n + 1)) := by
  induction n with
  | zero => simp [w841647 d (hU 0) hr₀]
  | succ n ih =>
    have step := w329551 d hU anti hr hx n
    have mono := mul_le_mul_of_nonneg_left (w818903 (show 2 * n + 1 ≤ 2 * (n + 1) + 1 by omega)) n.cast_nonneg
    rw [Finset.sum_range_succ, Nat.cast_succ]
    linarith

theorem w545664 {z : A.M.F} {R : ℕ} (hz : w904492.w327685 z R) :
    ∑ i ∈ Finset.range (2 * R), w322504.w553964 (z.step (((i + 1 : ℕ) : ℝ) - R)) = R + z.v463997 := by
  have high : ∀ a > (R : ℝ), z.step a = ⊥ := fun a ha => by
    have : (R : ℤ) + 1 ≤ ⌈a⌉ := Int.lt_ceil.2 (by exact_mod_cast ha)
    rw [hz.1 a, ← le_bot_iff, ← hz.2.2]
    exact z.anti (by exact_mod_cast this)
  have w721853 := w560912.w727992 R.cast_nonneg hz.2.1 high (w560912.const 1)
  have w497879 := intervalIntegral.sum_integral_adjacent_intervals (μ := volume) (n := 2 * R)
    (a := fun k => (k : ℝ) - R) (f := fun a => w530770 (w560912.v777704 (z.step a)) (w560912.const 1))
    fun k _ => w560912.w864124 _ _ _ _
  have w189907 : ∀ k : ℕ, ∫ a in ((k : ℝ) - R)..((k + 1 : ℕ) - R), w530770 (w560912.v777704 (z.step a)) (w560912.const 1) =
      w322504.w553964 (z.step (((k + 1 : ℕ) : ℝ) - R)) := fun k => by
    rw [intervalIntegral.integral_of_le (by push_cast; linarith),
      setIntegral_congr_fun (g := fun _ => w322504.w553964 (z.step (((k + 1 : ℕ) : ℝ) - R))) measurableSet_Ioc]
    · simp
    · intro a ha
      have : ⌈a⌉ = (k + 1 : ℕ) - R := Int.ceil_eq_iff.2 (by push_cast at ha ⊢; exact ⟨by linarith [ha.1], ha.2⟩)
      simp only [w044525 _ (w560912.const 1), w560912.w120078, w560912.w489059, one_mul]
      rw [hz.1 a, this, Int.cast_sub, Int.cast_natCast, Int.cast_natCast, w322504.w230914]
  have mass : v296260 (A.M.Sub Unit) = 1 := A.mass
  simp only [w189907] at w497879
  rw [w044525, w560912.w120078, w560912.w727818, mass] at w721853
  rw [w497879, Nat.cast_zero, zero_sub, Nat.cast_mul, Nat.cast_two, two_mul, add_sub_cancel_right]
  linarith

theorem w716618 (R : ℕ) : (2 * R : ℕ) * (4 * w894435 (2 * (2 * R) + 1)) ≤ 160 * (R : ℝ) ^ 2 * Real.log (2 * R) := by
  rcases R.eq_zero_or_pos with rfl | hR
  · simp
  have h : (1 : ℝ) ≤ R := by exact_mod_cast hR
  have h₁ : Real.log (2 * (4 * R + 1)) ≤ 4 * Real.log (2 * R) := by
    have : (R : ℝ) ≤ R ^ 4 := le_self_pow₀ h (by norm_num)
    calc Real.log (2 * (4 * R + 1)) ≤ Real.log ((2 * R) ^ 4) := Real.log_le_log (by positivity) (by linarith)
      _ = 4 * Real.log (2 * R) := by rw [Real.log_pow]; norm_num
  have h₂ : 0 ≤ Real.log (2 * R) := Real.log_nonneg (by linarith)
  have h₃ : w894435 (2 * (2 * R) + 1) ≤ 5 * R * (4 * Real.log (2 * R)) := by
    have : ((2 * (2 * R) + 1 : ℕ) : ℝ) = 4 * R + 1 := by push_cast; ring
    rw [w894435, this]
    exact mul_le_mul (by linarith) h₁ (Real.log_nonneg (by linarith)) (by positivity)
  push_cast
  nlinarith

theorem w224457 {z : A.M.F} {R : ℕ} (hfin : A.w152852 z) (hz : w904492.w327685 z R) (hx : 1 ≤ |x|) :
    d.w921249 (w258429 z R) (w872344 x R) ≤ z.v463997 * Real.log |(x : ℝ)| + 160 * R ^ 2 * Real.log (2 * R) := by
  have hx₀ : x ≠ 0 := by rintro rfl; norm_num at hx
  have := w210744 d (U := fun i => z.step ((i : ℝ) - R)) (r := fun i => x ^ ((i : ℤ) - R))
    (fun _ => hfin.2 _) (fun i j h => z.anti (sub_le_sub_right (Nat.cast_le.2 h) _)) (zpow_ne_zero _ hx₀)
    (fun i => by rw [Nat.cast_succ, add_sub_right_comm, zpow_add_one₀ hx₀, mul_comm]) hx (2 * R)
  have mass : w322504.w553964 (⊤ : A.M.Sub Unit) = 1 := A.mass
  have w194281 := w716618 R
  simp only [Nat.cast_zero, zero_sub, hz.2.1, mass, w545664 hz, Rat.cast_zpow, abs_zpow, Real.log_zpow,
    Int.cast_neg, Int.cast_natCast] at this
  change d.w921249 (w258429 z R) (w872344 x R) ≤ _ at this
  linarith

theorem w028186 {z : A.M.F} {R : ℕ} (hz : w904492.w327685 z R) (hx : x ≠ 0) :
    ((w258429 z R).map (w872344 x R) : A.M.Sub Unit) = ⊤ := by
  refine top_le_iff.1 fun y _ => ⟨Pi.single 0 (x ^ (R : ℤ) • y ()), w380618.2 fun j => ?_, ?_⟩
  · by_cases h : j = 0
    · simp only [h, Fin.val_zero, Nat.cast_zero, zero_sub, hz.2.1]
      exact v900321 _
    · rw [Pi.single_eq_of_ne h]
      exact Submodule.zero_mem _
  · ext k
    rw [w830422, Finset.sum_eq_single 0 (fun j _ h => by rw [Pi.single_eq_of_ne h, smul_zero]) (by simp)]
    simp [w872344, smul_smul, hx]

end w529903
end w357961
