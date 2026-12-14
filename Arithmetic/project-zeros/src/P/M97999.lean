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

theorem w132699 {S : A.M.Sub ι} {V : A.M.Sub ι'} (hS : A.v968609 S) (hV : A.v968609 V)
    (t : Matrix κ ι ℚ)
    {g : Matrix ι ι' ℚ} (hg : w027489 g 1) (h : (V.map g : A.M.Sub ι) ≤ S) {x : ℚ} (hx : 1 ≤ |x|) :
    d.w921249 (w550236 S V) (fromCols t (x • (t * g))) ≤ d.w921249 S t + w322504.w553964 V * Real.log |(x : ℝ)| +
      4 * w894435 (2 * Fintype.card ι + Fintype.card ι') := by
  classical
  have w939350 := w999643 hS hV
  have hle : (V.map (t * g) : A.M.Sub κ) ≤ S.map t := by
    rw [← v747052.Sub.v708928]; exact v747052.Sub.v146988 t h
  have h1 := v081207 d hS hV hle hx
  have h2 := w854813 d hS w939350 (t := t) (t' := fromCols t (t * g))
    (g := fromCols (1 : Matrix ι ι ℚ) g)
    (fun k j => by
      rcases j with i | i
      exacts [by simpa using w999214 k i, by simpa using hg k i])
    (by rw [v747052.Sub.w182493, v747052.Sub.v117787]; exact sup_le le_rfl h)
    (by rw [Matrix.mul_fromCols, Matrix.mul_one, sub_self, v747052.Sub.v306500]; exact le_top)
    (by rw [v747052.Sub.w182493]; exact sup_eq_left.2 hle)
  simp only [Fintype.card_sum, ← add_assoc, ← two_mul] at h2
  linarith [w818903 (Nat.add_le_add_right (Nat.le_mul_of_pos_left (Fintype.card ι) two_pos)
      (Fintype.card ι')),
    w075866 (2 * Fintype.card ι + Fintype.card ι')]
theorem w029918 (e : ι ≃ ι') {S : A.M.Sub ι} (hS : A.v968609 S) (t : Matrix κ ι' ℚ) :
    d.w921249 (v639631 e S) t = d.w921249 S (t.submatrix id e) := by
  simpa [Matrix.submatrix_submatrix] using d.w135930 e (Equiv.refl κ) hS (t.submatrix id e)
def w637687 (n : ℕ) : Fin n ⊕ Unit ≃ Fin (n + 1) where
  toFun := Sum.elim Fin.castSucc fun _ => Fin.last n
  invFun := Fin.lastCases (.inr ()) .inl
  left_inv := by rintro (i | i) <;> simp
  right_inv i := by cases i using Fin.lastCases <;> simp

abbrev w719260 (U : ℕ → A.M.Sub Unit) (n : ℕ) : A.M.Sub (Fin (n + 1)) := w904492.w264436 fun i => U i
def row (r : ℕ → ℚ) (n : ℕ) : Matrix Unit (Fin (n + 1)) ℚ := fun _ i => r i

private def w171551 (n : ℕ) : Matrix (Fin (n + 1)) Unit ℚ :=
  fun i _ => if i = Fin.last n then 1 else 0

variable {U : ℕ → A.M.Sub Unit} {r : ℕ → ℚ} {x : ℚ}

theorem w841647 (hU : A.v968609 (U 0)) (hr : r 0 ≠ 0) :
    d.w921249 (w719260 U 0) (row r 0) = w322504.w553964 (U 0) * Real.log |(r 0 : ℝ)| := by
  have e : w719260 U 0 = v639631 (Equiv.ofUnique Unit (Fin 1)) (U 0) := w998530 fun y => by
    rw [w380618, w805911]
    simp [Fin.forall_fin_one]
  have w908846 : (row r 0).submatrix id (Equiv.ofUnique Unit (Fin 1)) = r 0 • 1 := by ext; simp [row]
  rw [e, w029918 d _ hU, w908846, d.w372065 hU _ hr, d.w092019 hU, v747052.Sub.v117787, zero_add]
theorem w329551 (hU : ∀ i, A.v968609 (U i)) (anti : Antitone U) (hr : ∀ i, r (i + 1) = x * r i)
    (hx : 1 ≤ |x|) (n : ℕ) :
    d.w921249 (w719260 U (n + 1)) (row r (n + 1)) ≤ d.w921249 (w719260 U n) (row r n) +
      w322504.w553964 (U (n + 1)) * Real.log |(x : ℝ)| + 4 * w894435 (2 * (n + 1) + 1) := by
  classical
  have hS : A.v968609 (w719260 U n) := w739496 fun j => hU j
  have w063764 : w719260 U (n + 1) = v639631 (w637687 (n + 1)) (w550236 (w719260 U n) (U (n + 1))) := by
    refine w998530 fun y => ?_
    rw [w380618, Fin.forall_fin_succ', w805911]
    simp only [w550236, w509559, w380618]
    simp [w637687]
  have w908846 : (row r (n + 1)).submatrix id (w637687 (n + 1)) =
      fromCols (row r n) (x • (row r n * w171551 n)) := by
    ext _ (i | _) <;> simp [row, w637687, w171551, Matrix.mul_apply, hr]
  have hnorm : w027489 (w171551 n) 1 := fun i _ => by unfold w171551; split_ifs <;> simp
  have w428092 : ((U (n + 1)).map (w171551 n) : A.M.Sub (Fin (n + 1))) ≤ w719260 U n := by
    rintro _ ⟨v, w573381, rfl⟩
    refine w380618.2 fun j => ?_
    by_cases hj : j = Fin.last n
    · subst hj
      have e : (fun _ : Unit => v089970 A.M.W (w171551 n) v (Fin.last n)) = v :=
        funext fun u => by cases u; simp [w830422, w171551]
      rw [e]
      simpa using anti (Nat.le_succ n) w573381
    · have e : (fun _ : Unit => v089970 A.M.W (w171551 n) v j) = 0 :=
        funext fun u => by simp [w830422, w171551, hj]
      rw [e]
      exact Submodule.zero_mem _
  rw [w063764, w029918 d _ (w999643 hS (hU _)), w908846]
  have := w132699 d hS (hU (n + 1)) (row r n) hnorm w428092 hx
  simp only [Fintype.card_fin, Fintype.card_unit] at this
  exact this
theorem w210744 (hU : ∀ i, A.v968609 (U i)) (anti : Antitone U) (hr₀ : r 0 ≠ 0)
    (hr : ∀ i, r (i + 1) = x * r i)
    (hx : 1 ≤ |x|) (n : ℕ) : d.w921249 (w719260 U n) (row r n) ≤ w322504.w553964 (U 0) * Real.log |(r 0 : ℝ)| +
      (∑ i ∈ Finset.range n, w322504.w553964 (U (i + 1))) * Real.log |(x : ℝ)| +
      n * (4 * w894435 (2 * n + 1)) := by
  induction n with
  | zero => rw [w841647 d (hU 0) hr₀]; simp
  | succ n ih =>
    have step := w329551 d hU anti hr hx n
    have hm : (n : ℝ) * (4 * w894435 (2 * n + 1)) ≤ n * (4 * w894435 (2 * (n + 1) + 1)) := by
      have := w818903 (show 2 * n + 1 ≤ 2 * (n + 1) + 1 by omega)
      gcongr
    rw [Finset.sum_range_succ]
    push_cast at step hm ⊢
    nlinarith [step, ih, hm]
theorem w545664 {z : A.M.F} {R : ℕ} (hz : w904492.w327685 z R) :
    ∑ i ∈ Finset.range (2 * R), w322504.w553964 (z.step (((i + 1 : ℕ) : ℝ) - R)) = R + z.v463997 := by
  have h := hz.w499633
  rw [A.mass, mul_one] at h
  rw [← Finset.sum_range_reflect, add_comm (R : ℝ), h]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [Finset.mem_range] at hj
  congr 2
  rw [show 2 * R - 1 - j + 1 = 2 * R - j by omega, Nat.cast_sub hj.le]
  push_cast
  ring
theorem w716618 (R : ℕ) :
    (2 * R : ℕ) * (4 * w894435 (2 * (2 * R) + 1)) ≤ 160 * (R : ℝ) ^ 2 * Real.log (2 * R) := by
  rcases Nat.eq_zero_or_pos R with rfl | hR
  · simp
  have hR1 : (1 : ℝ) ≤ R := by exact_mod_cast hR
  unfold w894435
  push_cast
  have w262360 : 0 ≤ Real.log (2 * (2 * (2 * (R : ℝ)) + 1)) := Real.log_nonneg (by linarith)
  have hL : Real.log (2 * (2 * (2 * (R : ℝ)) + 1)) ≤ 4 * Real.log (2 * R) := by
    have e : 4 * Real.log (2 * (R : ℝ)) = Real.log ((2 * R) ^ 4) := by rw [Real.log_pow]; norm_num
    rw [e]
    refine Real.log_le_log (by positivity) ?_
    have h3 : (1 : ℝ) ≤ R ^ 3 := one_le_pow₀ hR1
    have h4 := mul_le_mul_of_nonneg_left h3 (by positivity : (0 : ℝ) ≤ R)
    nlinarith
  have key := mul_le_mul (show 2 * (2 * (R : ℝ)) + 1 ≤ 5 * R by linarith) hL w262360 (by positivity)
  have := mul_le_mul_of_nonneg_left key (by positivity : (0 : ℝ) ≤ 8 * R)
  nlinarith
theorem w224457 {z : A.M.F} {R : ℕ} (hfin : A.w152852 z) (hz : w904492.w327685 z R) (hx : 1 ≤ |x|) :
    d.w921249 (w258429 z R) (w872344 x R) ≤
      z.v463997 * Real.log |(x : ℝ)| + 160 * R ^ 2 * Real.log (2 * R) := by
  have hx0 : x ≠ 0 := by rintro rfl; norm_num at hx
  refine (w210744 d (U := fun i => z.step (((i : ℕ) : ℝ) - R))
    (r := fun i => x ^ ((i : ℤ) - R)) (fun i => hfin.2 _)
    (fun i j hij => z.anti (sub_le_sub_right (Nat.cast_le.2 hij) _)) (zpow_ne_zero _ hx0)
    (fun i => by
      rw [show ((i + 1 : ℕ) : ℤ) - R = ((i : ℤ) - R) + 1 by push_cast; ring, zpow_add_one₀ hx0,
        mul_comm])
    hx (2 * R)).trans ?_
  have h0 : w322504.w553964 (z.step (((0 : ℕ) : ℝ) - R)) = 1 := by
    rw [Nat.cast_zero, zero_sub, hz.2.1, w322504.w038050, A.mass]; simp
  have hl : Real.log |((x ^ (((0 : ℕ) : ℤ) - R) : ℚ) : ℝ)| = -R * Real.log |(x : ℝ)| := by
    rw [Rat.cast_zpow, abs_zpow, Real.log_zpow]; push_cast; ring
  rw [h0, hl, w545664 hz]
  linarith [w716618 R]
theorem w028186 {z : A.M.F} {R : ℕ} (hz : w904492.w327685 z R) (hx : x ≠ 0) :
    ((w258429 z R).map (w872344 x R) : A.M.Sub Unit) = ⊤ := by
  classical
  unfold v746865.w258429
  refine le_antisymm (fun _ _ => v900321 _) fun w _ => ?_
  refine v747052.Sub.v501117.2 ⟨fun i => if i = 0 then (x ^ (R : ℤ)) • w () else 0,
    w380618.2 fun j => ?_, ?_⟩
  · by_cases hj : j = 0
    · subst hj
      have e : (((0 : Fin (2 * R + 1)) : ℕ) : ℝ) - R = -R := by simp
      rw [e, hz.2.1]
      exact v900321 _
    · simp only [hj, ↓reduceIte]
      exact Submodule.zero_mem _
  · funext u
    cases u
    simp [w830422, w872344, smul_smul, inv_mul_cancel₀ (pow_ne_zero R hx)]
end w529903
end w357961
