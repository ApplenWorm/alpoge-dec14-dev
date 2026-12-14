import P.M41451
import P.M78981

set_option autoImplicit false

noncomputable section
namespace w228282.w240050
open Matrix Complex w810138

variable {g r : ℕ}

theorem w913179 (M : ℕ) (k : w247873 g r M) : w438055 M fun T => co M T k := by
  let a : Fin g → ℚ := fun j => -(((k.2 (.inr j) : ℕ) : ℚ) / M)
  let b : Fin g → ℚ := fun j => ((k.2 (.inl j) : ℕ) : ℚ) / M
  refine ⟨fun j => ((k.2 (.inr j) : ℕ) : ℤ), fun j => k.1.elim 0 fun p => if j = p.1.1 ∨ j = p.1.2 then 1 else 0,
    fun n => ex ((∑ j, (n j + a j) * b j - (∑ j, a j * b j) / 2 : ℚ) : ℂ), fun j => ?_, fun n => ?_,
    fun T => tsum_congr fun n => ?_⟩
  · rcases k with ⟨_ | p, c⟩
    · exact Or.inl rfl
    · simp only [Option.elim]
      split_ifs <;> simp
  · dsimp only
    generalize (∑ j, (n j + a j) * b j - (∑ j, a j * b j) / 2 : ℚ) = x
    rw [ex, Complex.norm_exp]
    simp
  · have key : ∀ u u' : Fin (g + r) → ℂ, u = u' → ∀ x y z : ℂ, x - y = z →
        ex (u ⬝ᵥ T *ᵥ u / 2 + x - y) = ex z * exp (2 * Real.pi * I * (u' ⬝ᵥ T *ᵥ u' / 2)) := by
      rintro u _ rfl x y _ rfl
      rw [ex, ex, ← Complex.exp_add]
      congr 1
      ring
    refine key _ _ (funext fun j => ?_) _ _ _ ?_
    · induction j using Fin.addCases with
      | left i => simp [w916375, sub_eq_add_neg]
      | right j =>
        rcases k with ⟨_ | p, c⟩
        · simp [w916375]
        · simp only [w916375, Fin.addCases_right, Sum.elim_inr, Option.elim]
          split_ifs <;> simp
    · simp [a, b, dotProduct, Fin.sum_univ_add]

theorem w313223 {c : ℝ} {T : w300491 (g + r)} (h : w869835 c T) : w347849 c (1 + g * (1 + g) + g) T := by
  obtain ⟨h0, ⟨h1, h2, h3, h4, h5⟩, w911673, h7⟩ := h
  have w586492 : (0 : ℝ) ≤ g := Nat.cast_nonneg g
  have g1 : (0 : ℝ) ≤ g * (1 + g) := by positivity
  have hV : ∀ a j, |(((v918804 T).map im)⁻¹ * (w476996 T).map im) a j| ≤ 1 := fun a j => by
    simpa [w340883] using w911673 (.inr a) j
  have w942729 : ∀ (x y : Fin g → ℝ) (B : ℝ), (∀ a, |x a| ≤ 1) → (∀ a, |y a| ≤ B) → |∑ a, x a * y a| ≤ g * B := by
    intro x y B hx hy
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    simpa using Finset.sum_le_sum (s := Finset.univ) fun a _ => (abs_mul (x a) (y a)).le.trans
      ((mul_le_of_le_one_left (abs_nonneg _) (hx a)).trans (hy a))
  have hz : ∀ a j, |(w476996 T a j).re| ≤ 1 + g := fun a j => by
    have w747348 : |(w476996 T a j).re - ∑ b, (v918804 T a b).re * (((v918804 T).map im)⁻¹ * (w476996 T).map im) b j| ≤ 1 :=
      w911673 (.inl a) j
    have w583709 := abs_le.1 (w942729 _ _ 1 (fun b => (h5 a b).trans (by norm_num)) fun b => hV b j)
    rw [abs_le] at w747348 ⊢
    constructor <;> linarith [w747348.1, w747348.2, w583709.1, w583709.2]
  refine ⟨h0.1, fun a b => ?_, h2, h3, h4, _, hV, fun a j => ?_⟩
  · induction a using Fin.addCases with
    | left a =>
      induction b using Fin.addCases with
      | left b => exact (h5 a b).trans (by linarith)
      | right j => exact (hz a j).trans (by linarith)
    | right i =>
      induction b using Fin.addCases with
      | left b =>
        rw [h0.1.apply]
        exact (hz b i).trans (by linarith)
      | right j =>
        have e : (w833695 T i j).re = (T (Fin.natAdd g i) (Fin.natAdd g j)).re +
            2⁻¹ * (∑ a, w340883 T (.inr a) i * (w476996 T a j).re + ∑ a, w340883 T (.inr a) j * (w476996 T a i).re) := by
          simp [w833695, v708981, Matrix.mul_apply, toRows₂, mul_comm, mul_add]
        have w747348 := abs_le.1 (h7 i j)
        have w583709 := abs_le.1 (w942729 _ _ _ (fun a => w911673 (.inr a) i) fun a => hz a j)
        have w462446 := abs_le.1 (w942729 _ _ _ (fun a => w911673 (.inr a) j) fun a => hz a i)
        rw [abs_le]
        constructor <;> linarith [w747348.1, w747348.2, w583709.1, w583709.2, w462446.1, w462446.2]
  · have := mul_nonsing_inv_cancel_left ((v918804 T).map im) ((w476996 T).map im)
      ((isUnit_iff_isUnit_det _).1 h1.2.isUnit)
    exact (congrFun (congrFun this a) j).symm

theorem w491284 (h0 : w810138.v028199.w239087) (hch : w810138.v028199.w831040) (ha : w810138.v028199.w787185) : w270554 := by
  intro g r M δ c ε ι L κ β _ _ _ _ hM hc hε
  obtain ⟨C, hC⟩ := w803029 h0 hch ha M hM δ ι L κ β (co M) (w913179 M) hε hc
    (show (0 : ℝ) ≤ 1 + g * (1 + g) + g by positivity)
  refine ⟨C, fun X S v f R hX h1 h2 hS hA hcard => ?_⟩
  obtain ⟨p, hp, p', hp', hG⟩ := hC X S v f R hX h1 h2 (fun p hp => ⟨w313223 (hS p hp).1, (hS p hp).2⟩) hA hcard
  obtain ⟨T, d, a1, a2, a3, w560602, w531508, w142267, a7⟩ := w308778 hG (show 0 < c * c / (g + 1) by positivity)
  refine ⟨p, hp, p', hp', T, d, ⟨fun q => a1 q.1 q.2, fun t ht => ⟨(a7 t ht).1, (a7 t ht).1.submatrix _, ?_⟩⟩,
    a2, a3, w560602, w531508, w142267, fun t ht => (a7 t ht).2.2⟩
  obtain ⟨-, w583709, -, w810668, -⟩ := (hS p hp).1.2.1
  refine w810138.v028199.w327495 (τ := v918804 p) (mul_pos hc hc) (fun m => le_trans ?_ (w810668 m))
    ((a7 t ht).1.submatrix _) fun a b => (a7 t ht).2.1 _ _
  rw [mul_assoc, Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun a _ =>
    mul_le_mul_of_nonneg_right (w583709 a) (sq_nonneg _)) hc.le

end w228282.w240050
