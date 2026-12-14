module

public import P.M46990

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section

namespace w357961.w075803.w550942
open w903466 w080701

section Windows
variable {η x : ℝ}

theorem w970058 (hη : η < 1 / 4) (hx : 0 < x) : 0 < lo η x := by unfold lo; nlinarith

theorem w761320 (hη : 0 < η) (hx : 0 < x) : lo η x ≤ v579514 η x := by unfold lo v579514; nlinarith

theorem w837667 (hη : 0 < η) (w018422 : η < 1 / 4) : 0 ≤ v489123 η := by unfold v489123; exact Real.log_nonneg ((le_div_iff₀ (by linarith)).2 (by linarith))

theorem w792739 (hη : 0 < η) (w018422 : η < 1 / 4) : Real.exp (v489123 η) ≤ 1 + η := by
  unfold v489123; rw [Real.exp_log (div_pos (by linarith) (by linarith)), div_le_iff₀ (by linarith)]; nlinarith

theorem w935849 (hη : 0 < η) (w018422 : η < 1 / 4) : v489123 η ≤ 1 := by linarith [Real.add_one_le_exp (v489123 η), w792739 hη w018422]

theorem w322425 (hη : 0 < η) (w018422 : η < 1 / 4) (hx : 0 < x) :
    v579514 η x - lo η x ≤ (1 + η) * lo η x * v489123 η := by
  have hlo := w970058 w018422 hx
  have hw := w837667 hη w018422
  have hr : v579514 η x = lo η x * Real.exp (v489123 η) := by
    unfold lo v579514 v489123
    rw [Real.exp_log (div_pos (by linarith) (by linarith))]; field_simp
    exact (div_self (show (0 : ℝ) < 4 - η by linarith).ne').symm
  have he := Real.exp_pos (v489123 η)
  have h := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (-v489123 η)) he.le
  rw [Real.exp_neg, mul_inv_cancel₀ he.ne'] at h
  have key : Real.exp (v489123 η) - 1 ≤ Real.exp (v489123 η) * v489123 η := by nlinarith
  rw [hr]; nlinarith [mul_le_mul_of_nonneg_left key hlo.le,
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (w792739 hη w018422) hw) hlo.le]
end Windows

theorem w864979 {L : Type*} [w694147 L] (x : w560912 L) (A : ℝ≥0)
    (int : Integrable (fun t : ℝ => t ^ (2 * 2)) x.v008408) :
    (A * dist x (x.v311397 A)) ^ 2 ≤ ∫ t, t ^ (2 * 2) ∂x.v008408 := by
  rw [mul_pow, w560912.w387374, ← integral_const_mul]
  refine integral_mono_of_nonneg (ae_of_all _ fun t => by positivity) int (ae_of_all _ fun t => ?_)
  show (A : ℝ) ^ 2 * max (|t| - A) 0 ^ 2 ≤ t ^ (2 * 2)
  have key : (A : ℝ) * max (|t| - A) 0 ≤ |t| ^ 2 := by
    rcases le_total (|t| - (A : ℝ)) 0 with h | h
    · rw [max_eq_right h, mul_zero]; positivity
    · rw [max_eq_left h]; nlinarith [abs_nonneg t]
  have := pow_le_pow_left₀ (mul_nonneg A.2 (le_max_right _ _)) key 2
  rw [show t ^ (2 * 2) = (|t| ^ 2) ^ 2 by rw [sq_abs]; ring, ← mul_pow]; exact this

variable {n : ℕ} {η : ℝ} {Λ : Finset ℝ} {σ : Type}

def w946033 (η : ℝ) (Λ : Finset ℝ) (a : σ × Fin n → ℝ≥0) (q : σ × Λ × Fin n) : ℝ≥0 :=
  a (q.1, q.2.2) * (lo η q.2.1).toNNReal

theorem w191072 (a b : σ × Fin n → ℝ≥0) : w946033 η Λ (a + b) = w946033 η Λ a + w946033 η Λ b := by
  funext q; simp only [w946033, Pi.add_apply, add_mul]

theorem w131118 (t : ℝ≥0) (a : σ × Fin n → ℝ≥0) : w946033 η Λ (t • a) = t • w946033 η Λ a := by
  funext q; simp only [w946033, Pi.smul_apply, smul_eq_mul, mul_assoc]

theorem w389800 (a : σ × Fin n → ℝ≥0) (α : σ) (l : Λ) (m : ℕ) :
    w499190 (fun j => w946033 η Λ a (α, l, j)) m = w499190 (fun j => a (α, j)) m * (lo η l).toNNReal := by
  unfold w499190 w946033; rw [Finset.sum_mul]
  exact Finset.sum_congr rfl fun j _ => by split_ifs <;> simp

theorem w104780 (hη : η < 1 / 4) (hl : ∀ x ∈ Λ, 0 < x) (l : Λ) : ((lo η l).toNNReal : ℝ) = lo η l := by
  rw [Real.coe_toNNReal]; exact (w970058 hη (hl _ l.2)).le

theorem w590307 {l : ℝ≥0} (hη : 0 < η) (hl : ∀ x ∈ Λ, 0 < x ∧ v579514 η x ≤ l) (a : σ × Fin n → ℝ≥0) (α : σ)
    (x : Λ) : ∑ j, w946033 η Λ a (α, x, j) ≤ l * ∑ j, a (α, j) := by
  have hlo : (lo η x).toNNReal ≤ l :=
    Real.toNNReal_le_iff_le_coe.2 ((w761320 hη (hl x x.2).1).trans (hl x x.2).2)
  simp only [w946033, ← Finset.sum_mul, mul_comm l]
  exact mul_le_mul_of_nonneg_left hlo (by positivity)

theorem w618323 [Fintype σ] [DecidableEq σ] (hη : η < 1 / 4) (hl : ∀ x ∈ Λ, 0 < x) (a b : σ × Fin n → ℝ≥0) :
    ∑ α, ∑ l : Λ, ∑ j : Fin n, ∑ j' : Fin n,
      (w946033 η Λ a (α, l, j) * w946033 η Λ b (α, l, j') : ℝ) * (min (j : ℕ) j' + 1) * v489123 η =
    ∑ x, ∑ y, (a x : ℝ) * v376252 σ n (∑ x ∈ Λ, lo η x ^ 2 * v489123 η) x y * b y := by
  conv_rhs =>
    simp only [Fintype.sum_prod_type, v376252, mul_ite, ite_mul, mul_zero, zero_mul, Finset.sum_ite_irrel,
      Finset.sum_const_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    rw [← Finset.sum_coe_sort Λ]
    simp only [Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j' _ => Finset.sum_congr rfl fun l _ => ?_
  simp only [w946033, NNReal.coe_mul, w104780 hη hl]; push_cast; ring

theorem w070413 (hη : η < 1 / 4) (hl : ∀ x ∈ Λ, 0 < x) (a : Unit × Fin n → ℝ≥0) :
    ∑ l : Λ, ∑ j : Fin n, (w946033 η Λ a ((), l, j) : ℝ) * (j + 1) * v489123 η =
      v296260 n (∑ x ∈ Λ, lo η x * v489123 η) fun j => a ((), j) := by
  unfold v296260; rw [← Finset.sum_coe_sort Λ]; simp only [Finset.mul_sum]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => ?_
  simp only [w946033, NNReal.coe_mul, w104780 hη hl]; ring

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : w080701.w630197 p}

theorem w172087 [Fintype σ] (𝒥 : w080701.w090445 W n η Λ) (E : σ → w131897 → ZMod (p ^ n)) (a : σ × Fin n → ℝ≥0) :
    w158275 𝒥 E a = 𝒥.comb E (w946033 η Λ a) := rfl

theorem w870895 (𝒥 : w080701.w090445 W n η Λ) (l : ℝ≥0) (hη : 0 < η ∧ η < 1 / 4) (hl : ∀ x ∈ Λ, 0 < x ∧ v579514 η x ≤ l) :
    w216828 (w158275 𝒥) (∑ x ∈ Λ, lo η x ^ 2 * v489123 η) (∑ x ∈ Λ, lo η x * v489123 η) l where
  add E a b hE := by simp only [w172087, w191072]; exact 𝒥.w952185 E _ _ hE
  smul E t a hE := by simp only [w172087, w131118]; exact 𝒥.w872667 E t _ hE
  gram E a b hE := (𝒥.gram E (w946033 η Λ a) (w946033 η Λ b) hE).trans
    (w618323 hη.2 (fun x hx => (hl x hx).1) a b)
  sub E i a hE h := by
    rw [w172087, w172087]
    exact 𝒥.sub E i (w946033 η Λ a) hE fun q hq => by simp [w946033, h (q.1, q.2.2) hq]
  w163620 E a g hE := 𝒥.w163620 E (w946033 η Λ a) g hE
  w381272 E a α γ β χ w713276 hβ hE h := by
    rcases hβ with ⟨u, rfl⟩
    have key : ∀ (x : Λ) (m : ℕ),
        w499190 (fun j => w946033 η Λ a (α, x, j)) m ≤ w499190 (fun j => w946033 η Λ a (γ, x, j)) m := fun x m => by
      rw [w389800, w389800]; exact mul_le_mul_of_nonneg_right (h m) (by positivity)
    simpa [w172087] using 𝒥.w381272 E (w946033 η Λ a) α γ u χ 0 w713276 hE key
  w215577 E Z f a hE w512847 h := by
    refine 𝒥.w215577 E Z f (w946033 η Λ a) l hE w512847 fun x => ?_
    exact (w590307 hη.1 hl a () x).trans (by simpa using mul_le_mul_of_nonneg_left h (by positivity))
  mod E E' a hE w745764 := 𝒥.w150450 E E' (w946033 η Λ a) (l * ∑ j, a ((), j)) hE w745764 (w590307 hη.1 hl a ())
  w150208 E Z a hE w512847 := by
    simp only [w501155, one_smul]
    exact (𝒥.w444638 E Z (w946033 η Λ a) hE w512847).trans (w070413 hη.2 (fun x hx => (hl x hx).1) a)
  w035550 E a hE := 𝒥.w035550 E (w946033 η Λ a) hE
  prod E Z a b y y' hE w512847 hy hy' := 𝒥.prod E Z (w946033 η Λ a) (w946033 η Λ b) y y' hE w512847 hy hy'
  mean E a hE := 𝒥.mean E (w946033 η Λ a) hE
  tail E a A hE := by
    obtain ⟨hint, hle⟩ := 𝒥.moment E (w946033 η Λ a) 2 hE
    refine (w864979 _ A hint).trans (hle.trans (le_of_eq ?_))
    norm_num [w172087, Nat.doubleFactorial]

end w357961.w075803.w550942
