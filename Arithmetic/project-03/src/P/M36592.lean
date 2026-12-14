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

theorem w970058 (hη : η < 1 / 4) (hx : 0 < x) : 0 < lo η x := mul_pos hx (by linarith)

theorem w761320 (hη : 0 < η) (hx : 0 < x) : lo η x ≤ v579514 η x := mul_le_mul_of_nonneg_left (by linarith) hx.le

theorem w837667 (hη : 0 < η) (w018422 : η < 1 / 4) : 0 ≤ v489123 η :=
  Real.log_nonneg ((one_le_div (by linarith)).2 (by linarith))

theorem w792739 (hη : 0 < η) (w018422 : η < 1 / 4) : Real.exp (v489123 η) ≤ 1 + η := by
  rw [v489123, Real.exp_log (div_pos (by linarith) (by linarith)), div_le_iff₀ (by linarith)]
  nlinarith

theorem w935849 (hη : 0 < η) (w018422 : η < 1 / 4) : v489123 η ≤ 1 := by
  linarith [Real.add_one_le_exp (v489123 η), w792739 hη w018422]

theorem w322425 (hη : 0 < η) (w018422 : η < 1 / 4) (hx : 0 < x) :
    v579514 η x - lo η x ≤ (1 + η) * lo η x * v489123 η := by
  have hl := w970058 w018422 hx
  have hw := w837667 hη w018422
  have ratio : v579514 η x = lo η x * Real.exp (v489123 η) := by
    rw [v489123, Real.exp_log (div_pos (by linarith) (by linarith)), lo, v579514, mul_assoc,
      mul_div_cancel₀ _ (by linarith)]
  have conv : Real.exp (v489123 η) - 1 ≤ Real.exp (v489123 η) * v489123 η := by
    have h := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (-v489123 η)) (Real.exp_pos (v489123 η)).le
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero] at h
    linarith
  have := mul_le_mul_of_nonneg_right (w792739 hη w018422) hw
  rw [ratio]
  nlinarith
end Windows

theorem w864979 {L : Type*} [w694147 L] (x : w560912 L) (A : ℝ≥0)
    (int : Integrable (fun t : ℝ => t ^ (2 * 2)) x.v008408) :
    (A * dist x (x.v311397 A)) ^ 2 ≤ ∫ t, t ^ (2 * 2) ∂x.v008408 := by
  rw [mul_pow, w560912.w387374, ← integral_const_mul]
  refine integral_mono_of_nonneg (ae_of_all _ fun t => by positivity) int (ae_of_all _ fun t => ?_)
  have hA : (0 : ℝ) ≤ A := A.2
  have h : A * max (|t| - A) 0 ≤ t ^ 2 := by
    rw [← sq_abs]
    rcases le_total (|t| - A) 0 with h | h
    · rw [max_eq_right h, mul_zero]
      positivity
    · rw [max_eq_left h]
      nlinarith [abs_nonneg t]
  have h0 : 0 ≤ A * max (|t| - A) 0 := by positivity
  dsimp only
  rw [← mul_pow, pow_mul]
  exact pow_le_pow_left₀ h0 h 2

variable {n : ℕ} {η : ℝ} {Λ : Finset ℝ} {σ : Type}

def w946033 (η : ℝ) (Λ : Finset ℝ) (a : σ × Fin n → ℝ≥0) (q : σ × Λ × Fin n) : ℝ≥0 :=
  a (q.1, q.2.2) * (lo η q.2.1).toNNReal

theorem w191072 (a b : σ × Fin n → ℝ≥0) : w946033 η Λ (a + b) = w946033 η Λ a + w946033 η Λ b :=
  funext fun _ => add_mul _ _ _

theorem w131118 (t : ℝ≥0) (a : σ × Fin n → ℝ≥0) : w946033 η Λ (t • a) = t • w946033 η Λ a :=
  funext fun _ => mul_assoc _ _ _

theorem w389800 (a : σ × Fin n → ℝ≥0) (α : σ) (l : Λ) (m : ℕ) :
    w499190 (fun j => w946033 η Λ a (α, l, j)) m = w499190 (fun j => a (α, j)) m * (lo η l).toNNReal := by
  simp only [w499190, w946033, Finset.sum_mul, ite_mul, zero_mul]

theorem w104780 (hη : η < 1 / 4) (hl : ∀ x ∈ Λ, 0 < x) (l : Λ) : ((lo η l).toNNReal : ℝ) = lo η l :=
  Real.coe_toNNReal _ (w970058 hη (hl l l.2)).le

theorem w590307 {l : ℝ≥0} (hη : 0 < η) (hl : ∀ x ∈ Λ, 0 < x ∧ v579514 η x ≤ l) (a : σ × Fin n → ℝ≥0) (α : σ)
    (x : Λ) : ∑ j, w946033 η Λ a (α, x, j) ≤ l * ∑ j, a (α, j) := by
  have : (lo η x).toNNReal ≤ l := Real.toNNReal_le_iff_le_coe.2 ((w761320 hη (hl x x.2).1).trans (hl x x.2).2)
  simp only [w946033, ← Finset.sum_mul]
  rw [mul_comm]
  exact mul_le_mul_left this _

theorem w618323 [Fintype σ] [DecidableEq σ] (hη : η < 1 / 4) (hl : ∀ x ∈ Λ, 0 < x) (a b : σ × Fin n → ℝ≥0) :
    ∑ α, ∑ l : Λ, ∑ j : Fin n, ∑ j' : Fin n,
      (w946033 η Λ a (α, l, j) * w946033 η Λ b (α, l, j') : ℝ) * (min (j : ℕ) j' + 1) * v489123 η =
    ∑ x, ∑ y, (a x : ℝ) * v376252 σ n (∑ x ∈ Λ, lo η x ^ 2 * v489123 η) x y * b y := by
  simp only [Fintype.sum_prod_type, v376252, mul_ite, ite_mul, mul_zero, zero_mul]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_comm, Finset.sum_comm (s := Finset.univ (α := σ))]
  refine Finset.sum_congr rfl fun j' _ => ?_
  rw [Finset.sum_ite_eq, ite_eq_left (Finset.mem_univ _), ← Finset.sum_coe_sort Λ, Finset.mul_sum, Finset.mul_sum,
    Finset.sum_mul]
  refine Finset.sum_congr rfl fun l _ => ?_
  simp only [w946033, NNReal.coe_mul, w104780 hη hl]
  ring

theorem w070413 (hη : η < 1 / 4) (hl : ∀ x ∈ Λ, 0 < x) (a : Unit × Fin n → ℝ≥0) :
    ∑ l : Λ, ∑ j : Fin n, (w946033 η Λ a ((), l, j) : ℝ) * (j + 1) * v489123 η =
      v296260 n (∑ x ∈ Λ, lo η x * v489123 η) fun j => a ((), j) := by
  rw [Finset.sum_comm, v296260]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Finset.sum_coe_sort Λ, Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  simp only [w946033, NNReal.coe_mul, w104780 hη hl]
  ring

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : w080701.w630197 p}

theorem w172087 [Fintype σ] (𝒥 : w080701.w090445 W n η Λ) (E : σ → w131897 → ZMod (p ^ n)) (a : σ × Fin n → ℝ≥0) :
    w158275 𝒥 E a = 𝒥.comb E (w946033 η Λ a) := rfl

theorem w870895 (𝒥 : w080701.w090445 W n η Λ) (l : ℝ≥0) (hη : 0 < η ∧ η < 1 / 4) (hl : ∀ x ∈ Λ, 0 < x ∧ v579514 η x ≤ l) :
    w216828 (w158275 𝒥) (∑ x ∈ Λ, lo η x ^ 2 * v489123 η) (∑ x ∈ Λ, lo η x * v489123 η) l where
  add E a b hE := by rw [w172087, w191072, 𝒥.w952185 E _ _ hE]; rfl
  smul E t a hE := by rw [w172087, w131118, 𝒥.w872667 E _ _ hE]; rfl
  gram E a b hE := (𝒥.gram E _ _ hE).trans (w618323 hη.2 (fun x hx => (hl x hx).1) a b)
  sub E i a hE h := 𝒥.sub E i _ hE fun q hq => by rw [h (q.1, q.2.2) hq, zero_mul]
  w163620 E a g hE := 𝒥.w163620 E _ g hE
  w381272 E a α γ β χ w713276 hβ hE h := by
    obtain ⟨β, rfl⟩ := hβ
    have := 𝒥.w381272 E (w946033 η Λ a) α γ β χ 0 w713276 hE fun x m => by
      have := mul_le_mul_left (h m) (lo η x).toNNReal
      rwa [← w389800, ← w389800] at this
    simpa [w172087] using this
  w215577 E Z f a hE w512847 h := 𝒥.w215577 E Z f _ l hE w512847 fun x =>
    (w590307 hη.1 hl a () x).trans (mul_le_of_le_one_right' h)
  mod E E' a hE w745764 := 𝒥.w150450 E E' (w946033 η Λ a) _ hE w745764 (w590307 hη.1 hl a ())
  w150208 E Z a hE w512847 := by
    rw [w501155, one_smul]
    exact (𝒥.w444638 E Z _ hE w512847).trans (w070413 hη.2 (fun x hx => (hl x hx).1) a)
  w035550 E a hE := 𝒥.w035550 E _ hE
  prod E Z a b y y' hE w512847 hy hy' := 𝒥.prod E Z _ _ y y' hE w512847 hy hy'
  mean E a hE := 𝒥.mean E _ hE
  tail E a A hE := by
    obtain ⟨int, bound⟩ := 𝒥.moment E (w946033 η Λ a) 2 hE
    refine (w864979 _ A int).trans (bound.trans_eq ?_)
    norm_num [w172087, Nat.doubleFactorial]

end w357961.w075803.w550942
