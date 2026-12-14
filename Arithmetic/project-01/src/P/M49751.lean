import Mathlib
import P.M94773
import P.M05009
set_option autoImplicit false

noncomputable section
namespace w810138
open Matrix Complex

variable {g : ℕ}

private lemma w677013 (τ : w300491 g) :
    w814766 τ = fromBlocks (τ.map im)⁻¹ (-((τ.map im)⁻¹ * τ.map re)) (-(τ.map re * (τ.map im)⁻¹))
      (τ.map im + τ.map re * (τ.map im)⁻¹ * τ.map re) := by
  simp only [w814766, w040329, J, fromBlocks_multiply, fromBlocks_neg]
  congr 1 <;> noncomm_ring

private lemma w351170 (τ : w300491 g) :
    w040329 τ + v509967 (τ.map im) = fromBlocks (τ.map re * (τ.map im)⁻¹)
      (-(τ.map re * (τ.map im)⁻¹ * τ.map re)) (τ.map im)⁻¹ (-((τ.map im)⁻¹ * τ.map re)) := by
  simp only [w040329, v509967, fromBlocks_add, add_zero]
  congr 1
  abel

private lemma w171669 {A B : Matrix (Fin g) (Fin g) ℝ} {i j : Fin g} {α β : ℝ}
    (hA : ∀ k, |A i k| ≤ α) (hB : ∀ k, |B k j| ≤ β) : |(A * B) i j| ≤ g * (α * β) := by
  rw [mul_apply]
  calc |∑ k, A i k * B k j| ≤ ∑ k, |A i k * B k j| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _k : Fin g, α * β := Finset.sum_le_sum fun k _ => by
        rw [abs_mul]; exact mul_le_mul (hA k) (hB k) (abs_nonneg _) ((abs_nonneg _).trans (hA k))
    _ = g * (α * β) := by simp

private lemma w092713 {S : Matrix (Fin g) (Fin g) ℝ} (hS : S.IsSymm)
    (u v : Fin g → ℝ) : u ⬝ᵥ S *ᵥ v = (S *ᵥ u) ⬝ᵥ v := by
  rw [dotProduct_mulVec, ← mulVec_transpose, hS.eq]

private lemma w422364 {x y W : Matrix (Fin g) (Fin g) ℝ} (hx : x.IsSymm) (hW : W.IsSymm)
    (a b : Fin g → ℝ) :
    Sum.elim a b ⬝ᵥ fromBlocks W (-(W * x)) (-(x * W)) (y + x * W * x) *ᵥ Sum.elim a b =
      (a - x *ᵥ b) ⬝ᵥ W *ᵥ (a - x *ᵥ b) + b ⬝ᵥ y *ᵥ b := by
  rw [fromBlocks_mulVec, Sum.elim_comp_inl, Sum.elim_comp_inr, sumElim_dotProduct_sumElim]
  have h1 : a ⬝ᵥ W *ᵥ (x *ᵥ b) = (x *ᵥ b) ⬝ᵥ W *ᵥ a := by
    rw [w092713 hW, dotProduct_comm]
  have h2 : b ⬝ᵥ x *ᵥ (W *ᵥ a) = (x *ᵥ b) ⬝ᵥ W *ᵥ a := w092713 hx _ _
  have h3 : b ⬝ᵥ x *ᵥ (W *ᵥ (x *ᵥ b)) = (x *ᵥ b) ⬝ᵥ W *ᵥ (x *ᵥ b) :=
    w092713 hx _ _
  simp only [add_mulVec, neg_mulVec, ← mulVec_mulVec, mulVec_sub, dotProduct_add, dotProduct_neg,
    sub_dotProduct, dotProduct_sub]
  rw [h1, h2, h3]
  ring

private def w871019 (g : ℕ) (c c₁ : ℝ) : ℝ :=
  (c₁⁻¹ + g * c₁⁻¹ + g * c₁⁻¹ * c⁻¹ ^ 2 + c⁻¹ + g ^ 2 * c₁⁻¹ * c⁻¹ ^ 2) +
    (c₁⁻¹ * c⁻¹ + g * c₁⁻¹ * c⁻¹ + g ^ 2 * c₁⁻¹ * c⁻¹) + 2 * c₁⁻¹ + (g ^ 2 * c⁻¹ ^ 2 / 2 + 1) * c⁻¹

private lemma w691249 {c c₁ : ℝ} (hc : 0 < c) (hc₁ : 0 < c₁) :
    0 < w871019 g c c₁ ∧ c₁⁻¹ ≤ w871019 g c c₁ ∧ g * c₁⁻¹ ≤ w871019 g c c₁ ∧
      g * c₁⁻¹ * c⁻¹ ^ 2 ≤ w871019 g c c₁ ∧ c⁻¹ + g ^ 2 * c₁⁻¹ * c⁻¹ ^ 2 ≤ w871019 g c c₁ ∧
      c₁⁻¹ * c⁻¹ ≤ w871019 g c c₁ ∧ g * c₁⁻¹ * c⁻¹ ≤ w871019 g c c₁ ∧
      g ^ 2 * c₁⁻¹ * c⁻¹ ≤ w871019 g c c₁ ∧ 2 * c₁⁻¹ ≤ w871019 g c c₁ ∧
      (g ^ 2 * c⁻¹ ^ 2 / 2 + 1) * c⁻¹ ≤ w871019 g c c₁ := by
  have hu := inv_pos.2 hc₁
  have w573381 := inv_pos.2 hc
  have t0 : 0 ≤ (g : ℝ) * c₁⁻¹ := by positivity
  have t1 : 0 ≤ (g : ℝ) * c₁⁻¹ * c⁻¹ ^ 2 := by positivity
  have t2 : 0 ≤ (g : ℝ) ^ 2 * c₁⁻¹ * c⁻¹ ^ 2 := by positivity
  have w823203 : 0 ≤ c₁⁻¹ * c⁻¹ := by positivity
  have w748634 : 0 ≤ (g : ℝ) * c₁⁻¹ * c⁻¹ := by positivity
  have w874698 : 0 ≤ (g : ℝ) ^ 2 * c₁⁻¹ * c⁻¹ := by positivity
  have w673434 : 0 ≤ ((g : ℝ) ^ 2 * c⁻¹ ^ 2 / 2 + 1) * c⁻¹ := by positivity
  unfold w871019
  refine ⟨by positivity, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith

private lemma w162778 {c c₁ : ℝ} (hc : 0 < c) (hc₁ : 0 < c₁) {x y W : Matrix (Fin g) (Fin g) ℝ}
    {d : Fin g → ℝ} (hx : ∀ i j, |x i j| ≤ 1 / 2) (hd : ∀ i, c ≤ d i)
    (w576685 : ∀ i j, c * |y i j| ≤ d i) (w734265 : ∀ i j, c₁ * |W i j| ≤ (d i)⁻¹) :
    (∀ i k, |W i k| ≤ c₁⁻¹ * (d i)⁻¹) ∧ (∀ k l, |W k l| ≤ c₁⁻¹ * c⁻¹) ∧
      (∀ i j, |y i j| ≤ c⁻¹ * d i) ∧ (∀ i j, |(x * W) i j| ≤ g * (1 / 2 * (c₁⁻¹ * c⁻¹))) ∧
      (∀ i j, |(W * x) i j| ≤ g * (c₁⁻¹ * (d i)⁻¹ * (1 / 2))) ∧
      ∀ i j, |(x * W * x) i j| ≤ g * (g * (1 / 2 * (c₁⁻¹ * c⁻¹)) * (1 / 2)) := by
  have w065454 : ∀ i k, |W i k| ≤ c₁⁻¹ * (d i)⁻¹ := fun i k => by
    calc |W i k| = c₁⁻¹ * (c₁ * |W i k|) := by rw [← mul_assoc, inv_mul_cancel₀ hc₁.ne', one_mul]
      _ ≤ c₁⁻¹ * (d i)⁻¹ := mul_le_mul_of_nonneg_left (w734265 i k) (inv_pos.2 hc₁).le
  have w193397 : ∀ k l, |W k l| ≤ c₁⁻¹ * c⁻¹ := fun k l =>
    (w065454 k l).trans (mul_le_mul_of_nonneg_left (inv_anti₀ hc (hd k)) (inv_pos.2 hc₁).le)
  have hxW : ∀ i j, |(x * W) i j| ≤ g * (1 / 2 * (c₁⁻¹ * c⁻¹)) := fun i j =>
    w171669 (fun k => hx i k) (fun k => w193397 k j)
  refine ⟨w065454, w193397, fun i j => ?_, hxW, fun i j => w171669 (fun k => w065454 i k)
    (fun k => hx k j), fun i j => w171669 (fun k => hxW i k) (fun k => hx k j)⟩
  calc |y i j| = c⁻¹ * (c * |y i j|) := by rw [← mul_assoc, inv_mul_cancel₀ hc.ne', one_mul]
    _ ≤ c⁻¹ * d i := mul_le_mul_of_nonneg_left (w576685 i j) (inv_pos.2 hc).le

private lemma v269129 {R X K w : ℝ} (hR : 0 < R) (hw : 0 ≤ w) (h : X ≤ K * w)
    (hK : K ≤ R) : R⁻¹ * X ≤ w := by
  calc R⁻¹ * X ≤ R⁻¹ * (K * w) := mul_le_mul_of_nonneg_left h (inv_nonneg.2 hR.le)
    _ = (R⁻¹ * K) * w := by ring
    _ ≤ 1 * w := mul_le_mul_of_nonneg_right (by rw [inv_mul_le_iff₀ hR, mul_one]; exact hK) hw
    _ = w := one_mul w

private lemma w996045 {c c₁ : ℝ} (hc : 0 < c) (hc₁ : 0 < c₁) {x y W : Matrix (Fin g) (Fin g) ℝ}
    {d : Fin g → ℝ} (hx : ∀ i j, |x i j| ≤ 1 / 2) (hd : ∀ i, c ≤ d i)
    (w576685 : ∀ i j, c * |y i j| ≤ d i) (w734265 : ∀ i j, c₁ * |W i j| ≤ (d i)⁻¹) (p q : Fin g ⊕ Fin g) :
    (w871019 g c c₁)⁻¹ * |fromBlocks W (-(W * x)) (-(x * W)) (y + x * W * x) p q| ≤
      Sum.elim (fun i => (d i)⁻¹) d p := by
  obtain ⟨w221876, -, w043364, w870891, w840424, -⟩ := w691249 (g := g) hc hc₁
  obtain ⟨w065454, -, w505766, hxW, hWx, w226834⟩ := w162778 hc hc₁ hx hd w576685 w734265
  have w579870 : ∀ i, 0 < d i := fun i => hc.trans_le (hd i)
  have w624778 : ∀ i, 1 ≤ c⁻¹ * d i := fun i => by
    rw [inv_mul_eq_div, le_div_iff₀ hc, one_mul]; exact hd i
  have hu := inv_pos.2 hc₁
  have w573381 := inv_pos.2 hc
  rcases p with i | i <;> rcases q with j | j <;>
    simp only [fromBlocks_apply₁₁, fromBlocks_apply₁₂, fromBlocks_apply₂₁, fromBlocks_apply₂₂,
      Sum.elim_inl, Sum.elim_inr, Matrix.neg_apply, Matrix.add_apply, abs_neg]
  · exact v269129 w221876 (inv_pos.2 (w579870 i)).le (w065454 i j) (w691249 hc hc₁).2.1
  · refine v269129 w221876 (inv_pos.2 (w579870 i)).le ((hWx i j).trans ?_) w043364
    have h : 0 ≤ (g : ℝ) * c₁⁻¹ * (d i)⁻¹ := by have := w579870 i; positivity
    have h' : (g : ℝ) * (c₁⁻¹ * (d i)⁻¹ * (1 / 2)) = 1 / 2 * (g * c₁⁻¹ * (d i)⁻¹) := by ring
    linarith
  · refine v269129 w221876 (w579870 i).le ((hxW i j).trans ?_) w870891
    have h : 0 ≤ (g : ℝ) * c₁⁻¹ * c⁻¹ := by positivity
    have h1 := mul_le_mul_of_nonneg_left (w624778 i) h
    have h' : (g : ℝ) * (1 / 2 * (c₁⁻¹ * c⁻¹)) = 1 / 2 * (g * c₁⁻¹ * c⁻¹) := by ring
    have h'' : (g : ℝ) * c₁⁻¹ * c⁻¹ * (c⁻¹ * d i) = g * c₁⁻¹ * c⁻¹ ^ 2 * d i := by ring
    linarith
  · refine v269129 w221876 (w579870 i).le ((abs_add_le _ _).trans ?_) w840424
    have h : 0 ≤ (g : ℝ) ^ 2 * c₁⁻¹ * c⁻¹ := by positivity
    have h1 := mul_le_mul_of_nonneg_left (w624778 i) h
    have h' : (g : ℝ) * (g * (1 / 2 * (c₁⁻¹ * c⁻¹)) * (1 / 2)) = 1 / 4 * (g ^ 2 * c₁⁻¹ * c⁻¹) := by ring
    have h'' : (g : ℝ) ^ 2 * c₁⁻¹ * c⁻¹ * (c⁻¹ * d i) = g ^ 2 * c₁⁻¹ * c⁻¹ ^ 2 * d i := by ring
    have h3 : (c⁻¹ + g ^ 2 * c₁⁻¹ * c⁻¹ ^ 2) * d i = c⁻¹ * d i + g ^ 2 * c₁⁻¹ * c⁻¹ ^ 2 * d i := by ring
    linarith [w505766 i j, w226834 i j]

private lemma w680912 {c c₁ : ℝ} (hc : 0 < c) (hc₁ : 0 < c₁) {x y W : Matrix (Fin g) (Fin g) ℝ}
    {d : Fin g → ℝ} (hx : ∀ i j, |x i j| ≤ 1 / 2) (hd : ∀ i, c ≤ d i)
    (w576685 : ∀ i j, c * |y i j| ≤ d i) (w734265 : ∀ i j, c₁ * |W i j| ≤ (d i)⁻¹) (p q : Fin g ⊕ Fin g) :
    (w871019 g c c₁)⁻¹ * |fromBlocks (x * W) (-(x * W * x)) W (-(W * x)) p q| ≤ 1 := by
  obtain ⟨w221876, -, -, -, -, w804568, w540849, w829611, -⟩ := w691249 (g := g) hc hc₁
  obtain ⟨-, w193397, -, hxW, hWx, w226834⟩ := w162778 hc hc₁ hx hd w576685 w734265
  have key : ∀ X, X ≤ w871019 g c c₁ → (w871019 g c c₁)⁻¹ * X ≤ 1 := fun X h => by
    rw [inv_mul_le_iff₀ w221876, mul_one]; exact h
  have hu := inv_pos.2 hc₁
  have w573381 := inv_pos.2 hc
  have h0 : 0 ≤ (g : ℝ) * c₁⁻¹ * c⁻¹ := by positivity
  rcases p with i | i <;> rcases q with j | j <;>
    simp only [fromBlocks_apply₁₁, fromBlocks_apply₁₂, fromBlocks_apply₂₁, fromBlocks_apply₂₂,
      Matrix.neg_apply, abs_neg]
  · have h : (g : ℝ) * (1 / 2 * (c₁⁻¹ * c⁻¹)) = 1 / 2 * (g * c₁⁻¹ * c⁻¹) := by ring
    exact key _ ((hxW i j).trans (by linarith))
  · have h1 : 0 ≤ (g : ℝ) ^ 2 * c₁⁻¹ * c⁻¹ := by positivity
    have h : (g : ℝ) * (g * (1 / 2 * (c₁⁻¹ * c⁻¹)) * (1 / 2)) = 1 / 4 * (g ^ 2 * c₁⁻¹ * c⁻¹) := by ring
    exact key _ ((w226834 i j).trans (by linarith))
  · exact key _ ((w193397 i j).trans w804568)
  · have w579870 : 0 < d i := hc.trans_le (hd i)
    have h1 := mul_le_mul_of_nonneg_left (inv_anti₀ hc (hd i)) (by positivity : (0 : ℝ) ≤ g * c₁⁻¹)
    have h : (g : ℝ) * (c₁⁻¹ * (d i)⁻¹ * (1 / 2)) = 1 / 2 * (g * c₁⁻¹ * (d i)⁻¹) := by ring
    exact key _ ((hWx i j).trans (by linarith))

private lemma w734100 {c c₁ : ℝ} (hc : 0 < c) (hc₁ : 0 < c₁) {x y W : Matrix (Fin g) (Fin g) ℝ}
    {d : Fin g → ℝ} (hxs : x.IsSymm) (hWs : W.IsSymm) (hx : ∀ i j, |x i j| ≤ 1 / 2)
    (hd : ∀ i, c ≤ d i) (w583994 : ∀ m : Fin g → ℝ, c * ∑ i, d i * m i ^ 2 ≤ m ⬝ᵥ y *ᵥ m)
    (w945242 : ∀ m : Fin g → ℝ, c₁ * ∑ i, (d i)⁻¹ * m i ^ 2 ≤ m ⬝ᵥ W *ᵥ m) (m : Fin g ⊕ Fin g → ℝ) :
    (w871019 g c c₁)⁻¹ * ∑ p, Sum.elim (fun i => (d i)⁻¹) d p * m p ^ 2 ≤
      m ⬝ᵥ fromBlocks W (-(W * x)) (-(x * W)) (y + x * W * x) *ᵥ m := by
  obtain ⟨w221876, -, -, -, -, -, -, -, w999325, w239637⟩ := w691249 (g := g) hc hc₁
  obtain ⟨a, b, rfl⟩ : ∃ a b, m = Sum.elim a b := ⟨m ∘ Sum.inl, m ∘ Sum.inr, by ext (i | i) <;> rfl⟩
  rw [w422364 hxs hWs, Fintype.sum_sum_type]
  simp only [Sum.elim_inl, Sum.elim_inr]
  have w961853 := inv_pos.2 hc
  have w579870 : ∀ i, 0 < d i := fun i => hc.trans_le (hd i)
  have w672845 : ∀ i, (d i)⁻¹ ≤ c⁻¹ := fun i => inv_anti₀ hc (hd i)
  have w624778 : ∀ i, 1 ≤ c⁻¹ * d i := fun i => by
    rw [inv_mul_eq_div, le_div_iff₀ hc, one_mul]; exact hd i
  have w179694 := w945242 (a - x *ᵥ b)
  have hyb := w583994 b
  generalize he : a - x *ᵥ b = e at w179694 ⊢
  generalize w634621 : ∑ i, (d i)⁻¹ * e i ^ 2 = w350125 at w179694
  generalize w773264 : ∑ i, d i * b i ^ 2 = w508236 at hyb ⊢
  have w068321 : 0 ≤ w350125 := w634621 ▸ Finset.sum_nonneg fun i _ => mul_nonneg (inv_pos.2 (w579870 i)).le (sq_nonneg _)
  have w707854 : 0 ≤ w508236 := w773264 ▸ Finset.sum_nonneg fun i _ => mul_nonneg (w579870 i).le (sq_nonneg _)
  have w917417 : ∑ k, b k ^ 2 ≤ c⁻¹ * w508236 := by
    rw [← w773264, Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ => ?_
    have h := mul_le_mul_of_nonneg_right (w624778 k) (sq_nonneg (b k))
    have h' : c⁻¹ * d k * b k ^ 2 = c⁻¹ * (d k * b k ^ 2) := by ring
    linarith
  have hxb : ∀ i, (x *ᵥ b) i ^ 2 ≤ g / 4 * (c⁻¹ * w508236) := fun i => by
    have hx2 : ∑ k, x i k ^ 2 ≤ g / 4 := by
      calc ∑ k, x i k ^ 2 ≤ ∑ _k : Fin g, (1 / 4 : ℝ) := Finset.sum_le_sum fun k _ => by
            rw [← sq_abs]; nlinarith [hx i k, abs_nonneg (x i k)]
        _ = g / 4 := by simp; ring
    calc (x *ᵥ b) i ^ 2 = (∑ k, x i k * b k) ^ 2 := rfl
      _ ≤ (∑ k, x i k ^ 2) * ∑ k, b k ^ 2 := Finset.sum_mul_sq_le_sq_mul_sq _ _ _
      _ ≤ g / 4 * (c⁻¹ * w508236) :=
        mul_le_mul hx2 w917417 (Finset.sum_nonneg fun k _ => sq_nonneg _) (by positivity)
  have w873088 : ∑ i, (d i)⁻¹ * a i ^ 2 ≤ 2 * w350125 + g ^ 2 * c⁻¹ ^ 2 / 2 * w508236 := by
    calc ∑ i, (d i)⁻¹ * a i ^ 2 ≤ ∑ i, (2 * ((d i)⁻¹ * e i ^ 2) + g * c⁻¹ ^ 2 / 2 * w508236) :=
          Finset.sum_le_sum fun i _ => by
            have hae : a i = e i + (x *ᵥ b) i := by rw [← he]; simp
            have hdi := inv_pos.2 (w579870 i)
            have h1 : a i ^ 2 ≤ 2 * e i ^ 2 + 2 * (x *ᵥ b) i ^ 2 := by
              rw [hae]; nlinarith [sq_nonneg (e i - (x *ᵥ b) i)]
            have h2 : (d i)⁻¹ * (x *ᵥ b) i ^ 2 ≤ c⁻¹ * (g / 4 * (c⁻¹ * w508236)) :=
              mul_le_mul (w672845 i) (hxb i) (sq_nonneg _) w961853.le
            have h3 := mul_le_mul_of_nonneg_left h1 hdi.le
            have h4 : (d i)⁻¹ * (2 * e i ^ 2 + 2 * (x *ᵥ b) i ^ 2) =
                2 * ((d i)⁻¹ * e i ^ 2) + 2 * ((d i)⁻¹ * (x *ᵥ b) i ^ 2) := by ring
            have h5 : c⁻¹ * (g / 4 * (c⁻¹ * w508236)) = 1 / 2 * (g * c⁻¹ ^ 2 / 2 * w508236) := by ring
            linarith
      _ = 2 * w350125 + g * (g * c⁻¹ ^ 2 / 2 * w508236) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, w634621, Finset.sum_const, Finset.card_univ,
            Fintype.card_fin, nsmul_eq_mul]
      _ = 2 * w350125 + g ^ 2 * c⁻¹ ^ 2 / 2 * w508236 := by ring
  have hR1 : (w871019 g c c₁)⁻¹ * 2 ≤ c₁ := by
    calc (w871019 g c c₁)⁻¹ * 2 = c₁ * ((w871019 g c c₁)⁻¹ * (2 * c₁⁻¹)) := by
          field_simp
      _ ≤ c₁ * 1 := mul_le_mul_of_nonneg_left
          (by rw [inv_mul_le_iff₀ w221876, mul_one]; exact w999325) hc₁.le
      _ = c₁ := mul_one c₁
  have w043364 : (w871019 g c c₁)⁻¹ * (g ^ 2 * c⁻¹ ^ 2 / 2 + 1) ≤ c := by
    calc (w871019 g c c₁)⁻¹ * (g ^ 2 * c⁻¹ ^ 2 / 2 + 1) =
          c * ((w871019 g c c₁)⁻¹ * ((g ^ 2 * c⁻¹ ^ 2 / 2 + 1) * c⁻¹)) := by
          field_simp
      _ ≤ c * 1 := mul_le_mul_of_nonneg_left
          (by rw [inv_mul_le_iff₀ w221876, mul_one]; exact w239637) hc.le
      _ = c := mul_one c
  have hr : 0 ≤ (w871019 g c c₁)⁻¹ := inv_nonneg.2 w221876.le
  generalize (w871019 g c c₁)⁻¹ = r at hR1 w043364 hr ⊢
  calc r * (∑ i, (d i)⁻¹ * a i ^ 2 + w508236) ≤ r * (2 * w350125 + g ^ 2 * c⁻¹ ^ 2 / 2 * w508236 + w508236) :=
        mul_le_mul_of_nonneg_left (add_le_add w873088 le_rfl) hr
    _ = r * 2 * w350125 + r * (g ^ 2 * c⁻¹ ^ 2 / 2 + 1) * w508236 := by ring
    _ ≤ c₁ * w350125 + c * w508236 :=
        add_le_add (mul_le_mul_of_nonneg_right hR1 w068321) (mul_le_mul_of_nonneg_right w043364 w707854)
    _ ≤ e ⬝ᵥ W *ᵥ e + b ⬝ᵥ y *ᵥ b := add_le_add w179694 hyb

private lemma w983370 {c c₁ : ℝ} (hc : 0 < c) (hc₁ : 0 < c₁) {x y W : Matrix (Fin g) (Fin g) ℝ}
    {d : Fin g → ℝ} (hxs : x.IsSymm) (hx : ∀ i j, |x i j| ≤ 1 / 2) (hd : ∀ i, c ≤ d i)
    (hy : w654877 c y d) (hW : w654877 c₁ W fun i => (d i)⁻¹) :
    w654877 (w871019 g c c₁)⁻¹ (fromBlocks W (-(W * x)) (-(x * W)) (y + x * W * x))
             (Sum.elim (fun i => (d i)⁻¹) d) ∧
      ∀ p q, (w871019 g c c₁)⁻¹ * |fromBlocks (x * W) (-(x * W * x)) W (-(W * x)) p q| ≤ 1 := by
  obtain ⟨w336925, -, w576685, w583994⟩ := hy
  obtain ⟨hWs, -, w734265, w945242⟩ := hW
  have w579870 : ∀ i, 0 < d i := fun i => hc.trans_le (hd i)
  refine ⟨⟨?_, ?_, w996045 hc hc₁ hx hd w576685 w734265,
    w734100 hc hc₁ hxs hWs hx hd w583994 w945242⟩, w680912 hc hc₁ hx hd w576685 w734265⟩
  · refine IsSymm.fromBlocks hWs ?_ ?_
    · rw [transpose_neg, transpose_mul, hxs.eq, hWs.eq]
    · simp only [IsSymm, transpose_add, transpose_mul, hxs.eq, hWs.eq, w336925.eq, Matrix.mul_assoc]
  · rintro (i | i)
    · exact inv_pos.2 (w579870 i)
    · exact w579870 i

private lemma w149799 (h1 : w131997) : w239677 := by
  intro g c hc R₀ hR hκ hcR
  obtain ⟨c₁, w747348, hc₁, hS1⟩ := h1 (Fin g) c hc R₀ hR (by simpa using hκ) hcR
  refine ⟨(w871019 g c c₁)⁻¹, w299695.w117147 (k := 1) hR (by rw [inv_inv, w871019]; have := w299695.w718892 1 hκ; have := w299695.w003310 1 hcR; repeat' first | exact w299695.Le.v570375 (by with_reducible assumption) | exact w299695.w090616.w156992 (by with_reducible assumption) (by positivity) | exact w299695.w090616.v261820 (by with_reducible assumption) | (with_reducible first | apply w299695.Le.add | apply w299695.Le.mul | apply w299695.Le.pow | apply w299695.Le.v576702 | apply w299695.w090616.v508012 | apply w299695.w090616.add | apply w299695.w090616.mul | apply w299695.w090616.pow | apply w299695.w090616.v964276 | apply w299695.w090616.v121055 | apply w299695.w090616.v146156 | apply w299695.w090616.v222264 | apply w299695.w090616.v135646 | apply w299695.w090616.v045291 | apply w299695.w090616.v796567) | exact w299695.Le.v952775 | exact w299695.w090616.v952775), inv_pos.2 (w691249 hc hc₁).1, fun τ hτ => ?_⟩
  obtain ⟨⟨w925897, -⟩, hd, w023342, w800715, w795422⟩ := hτ
  have hy : w654877 c (τ.map im) fun i => (τ i i).im :=
    ⟨w925897.map _, fun i => hc.trans_le (hd i), fun i j => w023342 i j, fun m => w800715 m⟩
  have hW := (hS1 _ _ hy).2
  rw [w677013, w351170]
  exact w983370 hc hc₁ (w925897.map _) w795422 hd hy hW

theorem w614009 : w239677 :=
  w149799 w389975

end w810138

