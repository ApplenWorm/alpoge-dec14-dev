import P.M41489
import P.M87227
set_option autoImplicit false

attribute [local irreducible] w456828.w731930

namespace w858682.w757475
end w858682.w757475
namespace w438756.w757475
open w858682 w858682.w757475
variable [v139598]
open MvPolynomial Height Matrix
open E291425 (w687479)
noncomputable section

theorem w967518 (a b : v641076) : ((a / b : v641076) : w687479) = (a : w687479) / (b : w687479) := map_div₀ (algebraMap v641076 w687479) a b
theorem w993186 {a : v641076} (h : a ≠ 0) : (a : w687479) ≠ 0 := (map_ne_zero (algebraMap v641076 w687479)).2 h
theorem w547041 (a : v641076) (x : w687479) : a • x = (a : w687479) * x := Algebra.smul_def a x
theorem v597811 : (0 : ℝ) < Module.finrank ℚ v641076 := Nat.cast_pos.2 Module.finrank_pos

theorem w829395 (x : v641076) : w901613.w168457 ![1, x] = logHeight₁ x / Module.finrank ℚ v641076 := by
  rw [w901613.w168457, logHeight_swap, ← logHeight₁_eq_logHeight]

theorem w083233 (n : ℕ) : logHeight₁ (n : v641076) ≤ Module.finrank ℚ v641076 * n := by
  have := logHeight₁_sum_le (Finset.range n) fun _ => (1 : v641076)
  rw [Finset.sum_const, Finset.sum_const, Finset.card_range, nsmul_one, logHeight₁_one, smul_zero, add_zero,
    NumberField.totalWeight_eq_finrank] at this
  exact this.trans (mul_le_mul_of_nonneg_left (Real.log_le_self (Nat.cast_nonneg n)) v597811.le)

theorem hint (k : ℤ) : logHeight₁ (k : v641076) ≤ Module.finrank ℚ v641076 * k.natAbs := by
  obtain ⟨n, rfl | rfl⟩ := k.eq_nat_or_neg
  · rw [Int.cast_natCast, Int.natAbs_natCast]; exact w083233 n
  · rw [Int.cast_neg, logHeight₁_neg, Int.cast_natCast, Int.natAbs_neg, Int.natAbs_natCast]; exact w083233 n

theorem w157548 {κ : Type} [Fintype κ] (r : κ → v641076) (i j : κ) : w901613.w168457 ![1, r i / r j] ≤ w901613.w168457 r := by
  rw [w829395, logHeight₁_div_eq_logHeight, w901613.w168457]
  refine div_le_div_of_nonneg_right ?_ v597811.le
  calc logHeight ![r i, r j] = logHeight (r ∘ ![i, j]) := by
        congr 1; funext l; fin_cases l <;> rfl
    _ ≤ logHeight r := logHeight_comp_le _ _

theorem w062266 (g : ℕ) : (2 + g * g) * 2 ^ g ≤ w456828.T 6 g := by
  have a0 : w456828.Le 0 (w456828.T 0 g) g := w456828.Le.v570375 (w456828.w433651 0 g)
  have h2 : w456828.Le 2 (w456828.T 0 g) (2 + g * g) := (w456828.Le.v952775 (j := 1) (a := 2)).add (a0.mul a0)
  have h3 : w456828.Le 2 (w456828.T 0 g) (2 ^ g) := (w456828.Le.v952775 (j := 0) (a := 2)).pow a0
  exact w456828.w560616 3 0 (h2.mul h3)

theorem w018937 (n : ℕ) : 2 * n * n ≤ w456828.T 10 n := by
  have a0 : w456828.Le 0 (w456828.T 0 n) n := w456828.Le.v570375 (w456828.w433651 0 n)
  have h1 : w456828.Le 1 (w456828.T 0 n) (2 * n) := (w456828.Le.v952775 (j := 0) (a := 2)).mul a0
  exact w456828.w560616 2 0 (h1.mul (a0.mono (k := 1)))

theorem w480399 {κ : Type} [Fintype κ] (x : κ → v641076) : logHeight x ≤ ∑ l, logHeight₁ (x l) := by
  classical
  let t : κ → Fin 2 → v641076 := fun l => ![1, x l]
  have t0 : ∀ l, t l ≠ 0 := fun l h => one_ne_zero (congrFun h 0)
  have e := logHeight_fun_prod_eq (K := v641076) (x := t) t0
  let f : κ → κ → Fin 2 := fun l l' => if l' = l then 1 else 0
  have hx : x = (fun I : κ → Fin 2 => ∏ a, t a (I a)) ∘ f := by
    funext l
    simp only [Function.comp, f, t]
    rw [Finset.prod_eq_single l (fun b _ hb => by simp [hb]) (by simp)]
    simp
  calc logHeight x = logHeight ((fun I : κ → Fin 2 => ∏ a, t a (I a)) ∘ f) := congrArg logHeight hx
    _ ≤ _ := logHeight_comp_le _ _
    _ = ∑ l, logHeight (t l) := e
    _ = ∑ l, logHeight₁ (x l) := Finset.sum_congr rfl fun l _ => by
        rw [logHeight₁_eq_logHeight, logHeight_swap]

theorem w501216 (γ : Type) [Fintype γ] (g : ℕ) (R : MvPolynomial γ ℤ) (c : γ → v641076) (U : ℝ)
    (hγ : Fintype.card γ ≤ g) (hR : w439130.V.w618655.v992012 g R) (hU : 1 ≤ U) (hc : w438756.M.w856118 U c) :
    w901613.w168457 ![1, aeval c R] ≤ (w456828.T 6 g : ℕ) * U := by
  classical
  obtain ⟨w795580, hsum⟩ := hR
  rw [w829395, div_le_iff₀ v597811, mul_assoc]
  have hc' : ∀ i, logHeight₁ (c i) ≤ U * Module.finrank ℚ v641076 := fun i => (div_le_iff₀ v597811).1 (w829395 (c i) ▸ hc i)
  have hd : (Module.finrank ℚ v641076 : ℝ) ≤ U * Module.finrank ℚ v641076 := le_mul_of_one_le_left v597811.le hU
  clear hc hU
  generalize U * Module.finrank ℚ v641076 = U at hc' hd ⊢
  have w416294 : (0 : ℝ) ≤ U := v597811.le.trans hd
  have hcard : R.support.card ≤ 2 ^ g := by
    refine le_trans ?_ hsum
    rw [Finset.card_eq_sum_ones]
    exact Finset.sum_le_sum fun a ha =>
      Nat.one_le_iff_ne_zero.2 (Int.natAbs_ne_zero.2 (MvPolynomial.mem_support_iff.1 ha))
  have w220495 : ∀ a ∈ R.support, logHeight₁ ((R.coeff a : v641076) * ∏ i, c i ^ a i) ≤
      U * (R.coeff a).natAbs + (g * g * U : ℝ) := by
    intro a ha
    refine (logHeight₁_mul_le _ _).trans (add_le_add ((hint _).trans (mul_le_mul_of_nonneg_right hd (Nat.cast_nonneg _))) ?_)
    calc logHeight₁ (∏ i, c i ^ a i) ≤ ∑ i, logHeight₁ (c i ^ a i) := logHeight₁_prod_le _ _
      _ = ∑ i, (a i : ℝ) * logHeight₁ (c i) := Finset.sum_congr rfl fun i _ => logHeight₁_pow _ _
      _ ≤ ∑ _i : γ, (g : ℝ) * U := Finset.sum_le_sum fun i _ => mul_le_mul
          (by exact_mod_cast ((monomial_le_degreeOf i ha).trans (degreeOf_le_totalDegree R i)).trans w795580)
          (hc' i) (zero_le_logHeight₁ _) (Nat.cast_nonneg _)
      _ = Fintype.card γ * ((g : ℝ) * U) := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ ≤ g * ((g : ℝ) * U) := mul_le_mul_of_nonneg_right (by exact_mod_cast hγ)
          (mul_nonneg (Nat.cast_nonneg _) w416294)
      _ = g * g * U := by ring
  rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq']
  simp only [eq_intCast]
  refine (logHeight₁_sum_le _ _).trans ?_
  rw [NumberField.totalWeight_eq_finrank]
  have hs := Finset.sum_le_sum w220495
  rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum] at hs
  have hS1 : (∑ a ∈ R.support, ((R.coeff a).natAbs : ℝ)) ≤ 2 ^ g := by exact_mod_cast hsum
  have hA : (R.support.card : ℝ) ≤ 2 ^ g := by exact_mod_cast hcard
  have w463900 : Real.log (R.support.card : ℝ) ≤ R.support.card := Real.log_le_self (Nat.cast_nonneg _)
  have hB : (0 : ℝ) ≤ g * g * U := mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) w416294
  have hT : (((2 + g * g) * 2 ^ g : ℕ) : ℝ) ≤ (w456828.T 6 g : ℕ) := by exact_mod_cast w062266 g
  push_cast at hT
  have hAB : (R.support.card : ℝ) * (g * g * U) ≤ 2 ^ g * (g * g * U) := mul_le_mul_of_nonneg_right hA hB
  have h1 := mul_le_mul hd (w463900.trans hA) (Real.log_natCast_nonneg _) w416294
  have h2 := mul_le_mul_of_nonneg_left hS1 w416294
  have hTU := mul_le_mul_of_nonneg_right hT w416294
  linarith

theorem ev : w438756.M.w537404 := by
  refine ⟨fun γ _ g R c U hγ hR hU hc => w501216 γ g R c U hγ hR hU hc, fun a b => ?_, fun n => ?_⟩
  · rw [w829395, w829395, w829395, ← add_div, div_eq_mul_inv a]
    exact div_le_div_of_nonneg_right ((logHeight₁_mul_le _ _).trans_eq (by rw [logHeight₁_inv])) v597811.le
  · rw [w829395, div_le_iff₀' v597811]; exact w083233 n

end
end w438756.w757475

