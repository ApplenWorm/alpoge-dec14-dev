import P.M09772
set_option autoImplicit false

attribute [local irreducible] w456828.w731930

namespace w858682.w757475
open MvPolynomial Height Matrix
open E291425 (w687479)
noncomputable section

theorem w829395 (x : ℚ) : w901613.w168457 ![1, x] = logHeight₁ x := by
  rw [w901613.w168457, Module.finrank_self, Nat.cast_one, div_one, logHeight_swap, ← logHeight₁_eq_logHeight]

theorem w025425 {κ : Type} [Fintype κ] (x : κ → ℚ) : w901613.w168457 x = logHeight x := by
  rw [w901613.w168457, Module.finrank_self, Nat.cast_one, div_one]

theorem w083233 (n : ℕ) : logHeight₁ (n : ℚ) ≤ n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [logHeight₁_zero]
  · haveI : NeZero n := ⟨hn.ne'⟩
    rw [Rat.logHeight₁_natCast]
    exact Real.log_le_self (Nat.cast_nonneg n)

theorem hint (k : ℤ) : logHeight₁ (k : ℚ) ≤ k.natAbs := by
  have e2 : logHeight₁ (k : ℚ) = logHeight₁ |(k : ℚ)| := by
    rcases abs_choice (k : ℚ) with h | h <;> rw [h]
    rw [logHeight₁_neg]
  have w694113 : |(k : ℚ)| = ((k.natAbs : ℕ) : ℚ) := by simp
  rw [e2, w694113]
  exact w083233 _

theorem w062266 (g : ℕ) : (2 + g * g) * 2 ^ g ≤ w456828.T 6 g := by
  have a0 : w456828.Le 0 (w456828.T 0 g) g := w456828.Le.v570375 (w456828.w433651 0 g)
  have h2 : w456828.Le 2 (w456828.T 0 g) (2 + g * g) := (w456828.Le.v952775 (j := 1) (a := 2)).add (a0.mul a0)
  have h3 : w456828.Le 2 (w456828.T 0 g) (2 ^ g) := (w456828.Le.v952775 (j := 0) (a := 2)).pow a0
  exact w456828.w560616 3 0 (h2.mul h3)

theorem w018937 (n : ℕ) : 2 * n * n ≤ w456828.T 10 n := by
  have a0 : w456828.Le 0 (w456828.T 0 n) n := w456828.Le.v570375 (w456828.w433651 0 n)
  have h1 : w456828.Le 1 (w456828.T 0 n) (2 * n) := (w456828.Le.v952775 (j := 0) (a := 2)).mul a0
  exact w456828.w560616 2 0 (h1.mul (a0.mono (k := 1)))

theorem w480399 {κ : Type} [Fintype κ] (x : κ → ℚ) : logHeight x ≤ ∑ l, logHeight₁ (x l) := by
  classical
  let t : κ → Fin 2 → ℚ := fun l => ![1, x l]
  have t0 : ∀ l, t l ≠ 0 := fun l h => one_ne_zero (congrFun h 0)
  have e := logHeight_fun_prod_eq (K := ℚ) (x := t) t0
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

theorem w501216 (γ : Type) [Fintype γ] (g : ℕ) (R : MvPolynomial γ ℤ) (c : γ → ℚ) (U : ℝ)
    (hγ : Fintype.card γ ≤ g) (hR : w439130.V.w618655.v992012 g R) (hU : 1 ≤ U) (hc : w858682.M.w856118 U c) :
    w901613.w168457 ![1, aeval c R] ≤ (w456828.T 6 g : ℕ) * U := by
  classical
  obtain ⟨w795580, hsum⟩ := hR
  have w416294 : (0 : ℝ) ≤ U := by linarith
  have hc' : ∀ i, logHeight₁ (c i) ≤ U := fun i => by rw [← w829395]; exact hc i
  have hcard : R.support.card ≤ 2 ^ g := by
    refine le_trans ?_ hsum
    rw [Finset.card_eq_sum_ones]
    exact Finset.sum_le_sum fun a ha =>
      Nat.one_le_iff_ne_zero.2 (Int.natAbs_ne_zero.2 (MvPolynomial.mem_support_iff.1 ha))
  have w220495 : ∀ a ∈ R.support, logHeight₁ ((R.coeff a : ℚ) * ∏ i, c i ^ a i) ≤
      (R.coeff a).natAbs + (g * g * U : ℝ) := by
    intro a ha
    refine (logHeight₁_mul_le _ _).trans (add_le_add (hint _) ?_)
    calc logHeight₁ (∏ i, c i ^ a i) ≤ ∑ i, logHeight₁ (c i ^ a i) := logHeight₁_prod_le _ _
      _ = ∑ i, (a i : ℝ) * logHeight₁ (c i) := Finset.sum_congr rfl fun i _ => logHeight₁_pow _ _
      _ ≤ ∑ _i : γ, (g : ℝ) * U := Finset.sum_le_sum fun i _ => mul_le_mul
          (by exact_mod_cast ((monomial_le_degreeOf i ha).trans (degreeOf_le_totalDegree R i)).trans w795580)
          (hc' i) (zero_le_logHeight₁ _) (Nat.cast_nonneg _)
      _ = Fintype.card γ * ((g : ℝ) * U) := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ ≤ g * ((g : ℝ) * U) := mul_le_mul_of_nonneg_right (by exact_mod_cast hγ)
          (mul_nonneg (Nat.cast_nonneg _) w416294)
      _ = g * g * U := by ring
  rw [w829395, MvPolynomial.aeval_def, MvPolynomial.eval₂_eq']
  simp only [eq_intCast]
  refine (logHeight₁_sum_le _ _).trans ?_
  rw [NumberField.totalWeight_eq_finrank, Module.finrank_self, Nat.cast_one, one_mul]
  have hs := Finset.sum_le_sum w220495
  rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul] at hs
  have hS1 : (∑ a ∈ R.support, ((R.coeff a).natAbs : ℝ)) ≤ 2 ^ g := by exact_mod_cast hsum
  have hA : (R.support.card : ℝ) ≤ 2 ^ g := by exact_mod_cast hcard
  have w463900 : Real.log (R.support.card : ℝ) ≤ R.support.card := Real.log_le_self (Nat.cast_nonneg _)
  have hB : (0 : ℝ) ≤ g * g * U := mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) w416294
  have hT : (((2 + g * g) * 2 ^ g : ℕ) : ℝ) ≤ (w456828.T 6 g : ℕ) := by exact_mod_cast w062266 g
  push_cast at hT
  have hAB : (R.support.card : ℝ) * (g * g * U) ≤ 2 ^ g * (g * g * U) := mul_le_mul_of_nonneg_right hA hB
  have h2U : (2 : ℝ) ^ g * 2 ≤ 2 ^ g * 2 * U := le_mul_of_one_le_right (by positivity) hU
  have hTU := mul_le_mul_of_nonneg_right hT w416294
  nlinarith

theorem ev : w858682.M.w537404 := by
  refine ⟨fun γ _ g R c U hγ hR hU hc => w501216 γ g R c U hγ hR hU hc, fun a b => ?_, fun n => ?_⟩
  · rw [w829395, w829395, w829395, div_eq_mul_inv]
    exact (logHeight₁_mul_le _ _).trans_eq (by rw [logHeight₁_inv])
  · rw [w829395]; exact w083233 n

end
end w858682.w757475
