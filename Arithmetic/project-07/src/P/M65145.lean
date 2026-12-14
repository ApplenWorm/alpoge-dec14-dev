module
public import P.M88718

@[expose] public section

noncomputable section
namespace w439130.v648205.w626428.w106244
open MvPolynomial
open scoped Polynomial

theorem v220082 (f : w260135) (z : ℤ × ℤ) :
    ((val f z : ℚ) : ℝ) = aeval ![(z.1 : ℝ), (z.2 : ℝ)] f := by
  have h : (![(z.1 : ℝ), (z.2 : ℝ)] : Fin 2 → ℝ) =
      algebraMap ℚ ℝ ∘ ![((z.1 : ℚ)), ((z.2 : ℚ))] := by
    funext i; fin_cases i <;> simp
  rw [h, aeval_algebraMap_apply]
  rfl

def slice (f : w260135) (u : ℝ) : Polynomial ℝ := aeval ![Polynomial.C u, Polynomial.X] f

theorem w328206 (f : w260135) (u t : ℝ) : (slice f u).eval t = aeval ![u, t] f := by
  induction f using MvPolynomial.induction_on with
  | C q => simp [slice]
  | add p q hp hq => simp_all [slice]
  | mul_X p n hp =>
    simp only [slice, map_mul, Polynomial.eval_mul] at hp ⊢
    rw [hp]; fin_cases n <;> simp

theorem w785290 (f : w260135) (u : ℝ) :
    Polynomial.derivative (slice f u) = slice (pderiv 1 f) u := by
  induction f using MvPolynomial.induction_on with
  | C q => simp [slice]
  | add p q hp hq => simp_all [slice]
  | mul_X p n hp =>
    simp only [slice, map_mul, Polynomial.derivative_mul, Derivation.leibniz, map_add,
      smul_eq_mul] at hp ⊢
    rw [hp]; fin_cases n <;> simp [pderiv_X] <;> ring

theorem w061364 (f : w260135) (u : ℝ) (k : ℕ) :
    Polynomial.derivative^[k] (slice f u) = slice ((pderiv 1)^[k] f) u := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, w785290, Function.iterate_succ_apply']

theorem w934671 (U : Finset ℤ) (M : ℝ) (hM : 0 ≤ M)
    (hU : ∀ u ∈ U, 1 ≤ u ∧ (u : ℝ) ≤ M) : (U.card : ℝ) ≤ M := by
  have hsub : U ⊆ Finset.Icc 1 ⌊M⌋ := fun u hu =>
    Finset.mem_Icc.2 ⟨(hU u hu).1, Int.le_floor.2 (hU u hu).2⟩
  have h1 := Finset.card_le_card hsub
  rw [Int.card_Icc, add_sub_cancel_right] at h1
  have h2 : ((⌊M⌋.toNat : ℕ) : ℤ) = ⌊M⌋ := Int.toNat_of_nonneg (Int.floor_nonneg.2 hM)
  have h3 : ((⌊M⌋.toNat : ℕ) : ℝ) = ((⌊M⌋ : ℤ) : ℝ) := by exact_mod_cast h2
  calc (U.card : ℝ) ≤ ((⌊M⌋.toNat : ℕ) : ℝ) := by exact_mod_cast h1
    _ ≤ M := by rw [h3]; exact Int.floor_le M

theorem w016812 (U : Finset ℤ) (M W : ℝ) (hW : 0 < W) (hM : 0 ≤ M)
    (hU : ∀ u ∈ U, 0 ≤ (u : ℝ) ∧ (u : ℝ) ≤ M)
    (h3 : ∀ x ∈ U, ∀ y ∈ U, ∀ z ∈ U, x ≠ y → x ≠ z → y ≠ z →
      |(x : ℝ) - y| < W → |(x : ℝ) - z| < W → |(y : ℝ) - z| < W → False) :
    (U.card : ℝ) ≤ 2 * (M / W + 1) := by
  classical
  set q : ℤ → ℤ := fun u => ⌊(u : ℝ) / W⌋ with hq
  have w337904 : ∀ x y : ℤ, q x = q y → |(x : ℝ) - y| < W := by
    intro x y h
    have := Int.abs_sub_lt_one_of_floor_eq_floor h
    rw [← sub_div, abs_div, abs_of_pos hW, div_lt_one hW] at this
    exact this
  have w423081 : ∀ b ∈ U.image q, (U.filter (fun a => q a = b)).card ≤ 2 := by
    intro b _
    by_contra hc
    rw [not_le] at hc
    obtain ⟨x, hx, y, hy, z, hz, hxy, hxz, hyz⟩ := Finset.two_lt_card.1 hc
    simp only [Finset.mem_filter] at hx hy hz
    exact h3 x hx.1 y hy.1 z hz.1 hxy hxz hyz (w337904 x y (hx.2.trans hy.2.symm))
      (w337904 x z (hx.2.trans hz.2.symm)) (w337904 y z (hy.2.trans hz.2.symm))
  have h1 := Finset.card_le_mul_card_image U 2 w423081
  have hsub : U.image q ⊆ Finset.Icc 0 ⌊M / W⌋ := by
    intro b hb
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 hb
    exact Finset.mem_Icc.2 ⟨Int.floor_nonneg.2 (div_nonneg (hU u hu).1 hW.le),
      Int.floor_le_floor (div_le_div_of_nonneg_right (hU u hu).2 hW.le)⟩
  have h2 := Finset.card_le_card hsub
  rw [Int.card_Icc, sub_zero] at h2
  have h0 : 0 ≤ ⌊M / W⌋ + 1 := by
    have := Int.floor_nonneg.2 (div_nonneg hM hW.le); omega
  have h5 : (((⌊M / W⌋ + 1).toNat : ℕ) : ℝ) = ((⌊M / W⌋ : ℤ) : ℝ) + 1 := by
    have : (((⌊M / W⌋ + 1).toNat : ℕ) : ℤ) = ⌊M / W⌋ + 1 := Int.toNat_of_nonneg h0
    exact_mod_cast this
  have h4 : ((U.image q).card : ℝ) ≤ M / W + 1 := by
    calc ((U.image q).card : ℝ) ≤ (((⌊M / W⌋ + 1).toNat : ℕ) : ℝ) := by exact_mod_cast h2
      _ ≤ M / W + 1 := by rw [h5]; linarith [Int.floor_le (M / W)]
  calc (U.card : ℝ) ≤ 2 * ((U.image q).card : ℝ) := by exact_mod_cast h1
    _ ≤ 2 * (M / W + 1) := by linarith

theorem w879449 (T : Finset (ℤ × ℤ)) (K : ℝ)
    (hK : ∀ u, ((T.filter (fun z => z.1 = u)).card : ℝ) ≤ K) :
    (T.card : ℝ) ≤ (T.image Prod.fst).card * K := by
  classical
  rw [Finset.card_eq_sum_card_fiberwise (f := Prod.fst) (t := T.image Prod.fst)
    (fun z hz => Finset.mem_coe.2 (Finset.mem_image_of_mem _ hz))]
  push_cast
  calc _ ≤ ∑ _b ∈ T.image Prod.fst, K := Finset.sum_le_sum fun b _ => hK b
    _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]

end w439130.v648205.w626428.w106244
