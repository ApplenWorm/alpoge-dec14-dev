import P.M36312

noncomputable section
namespace w439130.w906888
open NumberField Module

section w991617
variable (F : Type) [Field F] [NumberField F]

private lemma w678574 : (1 : ℝ) ≤ |(discr F : ℝ)| := by
  rw [← Int.cast_abs]
  exact_mod_cast Int.one_le_abs (discr_ne_zero F)

private lemma w904142 : 0 ≤ w836812 F :=
  div_nonneg (Real.log_nonneg (w678574 F)) (Nat.cast_nonneg _)

private lemma w250581 :
    Real.exp (w740804 F) = 6 * (finrank ℚ F : ℝ) ^ 2 * Real.exp (2 * w836812 F) := by
  have hd : (0 : ℝ) < finrank ℚ F := Nat.cast_pos.mpr finrank_pos
  unfold w740804 w640820
  rw [Real.exp_add, Real.exp_log (by positivity),
    show 2 * w836812 F = w836812 F + w836812 F by ring, Real.exp_add]
  ring

private lemma w116965 : 1 ≤ w740804 F := by
  have hd : (1 : ℝ) ≤ (finrank ℚ F : ℝ) ^ 2 :=
    one_le_pow₀ (Nat.one_le_cast.mpr finrank_pos)
  have he : 1 ≤ Real.exp (2 * w836812 F) :=
    Real.one_le_exp (by linarith [w904142 F])
  have w911673 : (6 : ℝ) ≤ Real.exp (w740804 F) := by
    rw [w250581]
    nlinarith
  by_contra h
  have := Real.exp_lt_exp.mpr (lt_of_not_ge h)
  linarith [Real.exp_one_lt_d9]

private lemma w155573 : 2 ≤ v436608 F := by
  unfold v436608; omega

private lemma w782200 : house ((0 : 𝓞 F) : F) = 0 := by
  simp [house]

end w991617

section Bounds

private lemma w671828 {m n r g : ℕ} (hm : m + 1 ≤ n) (hr : r ≤ 9 * g) (hg : 2 ≤ g) :
    30 * (m + 1) ^ 3 * (r + g) ≤ (100 * n * g) ^ (n + 3) := by
  have h1 : (m + 1) ^ 3 ≤ n ^ 3 := Nat.pow_le_pow_left hm 3
  have h5 : g ≤ g ^ 3 := Nat.le_self_pow (by norm_num) g
  have hpos : 1 ≤ 100 * n * g := by nlinarith
  calc 30 * (m + 1) ^ 3 * (r + g) ≤ 30 * n ^ 3 * (10 * g) := by gcongr; omega
    _ = 300 * (n ^ 3 * g) := by ring
    _ ≤ 1000000 * (n ^ 3 * g ^ 3) := Nat.mul_le_mul (by norm_num) (Nat.mul_le_mul_left _ h5)
    _ = (100 * n * g) ^ 3 := by ring
    _ ≤ (100 * n * g) ^ (n + 3) := Nat.pow_le_pow_right hpos (by omega)

private lemma w893924 {m n : ℕ} {g X : ℝ} (hm : m + 1 ≤ n) (hX : 0 ≤ X) :
    200 * ((m + 1 : ℕ) : ℝ) ^ 3 * (2 * 10 ^ 6 * g ^ 2 * X) ≤ 10 ^ 12 * (n : ℝ) ^ 6 * g ^ 2 * X := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
  have h1 : ((m + 1 : ℕ) : ℝ) ^ 3 ≤ (n : ℝ) ^ 6 :=
    (pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast hm) 3).trans
      (pow_le_pow_right₀ hn' (by norm_num))
  have hY : 0 ≤ g ^ 2 * X := by positivity
  have h2 := mul_le_mul_of_nonneg_right h1 hY
  have h3 : 0 ≤ (n : ℝ) ^ 6 * (g ^ 2 * X) := by positivity
  nlinarith

private lemma w921675 {ℓ r : ℝ} {n : ℕ} {g X : ℝ} (hn : 1 ≤ n) (hX : 0 ≤ X)
    (h : ℓ * r ≤ 2 * 10 ^ 6 * g ^ 2 * X) :
    ℓ * (r * (4 * n)) ≤ 10 ^ 12 * (n : ℝ) ^ 6 * g ^ 2 * X := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have h1 : (n : ℝ) ≤ (n : ℝ) ^ 6 := le_self_pow₀ hn' (by norm_num)
  have hY : 0 ≤ g ^ 2 * X := by positivity
  have h2 := mul_le_mul_of_nonneg_left h (by positivity : (0 : ℝ) ≤ 4 * n)
  have h3 := mul_le_mul_of_nonneg_right h1 hY
  have h4 : 0 ≤ (n : ℝ) ^ 6 * (g ^ 2 * X) := by positivity
  nlinarith

end Bounds

section Lifts
variable {F : Type} [Field F] [NumberField F]

private lemma w008806 {r k k' : ℕ} {ℓ B B' : ℝ} {P : MvPolynomial (Fin r) ℤ} (hk : k ≤ k')
    (hB : B ≤ B') (h : w465618 ℓ k P B) : w465618 ℓ k' P B' :=
  ⟨fun i => (h.1 i).trans hk, fun μ => (h.2 μ).trans hB⟩

private lemma w254388 {r m : ℕ} (ℓ : ℝ) (x : 𝓞 F) {η : MvPolynomial (Fin r) (𝓞 F)}
    (h : w923389 m η (MvPolynomial.C x)) : w521189 ℓ m η (house (x : F)) := by
  intro μ hμ
  rw [h μ hμ, MvPolynomial.coeff_C]
  split_ifs with h0
  · subst h0
    simp
  · rw [w782200, zero_mul]
    exact house_nonneg _

private lemma w212702 (hN : w567924) {r : ℕ} {s : Fin r → 𝓞 F} {ℓ Λ : ℝ}
    (hP : v381033 s ℓ Λ) :
    Function.Surjective (fun P : MvPolynomial (Fin r) ℤ => MvPolynomial.aeval s P) := by
  intro x
  obtain ⟨c, hc, -⟩ := hP.w215121.lift x
  obtain ⟨P, -, hPc⟩ := (hN F r 0 0 0 s ℓ (∑ J, |(c J : ℝ)| * Real.exp (ℓ * J.card)) 0
    hP.w671160).2.2 c fun J =>
      Finset.single_le_sum (f := fun J => |(c J : ℝ)| * Real.exp (ℓ * J.card))
        (fun J _ => by positivity) (Finset.mem_univ J)
  exact ⟨P, hPc.trans hc⟩

end Lifts

theorem w364831 : w500057 := by
  unfold w500057 w894115
  intro w877461 w912555 w573414 w944823 F _ _ n K hn
  have h0 : house (((0 : 𝓞 F) : 𝓞 F) : F) ≤ Real.exp (3 * w740804 F) := by
    rw [w782200]
    exact (Real.exp_pos _).le
  obtain ⟨r, s, i₁, i₂, v, ℓ, hr, -, -, hoff, hP⟩ := w877461 F K 0 h0
  have hg := w155573 F
  have hX : 0 ≤ w740804 F + Real.log ((K : ℝ) + 1) := by
    have := w116965 F
    have : 0 ≤ Real.log ((K : ℝ) + 1) :=
      Real.log_nonneg (by linarith [(Nat.cast_nonneg K : (0 : ℝ) ≤ K)])
    linarith
  have hsurj := w212702 w912555 hP
  refine ⟨⟨r * (4 * n), ?_, fun j => s (finProdFinEquiv.symm j).1, ℓ, fun j => hP.w671160 _, ?_,
    fun j u hu => hoff _ u hu, fun m hm => Classical.choice ?_⟩⟩
  · calc r * (4 * n) ≤ 9 * v436608 F * (4 * n) := Nat.mul_le_mul_right _ hr
      _ ≤ 40 * n * v436608 F := by nlinarith
  · refine ⟨hP.size.1, ?_⟩
    unfold w618856
    push_cast
    exact w921675 hn hX hP.size.2.1
  · have hm' : m + 1 ≤ n := hm
    refine w944823 F r (m + 1) (4 * n) s ℓ _ _ (Nat.succ_pos m) (by omega) fun x hx => ?_
    obtain ⟨P, hPx⟩ := hx r s hsurj
    have w513829 : w923389 (m + 1) (w576920 s P) (MvPolynomial.C x) := hPx
    obtain ⟨P', w976730, w216837⟩ :=
      w573414 F r (m + 1) s ℓ _ (house (x : F)) hP (house_nonneg _) P (w254388 ℓ x w513829)
    refine ⟨P', fun μ hμ => (w976730 μ hμ).trans (w513829 μ hμ), w008806 (by omega) ?_ w216837⟩
    have hT : 30 * ((m + 1 : ℕ) : ℝ) ^ 3 * ((r : ℝ) + v436608 F) ≤ w213190 F n := by
      unfold w213190
      exact_mod_cast w671828 hm' hr hg
    have hH : 200 * ((m + 1 : ℕ) : ℝ) ^ 3 *
        (2 * 10 ^ 6 * (v436608 F : ℝ) ^ 2 * (w740804 F + Real.log ((K : ℝ) + 1))) ≤
          w618856 F n K := by
      unfold w618856
      exact w893924 hm' hX
    exact add_le_add (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hT) (house_nonneg _))
      (Real.exp_le_exp.mpr hH)

end w439130.w906888
