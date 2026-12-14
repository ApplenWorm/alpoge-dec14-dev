import P.M97681
import P.M95901

noncomputable section
namespace w439130.w906888
open NumberField Module MvPolynomial Finset w959244

section w656071

private lemma w547410 {R : Type} [CommRing R] {r : ℕ} (i₁ : Fin r) (a : Fin r → R)
    (h : Fin r → MvPolynomial (Fin r) R) (ha : a i₁ = 0) (hh : h i₁ = 0) :
    w423388 i₁ a h i₁ = X i₁ := by
  simp [w423388, ha, hh]

private lemma w857475 {F : Type} [Field F] {r : ℕ}
    (s : Fin r → 𝓞 F) (P : MvPolynomial (Fin r) ℤ) : constantCoeff (w576920 s P) = aeval s P := by
  unfold w576920
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => rw [map_add, map_add, map_add, hp, hq]
  | mul_X p n hp => rw [map_mul, map_mul, map_mul, hp]; simp

private lemma w185956 {R : Type} [CommRing R] {r : ℕ} (s : Finset (Fin r)) (e : Fin r → ℕ) :
    ∏ i ∈ s, (X i : MvPolynomial (Fin r) R) ^ e i =
      monomial (∑ i ∈ s, Finsupp.single i (e i)) 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [prod_insert ha, sum_insert ha, ih, X_pow_eq_monomial, monomial_mul_monomial, one_mul]

private lemma w870771 {R : Type} [CommRing R] {r : ℕ} (i₁ : Fin r) (c : R) (a : ℕ) :
    (C c + X i₁ : MvPolynomial (Fin r) R) ^ a =
      ∑ k ∈ range (a + 1), C (c ^ (a - k) * (a.choose k : R)) * X i₁ ^ k := by
  rw [add_comm, add_pow]
  refine sum_congr rfl fun k _ => ?_
  rw [map_mul, map_pow, map_natCast]; ring

private lemma w323519 {r : ℕ} (i₁ : Fin r) (μ : Fin r →₀ ℕ) :
    let b := ∑ i ∈ univ.erase i₁, Finsupp.single i (μ i)
    b i₁ = 0 ∧ (∀ j, j ≠ i₁ → b j = μ j) ∧ μ = Finsupp.single i₁ (μ i₁) + b := by
  classical
  intro b
  have hb : ∀ j, b j = if j = i₁ then 0 else μ j := by
    intro j
    simp only [b, Finsupp.coe_finsetSum, Finset.sum_apply, Finsupp.single_apply]
    rw [sum_ite_eq']
    by_cases hj : j = i₁ <;> simp [hj]
  refine ⟨by rw [hb, ite_eq_left rfl], fun j hj => by rw [hb, ite_eq_right hj], ?_⟩
  ext j
  rw [Finsupp.add_apply, hb, Finsupp.single_apply]
  by_cases hj : j = i₁
  · subst hj; simp
  · simp [hj, Ne.symm hj]

private lemma w124310 {R : Type} [CommRing R] {r : ℕ} (i₁ i₂ : Fin r) (w713276 : i₁ ≠ i₂)
    (c : R) (μ ν : Fin r →₀ ℕ) :
    (ν = μ → ((C c + X i₁) ^ μ i₁ * ∏ i ∈ univ.erase i₁, X i ^ μ i :
        MvPolynomial (Fin r) R).coeff ν = 1) ∧
    (ν ≠ μ → ¬ w900437 i₁ i₂ ν μ → ((C c + X i₁) ^ μ i₁ * ∏ i ∈ univ.erase i₁, X i ^ μ i :
        MvPolynomial (Fin r) R).coeff ν = 0) := by
  classical
  obtain ⟨hb1, hbj, hμ⟩ := w323519 i₁ μ
  set b := ∑ i ∈ univ.erase i₁, Finsupp.single i (μ i) with w860044
  set a := μ i₁ with w692773
  have hcoeff : ((C c + X i₁) ^ a * ∏ i ∈ univ.erase i₁, X i ^ μ i :
      MvPolynomial (Fin r) R).coeff ν = if b ≤ ν then ∑ k ∈ range (a + 1),
        c ^ (a - k) * (a.choose k : R) * (if Finsupp.single i₁ k = ν - b then 1 else 0) else 0 := by
    rw [w185956, ← w860044, w870771, coeff_mul_monomial']
    split_ifs with h
    · rw [mul_one, coeff_sum]
      refine sum_congr rfl fun k _ => ?_
      rw [coeff_C_mul, coeff_X_pow]
    · rfl
  have w365541 : ∀ k, b + Finsupp.single i₁ k = Finsupp.single i₁ k + b := fun k => add_comm _ _
  refine ⟨fun hνμ => ?_, fun hνμ hE => ?_⟩
  · rw [hcoeff, hνμ, ite_eq_left (by rw [hμ]; exact le_add_self)]
    have hsub : μ - b = Finsupp.single i₁ a := by
      conv_lhs => rw [hμ]
      rw [add_tsub_cancel_right]
    rw [hsub, sum_eq_single a]
    · simp
    · intro k _ hk
      rw [ite_eq_right fun h => hk (Finsupp.single_injective i₁ h), mul_zero]
    · intro h; exact absurd (mem_range.2 (Nat.lt_succ_self a)) h
  · rw [hcoeff]
    split_ifs with w040218
    · refine sum_eq_zero fun k hk => ?_
      rw [ite_eq_right, mul_zero]
      intro hk'
      have hν : ν = Finsupp.single i₁ k + b := by rw [hk', tsub_add_cancel_of_le w040218]
      have hka : k ≤ a := Nat.lt_succ_iff.1 (mem_range.1 hk)
      rcases lt_or_eq_of_le hka with hlt | heq
      · apply hE
        right
        have e1 : ν i₁ = k := by rw [hν]; simp [hb1]
        have e2 : ν i₂ = μ i₂ := by
          rw [hν, hμ]; simp [w713276]
        have w694113 : ν.degree = k + b.degree := by rw [hν, map_add, Finsupp.degree_single]
        have w033666 : μ.degree = a + b.degree := by
          conv_lhs => rw [hμ]
          rw [map_add, Finsupp.degree_single]
        refine ⟨?_, e2, ?_⟩
        · rw [e1, w694113, w033666]; omega
        · rw [e1]; omega
      · exact hνμ (by rw [hν, heq, ← hμ])
    · rfl

end w656071

section Bounds

private lemma w225556 {r m : ℕ} (μ : Fin r →₀ ℕ) :
    μ ∈ w891010 r m ↔ 1 ≤ μ.degree ∧ μ.degree < m := by
  simp only [w891010, mem_biUnion, mem_Ico, mem_finsuppAntidiag, subset_univ, and_true,
    Finsupp.degree_eq_sum]
  constructor
  · rintro ⟨k, hk, rfl⟩; exact hk
  · intro h; exact ⟨_, h, rfl⟩

private lemma w404451 {r : ℕ} (i₁ i₂ : Fin r) (μ : Fin r →₀ ℕ) : ¬ w900437 i₁ i₂ μ μ := by
  unfold w900437 w636965; omega

private lemma w070410 {r : ℕ} (i₁ i₂ : Fin r) (μ : Fin r →₀ ℕ) : ¬ w636965 i₁ i₂ 0 μ := by
  unfold w636965; simp

private lemma w645432 {r : ℕ} {i₁ i₂ : Fin r} {μ : Fin r →₀ ℕ}
    (h : w900437 i₁ i₂ 0 μ) : μ.degree = μ i₁ := by
  have hle := Finsupp.le_degree i₁ μ
  unfold w900437 w636965 at h; simp at h; omega

private lemma w362902 {m r : ℕ} {ℓ β A : ℝ} (hm : 2 ≤ m) (hℓ : 0 ≤ ℓ) (hβ : 0 ≤ β)
    (hA : ℓ + 3 * β + 3 * m * (r + 3) ≤ A) :
    (m : ℝ) ^ r * Real.exp β * ((1 + (m : ℝ) ^ r * Real.exp β) * (4 * Real.exp (ℓ + A)) ^ m) ^ m ≤
      Real.exp (6 * m ^ 2 * A) := by
  have hm' : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  have w670618 : (m : ℝ) ^ r ≤ Real.exp (r * m) := by
    rw [Real.exp_nat_mul]
    exact pow_le_pow_left₀ (Nat.cast_nonneg _) (by linarith [Real.add_one_le_exp (m : ℝ)]) r
  have he1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have ha : (m : ℝ) ^ r * Real.exp β ≤ Real.exp (r * m + β) := by
    rw [Real.exp_add]; exact mul_le_mul_of_nonneg_right w670618 (Real.exp_pos _).le
  have w350689 : 1 + (m : ℝ) ^ r * Real.exp β ≤ Real.exp (r * m + β + 1) := by
    have h1 : 1 ≤ Real.exp (r * m + β) := Real.one_le_exp (by positivity)
    rw [Real.exp_add (r * m + β) 1]
    nlinarith [mul_le_mul_of_nonneg_left he1 (Real.exp_pos (r * m + β)).le]
  have hY : 4 * Real.exp (ℓ + A) ≤ Real.exp (ℓ + A + 2) := by
    have h4 : (4 : ℝ) ≤ Real.exp 2 := by
      rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
      nlinarith [mul_le_mul he1 he1 (by norm_num) (Real.exp_pos 1).le]
    calc 4 * Real.exp (ℓ + A) ≤ Real.exp 2 * Real.exp (ℓ + A) :=
          mul_le_mul_of_nonneg_right h4 (Real.exp_pos _).le
      _ = Real.exp (ℓ + A + 2) := by rw [← Real.exp_add]; ring_nf
  have w556062 : (4 * Real.exp (ℓ + A)) ^ m ≤ Real.exp (m * (ℓ + A + 2)) := by
    rw [Real.exp_nat_mul]; exact pow_le_pow_left₀ (by positivity) hY m
  have hK : (1 + (m : ℝ) ^ r * Real.exp β) * (4 * Real.exp (ℓ + A)) ^ m ≤
      Real.exp (r * m + β + 1 + m * (ℓ + A + 2)) := by
    calc _ ≤ Real.exp (r * m + β + 1) * Real.exp (m * (ℓ + A + 2)) :=
          mul_le_mul w350689 w556062 (by positivity) (Real.exp_pos _).le
      _ = _ := (Real.exp_add _ _).symm
  have w691230 : ((1 + (m : ℝ) ^ r * Real.exp β) * (4 * Real.exp (ℓ + A)) ^ m) ^ m ≤
      Real.exp (m * (r * m + β + 1 + m * (ℓ + A + 2))) := by
    rw [Real.exp_nat_mul]; exact pow_le_pow_left₀ (by positivity) hK m
  have w264725 : (m : ℝ) ^ r * Real.exp β *
      ((1 + (m : ℝ) ^ r * Real.exp β) * (4 * Real.exp (ℓ + A)) ^ m) ^ m ≤
      Real.exp (r * m + β + m * (r * m + β + 1 + m * (ℓ + A + 2))) := by
    calc _ ≤ Real.exp (r * m + β) * Real.exp (m * (r * m + β + 1 + m * (ℓ + A + 2))) :=
          mul_le_mul ha w691230 (by positivity) (Real.exp_pos _).le
      _ = _ := (Real.exp_add _ _).symm
  refine w264725.trans (Real.exp_le_exp.2 ?_)
  have w304552 : (0 : ℝ) ≤ (m : ℝ) ^ 2 := sq_nonneg _
  have w106705 := mul_le_mul_of_nonneg_left hA w304552
  have e1 : (r : ℝ) * m ≤ m ^ 3 * r := by nlinarith [mul_nonneg hr0 (by linarith : (0:ℝ) ≤ m - 1)]
  have e2 : (m : ℝ) * (r * m) ≤ m ^ 3 * r := by
    nlinarith [mul_nonneg hr0 (by linarith : (0:ℝ) ≤ m - 1)]
  have w694113 : β ≤ m ^ 2 * β := by nlinarith [mul_nonneg hβ (by nlinarith : (0:ℝ) ≤ (m:ℝ) ^ 2 - 1)]
  have w033666 : (m : ℝ) * β ≤ m ^ 2 * β := by
    nlinarith [mul_nonneg hβ (by nlinarith : (0:ℝ) ≤ (m:ℝ) ^ 2 - m)]
  have w574061 : (m : ℝ) ≤ m ^ 3 := by nlinarith
  have w727708 : (m : ℝ) ^ 2 ≤ m ^ 3 := by nlinarith
  nlinarith

private lemma w910042 {F : Type} [Field F] [NumberField F] {r : ℕ} (ℓ A : ℝ)
    {i₁ i₂ : Fin r} (w713276 : i₁ ≠ i₂) (μ : Fin r →₀ ℕ) (Γ : Fin r → MvPolynomial (Fin r) F)
    (h1 : w683979 ℓ (Γ i₁) ≤ 8 * Real.exp (ℓ - A)) (h2 : w683979 ℓ (Γ i₂) ≤ 8 * Real.exp (ℓ + A))
    (h3 : ∀ i, i ≠ i₂ → w683979 ℓ (Γ i) ≤ 8 * Real.exp ℓ) :
    w683979 ℓ (∏ i, Γ i ^ μ i) ≤
      8 ^ μ.degree * Real.exp (ℓ * μ.degree - ((μ i₁ : ℝ) - μ i₂) * A) := by
  classical
  set w : Fin r → ℝ := fun i => if i = i₁ then -A else if i = i₂ then A else 0 with hw
  have hΓ : ∀ i, w683979 ℓ (Γ i) ≤ 8 * Real.exp (ℓ + w i) := by
    intro i
    by_cases hi1 : i = i₁
    · subst hi1; simpa [hw, sub_eq_add_neg] using h1
    · by_cases w264240 : i = i₂
      · subst w264240; simpa [hw, hi1] using h2
      · simpa [hw, hi1, w264240] using h3 i w264240
  have w167635 : ∀ i, (μ i : ℝ) * (ℓ + w i) = ℓ * μ i + ((if i = i₁ then -((μ i₁ : ℝ) * A) else 0) +
      (if i = i₂ then (μ i₂ : ℝ) * A else 0)) := by
    intro i
    by_cases hi1 : i = i₁
    · subst hi1; simp [hw, w713276]; ring
    · by_cases w264240 : i = i₂
      · subst w264240; simp [hw, hi1]; ring
      · simp [hw, hi1, w264240]; ring
  have hsum : ∑ i, (μ i : ℝ) * (ℓ + w i) = ℓ * μ.degree - ((μ i₁ : ℝ) - μ i₂) * A := by
    rw [sum_congr rfl fun i _ => w167635 i, sum_add_distrib, sum_add_distrib, ← mul_sum]
    simp only [sum_ite_eq', mem_univ, ite_true, Finsupp.degree_eq_sum, Nat.cast_sum]
    ring
  calc w683979 ℓ (∏ i, Γ i ^ μ i) ≤ ∏ i, w683979 ℓ (Γ i ^ μ i) := w018285 _ _ _
    _ ≤ ∏ i, (8 * Real.exp (ℓ + w i)) ^ μ i :=
        prod_le_prod₀ (fun i _ => w339589 _ _) fun i _ =>
          (w986550 _ _ _).trans (pow_le_pow_left₀ (w339589 _ _) (hΓ i) _)
    _ = 8 ^ μ.degree * Real.exp (∑ i, (μ i : ℝ) * (ℓ + w i)) := by
      rw [Real.exp_sum, Finsupp.degree_eq_sum, ← prod_pow_eq_pow_sum, ← prod_mul_distrib]
      refine prod_congr rfl fun i _ => ?_
      rw [mul_pow, Real.exp_nat_mul]
    _ = _ := by rw [hsum]

private lemma w261324 {F : Type} [Field F] [NumberField F] {r m : ℕ} {s : Fin r → 𝓞 F}
    {i₁ i₂ : Fin r} {β A : ℝ} (N : v092584 s m i₁ i₂ β A) (ℓ : ℝ) (hℓ : 0 ≤ ℓ) (hA : 0 ≤ A)
    (w393177 : β ≤ A) (hm : 1 ≤ m) (i : Fin r) :
    w683979 ℓ (N.w324956 i) ≤ (1 + (m : ℝ) ^ r * Real.exp β) * (4 * Real.exp (ℓ + A)) ^ m := by
  set ι := algebraMap (𝓞 F) F
  set y : Fin r → MvPolynomial (Fin r) F := fun j => map ι (X j - C (N.a j) * X i₁) with hy
  have w560890 : N.w324956 i = y i + aeval y (map ι (N.h i)) := by
    simp only [v092584.w324956, w423388, w359670, map_add, aeval_X, y, ι]
  set Y := 4 * Real.exp (ℓ + A) with w850221
  have w722820 : 1 ≤ Y := by
    have := Real.one_le_exp (by linarith : 0 ≤ ℓ + A); rw [w850221]; linarith
  have hX : ∀ j, w683979 ℓ (X j : MvPolynomial (Fin r) F) ≤ Real.exp ℓ := by
    intro j
    have h := w592446 (F := F) ℓ (Finsupp.single j 1) 1
    rw [← X, Finsupp.degree_single, Nat.cast_one, mul_one] at h
    exact h.trans (by have := w336854 (F := F); nlinarith [Real.exp_pos ℓ])
  have ha : ∀ j, house (ι (N.a j)) ≤ 3 * Real.exp A := by
    intro j
    by_cases hj : j = i₂
    · subst hj; exact w050283 _ fun w => (N.w079752 w).2
    · have := N.w256299 j hj
      have h2 : Real.exp β ≤ Real.exp A := Real.exp_le_exp.2 w393177
      have h3 := Real.exp_pos A
      exact this.trans (by linarith)
  have w931535 : ∀ j, w683979 ℓ (y j) ≤ Y := by
    intro j
    have e : y j = X j - C (ι (N.a j)) * X i₁ := by simp [y]
    rw [e]
    refine (w344605 _ _ _).trans ?_
    have h1 := (w072026 ℓ (C (ι (N.a j))) (X i₁)).trans
      (mul_le_mul ((w761322 _ _).trans (ha j)) (hX i₁) (w339589 _ _) (by positivity))
    have h2 := hX j
    have w354342 : Real.exp (ℓ + A) = Real.exp ℓ * Real.exp A := Real.exp_add ℓ A
    have hA1 : 1 ≤ Real.exp A := Real.one_le_exp hA
    rw [w850221, w354342]
    nlinarith [Real.exp_pos ℓ]
  have hh : w683979 ℓ (aeval y (map ι (N.h i))) ≤ (m : ℝ) ^ r * Real.exp β * Y ^ m := by
    refine w876156 ℓ y _ (fun κ hκ => ?_) (fun κ => ?_) w931535 w722820
    · have hκ' := support_map_subset _ _ hκ
      have := le_totalDegree hκ'
      have h2 := (N.w517867 i).2
      have h3 : κ.degree = κ.sum fun _ e => e := Finsupp.degree_apply κ
      omega
    · rw [coeff_map]; exact N.h_le i κ
  rw [w560890]
  refine (w485813 _ _ _).trans ?_
  have w556062 : Y ≤ Y ^ m := by
    calc Y = Y ^ 1 := (pow_one Y).symm
      _ ≤ Y ^ m := pow_le_pow_right₀ w722820 hm
  have := w931535 i
  nlinarith [pow_nonneg (by linarith : (0 : ℝ) ≤ Y) m]

end Bounds

private lemma w357387 {R : Type} [CommRing R] {r r' : ℕ}
    {Φ : Fin r' → MvPolynomial (Fin r) R} (hΦ : ∀ i, constantCoeff (Φ i) = 0)
    (f : MvPolynomial (Fin r') R) : constantCoeff (aeval Φ f) = constantCoeff f := by
  induction f using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => rw [map_add, map_add, map_add, hp, hq]
  | mul_X p n hp => rw [map_mul, map_mul, map_mul, hp, aeval_X, hΦ n]; simp

theorem w889598 : w779152 := by
  intro hSR w006444 F _ _ r m s i₁ i₂ ℓ β A N Φ γ w713276 hℓ hβ hA hinv w528902 hγ hcov μ hμ M
  classical
  set ι : 𝓞 F →+* F := algebraMap (𝓞 F) F with hι
  set G := w423388 i₁ N.a N.h with hG
  set G' : Fin r → MvPolynomial (Fin r) F := fun i => map ι (G i) with hG'
  set Φ' : Fin r → MvPolynomial (Fin r) F := fun i => map ι (Φ i) with w763155
  have w153421 : w521411 m Φ' G' := w611350 ι hinv
  have w120671 : ∀ i, constantCoeff (Φ' i) = 0 := fun i => (w153421.1 i).1
  have w736210 : ∀ i, constantCoeff (G' i) = 0 := fun i => (w153421.1 i).2
  have w337739 : Function.Injective ι := RingOfIntegers.coe_injective
  obtain ⟨hμ1, hμm⟩ := (w225556 μ).1 hμ
  have w304552 : 2 ≤ m := by omega
  have w671926 : 0 ≤ A := by nlinarith
  have w393177 : β ≤ A := by nlinarith
  obtain ⟨Γ, w188411, w032021, w575166, w769548⟩ := hSR F r m s i₁ i₂ ℓ β A N w713276 hℓ hβ hA
  have w817078 : ∀ ν : Fin r →₀ ℕ, ν.degree < m → ¬ w636965 i₁ i₂ ν μ →
      (aeval Φ' (∏ i, Γ i ^ μ i)).coeff ν = if ν = μ then 1 else 0 :=
    fun ν hν hD => w006444 F r m i₁ i₂ Φ' G' Γ w713276 w153421 w188411 μ ν hν hD
  have hrel : ∀ i, ∃ P : MvPolynomial (Fin r) ℤ, i ≠ i₁ → w923389 m (w576920 s P) (G i) := by
    intro i
    by_cases hi : i = i₁
    · exact ⟨0, fun h => absurd hi h⟩
    · obtain ⟨P, hP⟩ := N.rel i hi; exact ⟨P, fun _ => hP⟩
  choose w682678 w895930 using hrel
  have hGX : G' i₁ = X i₁ := by
    simp only [G', G, w547410 i₁ N.a N.h N.first.1 N.first.2, map_X]
  have w806134 : ∀ i, w923389 m (aeval Φ' (G' i)) (X i) := by
    intro i; have := (w153421.2 (X i)).1; rwa [aeval_X] at this
  set pure : Prop := μ.degree = μ i₁ with hpure
  set Q : MvPolynomial (Fin r) ℤ :=
    if pure then 0 else X i₁ ^ μ i₁ * ∏ i ∈ univ.erase i₁, w682678 i ^ μ i with hQ
  set w430135 := aeval Φ' (map ι (w576920 s Q)) with w645461
  have w977085 : pure → w430135 = 0 := by
    intro h; simp [w430135, Q, h, w576920]
  have w493792 : ¬ pure → ∀ ν : Fin r →₀ ℕ, ν.degree < m →
      (ν = μ → w430135.coeff ν = 1) ∧ (ν ≠ μ → ¬ w900437 i₁ i₂ ν μ → w430135.coeff ν = 0) := by
    intro hp ν hν
    set Ψ : MvPolynomial (Fin r) ℤ →+* MvPolynomial (Fin r) F :=
      (aeval Φ').toRingHom.comp ((map ι).comp (aeval fun i => C (s i) + X i).toRingHom) with hΨ
    have w830239 : w430135 = Ψ (X i₁) ^ μ i₁ * ∏ i ∈ univ.erase i₁, Ψ (w682678 i) ^ μ i := by
      rw [w645461, hQ, ite_eq_right hp]
      change Ψ (X i₁ ^ μ i₁ * ∏ i ∈ univ.erase i₁, w682678 i ^ μ i) = _
      rw [map_mul, map_pow, map_prod]
      simp_rw [map_pow]
    have w564872 : w923389 m (Ψ (X i₁)) (C (ι (s i₁)) + X i₁) := by
      have e : Ψ (X i₁) = C (ι (s i₁)) + aeval Φ' (G' i₁) := by
        rw [hGX]; simp [Ψ]
      rw [e]; exact w999739 (w199223 m _) (w806134 i₁)
    have w934443 : ∀ i ∈ univ.erase i₁, w923389 m (Ψ (w682678 i) ^ μ i) (X i ^ μ i) := by
      intro i hi
      have hi' : i ≠ i₁ := ne_of_mem_erase hi
      refine w917995 (w404447 ?_ (w806134 i)) _
      exact w935829 w120671 (w883025 ι (w895930 i hi'))
    have w513829 : w923389 m w430135 ((C (ι (s i₁)) + X i₁) ^ μ i₁ * ∏ i ∈ univ.erase i₁, X i ^ μ i) := by
      rw [w830239]; exact w439182 (w917995 w564872 _) (w445517 _ w934443)
    obtain ⟨h1, h2⟩ := w124310 i₁ i₂ w713276 (ι (s i₁)) μ ν
    exact ⟨fun e => (w513829 ν hν).trans (h1 e), fun e hE => (w513829 ν hν).trans (h2 e hE)⟩
  set lead : 𝓞 F := if pure then γ else 1 with hlead
  set W : MvPolynomial (Fin r) F := C (ι ((M : 𝓞 F) * lead)) * ∏ i, Γ i ^ μ i with hW
  set w333408 := aeval Φ' W with w673740
  have w912197 : ∀ ν : Fin r →₀ ℕ, ν.degree < m → ¬ w636965 i₁ i₂ ν μ →
      w333408.coeff ν = if ν = μ then ι ((M : 𝓞 F) * lead) else 0 := by
    intro ν hν hD
    rw [w673740, hW, map_mul, aeval_C, algebraMap_eq, coeff_C_mul, w817078 ν hν hD]
    split_ifs <;> simp
  choose w283547 hzr using fun ν : Fin r →₀ ℕ =>
    w901246 γ w528902 (w333408.coeff ν - (M : F) * w430135.coeff ν)
  set S := (w891010 r m).filter fun ν => w900437 i₁ i₂ ν μ with hS
  have w698745 : μ ∉ S := fun h => w404451 i₁ i₂ μ (mem_filter.1 h).2
  obtain ⟨z, hz⟩ : ∃ z : MvPolynomial (Fin r) (𝓞 F),
      z = ∑ ν ∈ S, monomial ν (w283547 ν) + (if pure then monomial μ (M : 𝓞 F) else 0) := ⟨_, rfl⟩
  have w055033 : ∀ ν ∈ S, z.coeff ν = w283547 ν := by
    intro ν hν
    have hne' : μ ≠ ν := fun h => w698745 (h ▸ hν)
    rw [hz, coeff_add', coeff_sum]
    split_ifs <;> simp [coeff_monomial, hν, hne']
  have w682368 : z.coeff μ = if pure then (M : 𝓞 F) else 0 := by
    rw [hz, coeff_add', coeff_sum]
    split_ifs <;> simp [coeff_monomial, w698745]
  have w884877 : ∀ ν, ν ∉ S → ν ≠ μ → z.coeff ν = 0 := by
    intro ν hν hne'
    rw [hz, coeff_add', coeff_sum]
    split_ifs <;> simp [coeff_monomial, hν, Ne.symm hne']
  obtain ⟨P', hP'⟩ := hγ (aeval G z)
  set P : MvPolynomial (Fin r) ℤ := C M * Q + P' with hP
  set T := map ι (w576920 s P) with hT
  have w107377 : T = C (M : F) * map ι (w576920 s Q) + map ι (w576920 s P') := by
    simp [T, P, w576920]
  have w721131 : ∀ ν : Fin r →₀ ℕ, ν.degree < m →
      (aeval Φ' T).coeff ν = (M : F) * w430135.coeff ν + ι γ * ι (z.coeff ν) := by
    have h1 : w923389 m (map ι (w576920 s P')) (C (ι γ) * aeval G' (map ι z)) := by
      have := w883025 ι hP'
      rwa [map_mul, map_C, w359670] at this
    have h2 : w923389 m (aeval Φ' (map ι (w576920 s P'))) (C (ι γ) * map ι z) := by
      refine w404447 (w935829 w120671 h1) ?_
      rw [map_mul, aeval_C, algebraMap_eq]
      exact w439182 (w199223 m _) (w153421.2 _).1
    intro ν hν
    rw [w107377, map_add, map_mul, aeval_C, algebraMap_eq, coeff_add', coeff_C_mul, h2 ν hν,
      coeff_C_mul, coeff_map]
  obtain ⟨e, he⟩ : ∃ e : (Fin r →₀ ℕ) → F,
      e = fun ν => ι γ * ι (w283547 ν) + (M : F) * w430135.coeff ν - w333408.coeff ν := ⟨_, rfl⟩
  have w133590 : ∀ ν, house (e ν) ≤ Real.exp β := by
    intro ν
    have h : e ν = -((w333408.coeff ν - (M : F) * w430135.coeff ν) - (γ : F) * (w283547 ν : F)) := by
      rw [he]; ring
    rw [h, w685759]; exact (hzr ν).trans hcov
  obtain ⟨E, hE⟩ : ∃ E : MvPolynomial (Fin r) F, E = ∑ ν ∈ S, monomial ν (e ν) := ⟨_, rfl⟩
  have w131366 : ∀ κ, E.coeff κ = if κ ∈ S then e κ else 0 := by
    intro κ; rw [hE]; simp [coeff_monomial]
  have w368231 : ∀ κ : Fin r →₀ ℕ, κ.degree < m → κ ∉ S → ¬ w636965 i₁ i₂ κ μ := by
    intro κ hκ hS' hD
    by_cases h0 : κ.degree = 0
    · rw [(Finsupp.degree_eq_zero_iff κ).1 h0] at hD; exact w070410 i₁ i₂ μ hD
    · exact hS' (mem_filter.2 ⟨(w225556 κ).2 ⟨by omega, hκ⟩, Or.inl hD⟩)
  have w882707 : ∀ κ : Fin r →₀ ℕ, κ.degree < m → κ ∉ S → ¬ pure → ¬ w900437 i₁ i₂ κ μ := by
    intro κ hκ hS' hp w745764
    by_cases h0 : κ.degree = 0
    · rw [(Finsupp.degree_eq_zero_iff κ).1 h0] at w745764; exact hp (w645432 w745764)
    · exact hS' (mem_filter.2 ⟨(w225556 κ).2 ⟨by omega, hκ⟩, w745764⟩)
  have w671820 : ∀ κ : Fin r →₀ ℕ, κ.degree < m → κ ∉ S → κ ≠ μ → w430135.coeff κ = 0 := by
    intro κ hκ hS' hne'
    by_cases hp : pure
    · rw [w977085 hp, w711052]
    · exact (w493792 hp κ hκ).2 hne' (w882707 κ hκ hS' hp)
  have hJ2 : w923389 m (aeval Φ' T) (w333408 + E) := by
    intro κ hκ
    rw [w721131 κ hκ, coeff_add', w131366]
    by_cases w739943 : κ ∈ S
    · rw [ite_eq_left w739943, w055033 κ w739943, he]; ring
    · rw [ite_eq_right w739943, add_zero, w912197 κ hκ (w368231 κ hκ w739943)]
      by_cases w274686 : κ = μ
      · rw [ite_eq_left w274686, w274686, w682368]
        by_cases hp : pure
        · rw [w977085 hp, w711052]; simp [lead, hp]; ring
        · rw [(w493792 hp μ hμm).1 rfl]; simp [lead, hp]
      · rw [ite_eq_right w274686, w671820 κ hκ w739943 w274686, w884877 κ w739943 w274686]; simp
  have w602375 : w923389 m T (W + aeval G' E) := by
    have h1 : w923389 m T (aeval G' (aeval Φ' T)) := w934898 (w153421.2 T).2
    have h2 : w923389 m (aeval G' (aeval Φ' T)) (aeval G' (w333408 + E)) := w935829 w736210 hJ2
    have h3 : w923389 m (aeval G' (w333408 + E)) (W + aeval G' E) := by
      rw [map_add]; exact w999739 (w153421.2 W).2 (w199223 m _)
    exact w404447 h1 (w404447 h2 h3)
  have w698234 : ∀ ν, ι ((aeval Φ (w576920 s P)).coeff ν) = (aeval Φ' T).coeff ν := by
    intro ν; rw [← coeff_map, w359670]
  have w557950 : (0 : Fin r →₀ ℕ).degree < m := by rw [map_zero]; omega
  have w753407 : (0 : Fin r →₀ ℕ) ∉ S := fun h => by
    have := (w225556 _).1 (mem_filter.1 h).1; rw [map_zero] at this; omega
  have w334027 : (0 : Fin r →₀ ℕ) ≠ μ := fun h => by rw [← h, map_zero] at hμ1; omega
  refine ⟨P, ?_, ?_, ?_, ?_⟩
  ·
    rw [v064536, RingHom.mem_ker]
    apply w337739
    rw [map_zero]
    have h : ι (aeval s P) = (aeval Φ' T).coeff 0 := by
      rw [← w857475, ← constantCoeff_map, ← hT, ← w357387 w120671,
        constantCoeff_eq]
    rw [h, w721131 0 w557950, w671820 0 w557950 w753407 w334027, w884877 0 w753407 w334027]
    simp
  ·
    apply w337739
    rw [w698234, w721131 μ hμm, w682368]
    by_cases hp : pure
    · rw [w977085 hp, w711052, ite_eq_left hp, hlead, ite_eq_left hp, map_mul, map_intCast]
      ring
    · rw [(w493792 hp μ hμm).1 rfl, ite_eq_right hp, hlead, ite_eq_right hp]
      simp
  ·
    intro ν hν hne' w745764
    have w494274 : ν ∉ S := fun h => w745764 (mem_filter.1 h).2
    have w329500 := ((w225556 ν).1 hν).2
    apply w337739
    rw [w698234, w721131 ν w329500, w671820 ν w329500 w494274 hne', w884877 ν w494274 hne']
    simp
  ·
    intro κ hκ
    have hc : (((w576920 s P).coeff κ : 𝓞 F) : F) = W.coeff κ + (aeval G' E).coeff κ := by
      rw [← coeff_add', ← w602375 κ hκ, hT, coeff_map]
    have hK1 : 1 ≤ (1 + (m : ℝ) ^ r * Real.exp β) * (4 * Real.exp (ℓ + A)) ^ m := by
      have h1 : 1 ≤ 1 + (m : ℝ) ^ r * Real.exp β := by
        have := Real.exp_pos β; have := pow_nonneg (Nat.cast_nonneg m : (0 : ℝ) ≤ m) r; nlinarith
      have h2 : 1 ≤ (4 * Real.exp (ℓ + A)) ^ m := by
        apply one_le_pow₀
        have := Real.one_le_exp (by linarith : 0 ≤ ℓ + A); linarith
      nlinarith
    have w686054 : w683979 ℓ (aeval G' E) ≤ Real.exp (6 * m ^ 2 * A) := by
      refine (w876156 ℓ G' E (fun ν hν => ?_) (fun ν => ?_)
        (fun i => w261324 N ℓ hℓ w671926 w393177 (by omega) i) hK1).trans
        (w362902 w304552 hℓ hβ hA)
      · have hν' := mem_support_iff.1 hν
        rw [w131366] at hν'
        split_ifs at hν' with w494274
        · exact ((w225556 ν).1 (mem_filter.1 w494274).1).2
        · exact absurd rfl hν'
      · rw [w131366]; split_ifs
        · exact w133590 ν
        · rw [w879285]; exact (Real.exp_pos β).le
    have w687556 : house (ι ((M : 𝓞 F) * lead)) ≤
        |(M : ℝ)| * (if μ.degree = μ i₁ then house (γ : F) else 1) := by
      rw [map_mul, map_intCast]
      refine (house_mul_le _ _).trans (mul_le_mul (w443945 M) ?_ (house_nonneg _)
        (abs_nonneg _))
      rw [hlead]
      split_ifs
      · exact le_rfl
      · rw [map_one]; exact w336854
    have w598609 := w910042 ℓ A w713276 μ Γ w032021 w575166 w769548
    have w376869 : (8 : ℝ) ^ μ.degree ≤ 8 ^ m := pow_le_pow_right₀ (by norm_num) hμm.le
    have w668771 : w683979 ℓ W ≤ |(M : ℝ)| * ((if μ.degree = μ i₁ then house (γ : F) else 1) *
        8 ^ m * Real.exp (ℓ * μ.degree - ((μ i₁ : ℝ) - μ i₂) * A)) := by
      rw [hW]
      refine (w072026 _ _ _).trans ?_
      have w262360 : 0 ≤ (if μ.degree = μ i₁ then house (γ : F) else 1) := by
        split_ifs
        · exact house_nonneg _
        · exact zero_le_one
      calc w683979 ℓ (C (ι ((M : 𝓞 F) * lead))) * w683979 ℓ (∏ i, Γ i ^ μ i)
          ≤ (|(M : ℝ)| * (if μ.degree = μ i₁ then house (γ : F) else 1)) *
            (8 ^ m * Real.exp (ℓ * μ.degree - ((μ i₁ : ℝ) - μ i₂) * A)) := by
            refine mul_le_mul ((w761322 _ _).trans w687556) (w598609.trans ?_)
              (w339589 _ _) (by positivity)
            exact mul_le_mul_of_nonneg_right w376869 (Real.exp_pos _).le
        _ = _ := by ring
    rw [hc]
    calc house (W.coeff κ + (aeval G' E).coeff κ) * Real.exp (ℓ * κ.degree)
        ≤ (house (W.coeff κ) + house ((aeval G' E).coeff κ)) * Real.exp (ℓ * κ.degree) :=
          mul_le_mul_of_nonneg_right (house_add_le _ _) (Real.exp_pos _).le
      _ = house (W.coeff κ) * Real.exp (ℓ * κ.degree) +
          house ((aeval G' E).coeff κ) * Real.exp (ℓ * κ.degree) := by ring
      _ ≤ w683979 ℓ W + w683979 ℓ (aeval G' E) :=
          add_le_add (w657677 _ _ _) (w657677 _ _ _)
      _ ≤ _ := add_le_add w668771 w686054

theorem w213395 : w779152 := w889598

end w439130.w906888
