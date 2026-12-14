import P.M67895

noncomputable section
namespace w439130.w906888
open NumberField Module MvPolynomial

variable {F : Type} [Field F] [NumberField F] {r : ℕ}

private lemma w995605 : house (0 : F) = 0 := by
  simpa using house_intCast (K := F) 0

private lemma w732444 : house (1 : F) = 1 := by
  simpa using house_intCast (K := F) 1

private def w556623 (ℓ : ℝ) (η : MvPolynomial (Fin r) (𝓞 F)) : ℝ :=
  ∑ μ ∈ η.support, house ((η.coeff μ : 𝓞 F) : F) * Real.exp (ℓ * μ.degree)

private lemma w224928 (ℓ : ℝ) {η : MvPolynomial (Fin r) (𝓞 F)}
    {S : Finset (Fin r →₀ ℕ)} (h : η.support ⊆ S) :
    w556623 ℓ η = ∑ μ ∈ S, house ((η.coeff μ : 𝓞 F) : F) * Real.exp (ℓ * μ.degree) := by
  refine Finset.sum_subset h fun μ _ hμ => ?_
  rw [notMem_support_iff.mp hμ]
  simp [w995605]

private lemma w420225 (ℓ : ℝ) (η : MvPolynomial (Fin r) (𝓞 F)) :
    0 ≤ w556623 ℓ η :=
  Finset.sum_nonneg fun _ _ => mul_nonneg (house_nonneg _) (Real.exp_pos _).le

private lemma w184006 (ℓ : ℝ) (η : MvPolynomial (Fin r) (𝓞 F))
    (ν : Fin r →₀ ℕ) :
    house ((η.coeff ν : 𝓞 F) : F) * Real.exp (ℓ * ν.degree) ≤ w556623 ℓ η := by
  by_cases hν : ν ∈ η.support
  · exact Finset.single_le_sum
      (f := fun μ => house ((η.coeff μ : 𝓞 F) : F) * Real.exp (ℓ * μ.degree))
      (fun _ _ => mul_nonneg (house_nonneg _) (Real.exp_pos _).le) hν
  · rw [notMem_support_iff.mp hν]
    simpa [w995605] using w420225 ℓ η

private lemma w036600 (ℓ : ℝ) : w556623 ℓ (0 : MvPolynomial (Fin r) (𝓞 F)) = 0 := by
  simp [w556623]

private lemma w241566 (ℓ : ℝ) (p q : MvPolynomial (Fin r) (𝓞 F)) :
    w556623 ℓ (p + q) ≤ w556623 ℓ p + w556623 ℓ q := by
  classical
  rw [w224928 ℓ (S := p.support ∪ q.support) support_add,
    w224928 ℓ (S := p.support ∪ q.support) Finset.subset_union_left,
    w224928 ℓ (S := p.support ∪ q.support) Finset.subset_union_right,
    ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun μ _ => ?_
  have hc : (((p + q).coeff μ : 𝓞 F) : F) = (p.coeff μ : F) + (q.coeff μ : F) := by simp
  rw [← add_mul, hc]
  gcongr
  exact house_add_le _ _

private lemma w124119 (ℓ : ℝ) {ι : Type} (s : Finset ι)
    (f : ι → MvPolynomial (Fin r) (𝓞 F)) :
    w556623 ℓ (∑ i ∈ s, f i) ≤ ∑ i ∈ s, w556623 ℓ (f i) :=
  Finset.le_sum_of_subadditive (w556623 ℓ) (w036600 ℓ).le (w241566 ℓ) s f

private lemma w402000 (ℓ : ℝ) (ν : Fin r →₀ ℕ) (a : 𝓞 F) :
    w556623 ℓ (monomial ν a) ≤ house (a : F) * Real.exp (ℓ * ν.degree) := by
  classical
  rw [w224928 ℓ support_monomial_subset]
  simp

private lemma w600875 (ℓ : ℝ) (p q : MvPolynomial (Fin r) (𝓞 F)) :
    w556623 ℓ (p * q) ≤ w556623 ℓ p * w556623 ℓ q := by
  classical
  conv_lhs => rw [p.as_sum, q.as_sum, Finset.sum_mul_sum]
  refine (w124119 ℓ _ _).trans ?_
  rw [w556623, w556623, Finset.sum_mul_sum]
  refine Finset.sum_le_sum fun μ _ =>
    (w124119 ℓ _ _).trans (Finset.sum_le_sum fun μ' _ => ?_)
  rw [monomial_mul_monomial]
  refine (w402000 ℓ _ _).trans ?_
  rw [map_add, Nat.cast_add, mul_add, Real.exp_add]
  push_cast
  calc house ((p.coeff μ : F) * (q.coeff μ' : F)) *
        (Real.exp (ℓ * μ.degree) * Real.exp (ℓ * μ'.degree))
      ≤ house (p.coeff μ : F) * house (q.coeff μ' : F) *
        (Real.exp (ℓ * μ.degree) * Real.exp (ℓ * μ'.degree)) := by
        gcongr
        exact house_mul_le _ _
    _ = _ := by ring

private lemma w616015 (ℓ : ℝ) : w556623 ℓ (1 : MvPolynomial (Fin r) (𝓞 F)) = 1 := by
  classical
  rw [← C_1, C_apply, w224928 ℓ support_monomial_subset]
  simp [w732444]

private lemma w570805 (ℓ : ℝ) {ι : Type} (s : Finset ι)
    (g : ι → MvPolynomial (Fin r) (𝓞 F)) :
    w556623 ℓ (∏ i ∈ s, g i) ≤ ∏ i ∈ s, w556623 ℓ (g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [w616015]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact (w600875 ℓ _ _).trans
      (mul_le_mul_of_nonneg_left ih (w420225 ℓ _))

private lemma w947163 (ℓ : ℝ) (p : MvPolynomial (Fin r) (𝓞 F)) (n : ℕ) :
    w556623 ℓ (p ^ n) ≤ w556623 ℓ p ^ n := by
  induction n with
  | zero => simp [w616015]
  | succ n ih =>
    rw [pow_succ, pow_succ]
    exact (w600875 ℓ _ _).trans
      (mul_le_mul_of_nonneg_right ih (w420225 ℓ _))

private lemma w178560 (ℓ : ℝ) (a : 𝓞 F) :
    w556623 ℓ (C a : MvPolynomial (Fin r) (𝓞 F)) ≤ house (a : F) := by
  rw [C_apply]
  refine (w402000 ℓ _ _).trans ?_
  simp

private lemma w272630 (ℓ : ℝ) (i : Fin r) :
    w556623 ℓ (X i : MvPolynomial (Fin r) (𝓞 F)) ≤ Real.exp ℓ := by
  refine (w402000 ℓ (Finsupp.single i 1) (1 : 𝓞 F)).trans ?_
  simp [w732444]

private lemma w548430 {P : MvPolynomial (Fin r) ℤ} {k : ℕ}
    (h : ∀ i, P.degreeOf i ≤ k) {μ : Fin r →₀ ℕ} (hμ : μ ∈ P.support) (i : Fin r) : μ i ≤ k :=
  (monomial_le_degreeOf i hμ).trans (h i)

private lemma w163654 {P : MvPolynomial (Fin r) ℤ} {k : ℕ}
    (h : ∀ i, P.degreeOf i ≤ k) {μ : Fin r →₀ ℕ} (hμ : μ ∈ P.support) : μ.degree ≤ k * r := by
  rw [Finsupp.degree_eq_sum]
  calc ∑ i, μ i ≤ ∑ _i : Fin r, k := Finset.sum_le_sum fun i _ => w548430 h hμ i
    _ = k * r := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_comm]

private lemma w797177 {P : MvPolynomial (Fin r) ℤ} {k : ℕ} (h : ∀ i, P.degreeOf i ≤ k) :
    P.support.card ≤ (k + 1) ^ r := by
  classical
  have hmaps : ∀ μ ∈ P.support,
      (⇑μ : Fin r → ℕ) ∈ Fintype.piFinset fun _ : Fin r => Finset.range (k + 1) := by
    intro μ hμ
    simp only [Fintype.mem_piFinset, Finset.mem_range]
    exact fun i => Nat.lt_succ_of_le (w548430 h hμ i)
  calc P.support.card ≤ (Fintype.piFinset fun _ : Fin r => Finset.range (k + 1)).card := by
        apply Finset.card_le_card_of_injOn (fun μ : Fin r →₀ ℕ => (⇑μ : Fin r → ℕ))
        · intro μ hμ
          exact hmaps μ hμ
        · intro μ _ ν _ hμν
          exact DFunLike.coe_injective hμν
    _ = (k + 1) ^ r := by simp

private lemma w361562 (k r : ℕ) : ((k : ℝ) + 1) ^ r ≤ Real.exp (k * r) := by
  rw [mul_comm, Real.exp_nat_mul]
  exact pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp (k : ℝ)]) r

private lemma w217594 (n : ℕ) : (2 : ℝ) ^ n ≤ Real.exp n := by
  rw [← Real.exp_one_pow]
  exact pow_le_pow_left₀ (by norm_num) (by linarith [Real.add_one_le_exp (1 : ℝ)]) n

private lemma w724847 {s : Fin r → 𝓞 F} {ℓ : ℝ}
    (hs : ∀ i, house ((s i : 𝓞 F) : F) ≤ Real.exp ℓ) (P : MvPolynomial (Fin r) ℤ) :
    w556623 ℓ (w576920 s P) ≤
      ∑ μ ∈ P.support, |((P.coeff μ : ℤ) : ℝ)| * Real.exp (ℓ * μ.degree) * 2 ^ μ.degree := by
  have w745081 : ∀ i, w556623 ℓ (C (s i) + X i : MvPolynomial (Fin r) (𝓞 F)) ≤
      2 * Real.exp ℓ := fun i => by
    have h1 := w178560 (r := r) ℓ (s i)
    have h2 := w272630 (F := F) ℓ i
    linarith [w241566 ℓ (C (s i)) (X i), hs i]
  rw [w576920, aeval_def, eval₂_eq']
  refine (w124119 ℓ _ _).trans (Finset.sum_le_sum fun μ _ => ?_)
  refine (w600875 ℓ _ _).trans ?_
  have hconst : w556623 ℓ (algebraMap ℤ (MvPolynomial (Fin r) (𝓞 F)) (P.coeff μ)) ≤
      |((P.coeff μ : ℤ) : ℝ)| := by
    rw [eq_intCast, ← map_intCast (C : 𝓞 F →+* MvPolynomial (Fin r) (𝓞 F))]
    refine (w178560 ℓ _).trans ?_
    simp
  have w728137 : w556623 ℓ (∏ i, (C (s i) + X i : MvPolynomial (Fin r) (𝓞 F)) ^ μ i) ≤
      ∏ i, (2 * Real.exp ℓ) ^ μ i :=
    (w570805 ℓ _ _).trans (Finset.prod_le_prod₀
      (fun i _ => w420225 ℓ _)
      (fun i _ => (w947163 ℓ _ _).trans
        (pow_le_pow_left₀ (w420225 ℓ _) (w745081 i) _)))
  calc _ ≤ |((P.coeff μ : ℤ) : ℝ)| * ∏ i, (2 * Real.exp ℓ) ^ μ i :=
        mul_le_mul hconst w728137 (w420225 ℓ _) (abs_nonneg _)
    _ = _ := by
        rw [Finset.prod_pow_eq_pow_sum, ← Finsupp.degree_eq_sum, mul_pow, mul_comm ℓ,
          Real.exp_nat_mul]
        ring

private lemma w053793 {s : Fin r → 𝓞 F} {ℓ B : ℝ} {k m : ℕ}
    (hs : ∀ i, house ((s i : 𝓞 F) : F) ≤ Real.exp ℓ) {P : MvPolynomial (Fin r) ℤ}
    (hP : w465618 ℓ k P B) : w521189 ℓ m (w576920 s P) (Real.exp (2 * k * r) * B) := by
  obtain ⟨w795580, w639332⟩ := hP
  have hB : 0 ≤ B := (mul_nonneg (abs_nonneg _) (Real.exp_pos _).le).trans (w639332 0)
  intro ν _
  refine (w184006 ℓ _ ν).trans ((w724847 hs P).trans ?_)
  have hcard : (P.support.card : ℝ) ≤ ((k : ℝ) + 1) ^ r := by
    exact_mod_cast w797177 w795580
  have htwo : (2 : ℝ) ^ (k * r) ≤ Real.exp (k * r) := by
    have := w217594 (k * r)
    push_cast at this
    exact this
  calc ∑ μ ∈ P.support, |((P.coeff μ : ℤ) : ℝ)| * Real.exp (ℓ * μ.degree) * 2 ^ μ.degree
      ≤ ∑ _μ ∈ P.support, B * 2 ^ (k * r) := Finset.sum_le_sum fun μ hμ =>
        mul_le_mul (w639332 μ) (pow_le_pow_right₀ one_le_two (w163654 w795580 hμ))
          (by positivity) hB
    _ = P.support.card * (B * 2 ^ (k * r)) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ((k : ℝ) + 1) ^ r * (B * 2 ^ (k * r)) := by gcongr
    _ ≤ Real.exp (k * r) * (B * Real.exp (k * r)) := by
        gcongr
        exact w361562 k r
    _ = Real.exp (2 * k * r) * B := by
        rw [show (2 : ℝ) * k * r = k * r + k * r by ring, Real.exp_add]
        ring

open Finset.HasAntidiagonal in
private lemma w946434 {ℓ B B' : ℝ} {k k' : ℕ} {P P' : MvPolynomial (Fin r) ℤ}
    (hP : w465618 ℓ k P B) (hP' : w465618 ℓ k' P' B') :
    w465618 ℓ (k + k') (P * P') (Real.exp (k * r) * (B * B')) := by
  classical
  obtain ⟨w795580, w639332⟩ := hP
  obtain ⟨w237745, w416264⟩ := hP'
  have hB : 0 ≤ B := (mul_nonneg (abs_nonneg _) (Real.exp_pos _).le).trans (w639332 0)
  have hB' : 0 ≤ B' := (mul_nonneg (abs_nonneg _) (Real.exp_pos _).le).trans (w416264 0)
  refine ⟨fun i => (degreeOf_mul_le i P P').trans (add_le_add (w795580 i) (w237745 i)), fun ν => ?_⟩
  have w220495 : ∀ x ∈ antidiagonal ν,
      |((P.coeff x.1 : ℤ) : ℝ) * (P'.coeff x.2 : ℝ)| * Real.exp (ℓ * ν.degree) ≤
        if x.1 ∈ P.support then B * B' else 0 := by
    intro x hx
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
    split_ifs with h
    · rw [← hx, map_add, Nat.cast_add, mul_add, Real.exp_add, abs_mul]
      calc _ = (|(P.coeff x.1 : ℝ)| * Real.exp (ℓ * x.1.degree)) *
            (|(P'.coeff x.2 : ℝ)| * Real.exp (ℓ * x.2.degree)) := by ring
        _ ≤ B * B' := mul_le_mul (w639332 _) (w416264 _) (by positivity) hB
    · rw [notMem_support_iff.mp h]
      simp
  have hcard : ((antidiagonal ν).filter fun x => x.1 ∈ P.support).card ≤
      P.support.card := by
    apply Finset.card_le_card_of_injOn Prod.fst
    · intro x hx
      exact (Finset.mem_filter.mp hx).2
    · intro x hx y hy hxy
      have h1 := Finset.HasAntidiagonal.mem_antidiagonal.mp (Finset.mem_filter.mp hx).1
      have h2 := Finset.HasAntidiagonal.mem_antidiagonal.mp (Finset.mem_filter.mp hy).1
      refine Prod.ext hxy ?_
      rw [← h2, ← hxy] at h1
      exact add_left_cancel h1
  have w439582 : (((antidiagonal ν).filter fun x => x.1 ∈ P.support).card : ℝ) ≤
      ((k : ℝ) + 1) ^ r := by
    exact_mod_cast hcard.trans (w797177 w795580)
  rw [coeff_mul]
  push_cast
  calc |∑ x ∈ antidiagonal ν, (P.coeff x.1 : ℝ) * P'.coeff x.2| * Real.exp (ℓ * ν.degree)
      ≤ ∑ x ∈ antidiagonal ν,
          |(P.coeff x.1 : ℝ) * P'.coeff x.2| * Real.exp (ℓ * ν.degree) := by
        rw [← Finset.sum_mul]
        exact mul_le_mul_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _) (Real.exp_pos _).le
    _ ≤ ∑ x ∈ antidiagonal ν, if x.1 ∈ P.support then B * B' else 0 :=
        Finset.sum_le_sum w220495
    _ = ((antidiagonal ν).filter fun x => x.1 ∈ P.support).card * (B * B') := by
        rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
    _ ≤ ((k : ℝ) + 1) ^ r * (B * B') := by gcongr
    _ ≤ Real.exp (k * r) * (B * B') := by
        gcongr
        exact w361562 k r

private def w219115 (J : Finset (Fin r)) : Fin r →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun i => if i ∈ J then 1 else 0

private lemma w524433 (J : Finset (Fin r)) (i : Fin r) :
    w219115 J i = if i ∈ J then 1 else 0 := by
  simp [w219115]

private lemma w085419 :
    Function.Injective (w219115 (r := r)) := by
  intro J J' h
  ext i
  have := DFunLike.congr_fun h i
  simp only [w524433] at this
  split_ifs at this <;> simp_all

private lemma w004704 (J : Finset (Fin r)) :
    (w219115 J).degree = J.card := by
  rw [Finsupp.degree_eq_sum]
  simp [w524433]

omit [NumberField F] in
private lemma w329410 (s : Fin r → 𝓞 F) (J : Finset (Fin r)) (a : ℤ) :
    aeval s (monomial (w219115 J) a) = (a : 𝓞 F) * w733528 s ∅ J := by
  rw [aeval_monomial, Finsupp.prod_fintype _ _ (fun i => pow_zero _)]
  simp [w733528, w524433, pow_ite, Finset.prod_ite_mem]

private lemma w871552 (c : Finset (Fin r) → ℤ) (μ : Fin r →₀ ℕ) :
    (∃ J, w219115 J = μ ∧
        (∑ J', monomial (w219115 J') (c J')).coeff μ = c J) ∨
      (∑ J', monomial (w219115 J') (c J') : MvPolynomial (Fin r) ℤ).coeff μ = 0 := by
  classical
  rw [coeff_sum]
  simp only [coeff_monomial]
  by_cases h : ∃ J, w219115 J = μ
  · obtain ⟨J, rfl⟩ := h
    left
    refine ⟨J, rfl, ?_⟩
    simp [w085419.eq_iff]
  · right
    exact Finset.sum_eq_zero fun J _ => by
      simp [show w219115 J ≠ μ from fun h' => h ⟨J, h'⟩]

omit [NumberField F] in
private lemma w059807 (s : Fin r → 𝓞 F) {ℓ B : ℝ} {c : Finset (Fin r) → ℤ}
    (hc : w548576 ℓ c B) : ∃ P, w465618 ℓ 1 P B ∧ aeval s P = v080867 s c := by
  have hB : 0 ≤ B := (mul_nonneg (abs_nonneg _) (Real.exp_pos _).le).trans (hc ∅)
  refine ⟨∑ J, monomial (w219115 J) (c J), ⟨fun i => ?_, fun μ => ?_⟩, ?_⟩
  · refine degreeOf_le_iff.mpr fun μ hμ => ?_
    rcases w871552 c μ with ⟨J, rfl, -⟩ | h
    · rw [w524433]
      split_ifs <;> simp
    · exact absurd h (mem_support_iff.mp hμ)
  · rcases w871552 c μ with ⟨J, rfl, h⟩ | h
    · rw [h, w004704]
      exact hc J
    · rw [h]
      simpa using hB
  · rw [map_sum, v080867]
    exact Finset.sum_congr rfl fun J _ => w329410 s J (c J)

theorem w327221 : w567924 := by
  intro F _ _ r k k' m s ℓ B B' hs
  exact ⟨fun P hP => w053793 hs hP, fun P P' hP hP' => w946434 hP hP',
    fun c hc => w059807 s hc⟩

theorem w423952 : w567924 := w327221

end w439130.w906888
