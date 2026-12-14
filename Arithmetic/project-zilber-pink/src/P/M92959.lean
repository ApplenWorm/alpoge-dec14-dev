import P.M36312

noncomputable section
namespace w439130.w906888.w945279
open NumberField Module MvPolynomial

section w090445
variable {R : Type} [CommRing R] {r : ℕ}

theorem w481514 {m : ℕ} {η η' : MvPolynomial (Fin r) R} : w923389 m η η' ↔ w923389 m (η - η') 0
    := by
  unfold w923389
  simp [sub_eq_zero]

theorem w923389.trans' {m : ℕ} {η η' η'' : MvPolynomial (Fin r) R} (h : w923389 m η η') (h' : w923389 m
    η' η'') :
    w923389 m η η'' := fun μ hμ => (h μ hμ).trans (h' μ hμ)

theorem w923389.symm' {m : ℕ} {η η' : MvPolynomial (Fin r) R} (h : w923389 m η η') : w923389 m η' η :=
  fun μ hμ => (h μ hμ).symm

theorem w923389.mono {m k : ℕ} {η η' : MvPolynomial (Fin r) R} (h : w923389 m η η') (hk : k ≤ m) :
    w923389 k η η' :=
  fun μ hμ => h μ (lt_of_lt_of_le hμ hk)

theorem w923389.add {m : ℕ} {α β γ ε : MvPolynomial (Fin r) R} (h : w923389 m α β) (h' : w923389 m γ ε) :
    w923389 m (α + γ) (β + ε) := by
  intro μ hμ
  simp [h μ hμ, h' μ hμ]

theorem w923389.v078602 {ι : Type} {m : ℕ} (t : Finset ι) {α β : ι → MvPolynomial (Fin r) R}
    (h : ∀ i ∈ t, w923389 m (α i) (β i)) : w923389 m (∑ i ∈ t, α i) (∑ i ∈ t, β i) := by
  intro μ hμ
  rw [coeff_sum, coeff_sum]
  exact Finset.sum_congr rfl fun i hi => h i hi μ hμ

theorem w923389.v338785 {m : ℕ} {α β : MvPolynomial (Fin r) R} (c : R) (h : w923389 m α β) :
    w923389 m (C c * α) (C c * β) := by
  intro μ hμ
  rw [coeff_C_mul, coeff_C_mul, h μ hμ]

theorem w632760 {m k : ℕ} {α β : MvPolynomial (Fin r) R} (h : w923389 m α 0) (h' : w923389 k β
    0) :
    w923389 (m + k) (α * β) 0 := by
  intro μ hμ
  have e : (0 : MvPolynomial (Fin r) R).coeff μ = 0 := by simp
  rw [coeff_mul, e]
  refine Finset.sum_eq_zero fun x hx => ?_
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
  have hd : x.1.degree + x.2.degree < m + k := by rw [← map_add, hx]; exact hμ
  by_cases h1 : x.1.degree < m
  · simp [h x.1 h1]
  · simp [h' x.2 (by omega)]

theorem w923389.mul {m k : ℕ} {α β α' β' : MvPolynomial (Fin r) R} (h : w923389 (m + 1) α β) (h0 :
    w923389 m α 0)
    (h' : w923389 (k + 1) α' β') (w918091 : w923389 k α' 0) : w923389 (m + k + 1) (α * α') (β * β') := by
  have hβ : w923389 m β 0 := w923389.trans' (w923389.symm' (w923389.mono h (Nat.le_succ m))) h0
  rw [w481514] at h h' ⊢
  have e : α * α' - β * β' = (α - β) * α' + β * (α' - β') := by ring
  rw [e]
  have h1 := w632760 h w918091
  have h2 := w632760 hβ h'
  have h3 := w923389.add (w923389.mono h1 (show m + k + 1 ≤ m + 1 + k by omega))
    (w923389.mono h2 (show m + k + 1 ≤ m + (k + 1) by omega))
  rwa [add_zero] at h3

theorem w923389.pow {k : ℕ} {α β : MvPolynomial (Fin r) R} (h : w923389 (k + 1) α β) (h0 : w923389 k α
    0) (n : ℕ) :
    w923389 (n * k + 1) (α ^ n) (β ^ n) ∧ w923389 (n * k) (α ^ n) 0 := by
  induction n with
  | zero => exact ⟨fun _ _ => rfl, fun μ hμ => by simp at hμ⟩
  | succ n ih =>
    rw [pow_succ, pow_succ, Nat.succ_mul]
    exact ⟨w923389.mul ih.1 ih.2 h h0, w632760 ih.2 h0⟩

theorem w923389.v629363 {ι : Type} (t : Finset ι) {α β : ι → MvPolynomial (Fin r) R} (n : ι → ℕ)
    (h : ∀ i ∈ t, w923389 2 (α i) (β i)) (h0 : ∀ i ∈ t, w923389 1 (α i) 0) :
    w923389 (∑ i ∈ t, n i + 1) (∏ i ∈ t, α i ^ n i) (∏ i ∈ t, β i ^ n i) ∧
      w923389 (∑ i ∈ t, n i) (∏ i ∈ t, α i ^ n i) 0 := by
  classical
  induction t using Finset.induction_on with
  | empty => exact ⟨fun _ _ => rfl, fun μ hμ => by simp at hμ⟩
  | insert i t hi ih =>
    have hp := w923389.pow (h i (Finset.mem_insert_self i t)) (h0 i (Finset.mem_insert_self i t)) (n
        i)
    simp only [mul_one] at hp
    have ih' := ih (fun j hj => h j (Finset.mem_insert_of_mem hj))
      (fun j hj => h0 j (Finset.mem_insert_of_mem hj))
    rw [Finset.sum_insert hi, Finset.prod_insert hi, Finset.prod_insert hi]
    exact ⟨w923389.mul hp.1 hp.2 ih'.1 ih'.2, w632760 hp.2 ih'.2⟩

theorem w340736 {a : ℕ} {η : MvPolynomial (Fin r) R} (h : w923389 a η 0) :
    w923389 (a + 1) η (∑ μ ∈ Finset.finsuppAntidiag Finset.univ a, monomial μ (η.coeff μ)) := by
  intro ν hν
  rw [coeff_sum]
  simp only [coeff_monomial]
  rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hν) with hlt | heq
  · rw [h ν hlt, show (0 : MvPolynomial (Fin r) R).coeff ν = 0 by simp]
    refine (Finset.sum_eq_zero fun μ hμ => ite_eq_right_iff.mpr fun hμν => ?_).symm
    subst hμν
    exfalso
    rw [Finset.mem_finsuppAntidiag] at hμ
    have : μ.degree = a := by rw [Finsupp.degree_eq_sum]; exact hμ.1
    omega
  · rw [Finset.sum_eq_single ν]
    · simp
    · intro μ _ w713276
      exact ite_eq_right_iff.mpr fun h => absurd h w713276
    · intro hν'
      exfalso
      apply hν'
      rw [Finset.mem_finsuppAntidiag]
      exact ⟨by rw [← Finsupp.degree_eq_sum]; exact heq, Finset.subset_univ _⟩

end w090445

section Taylor
variable {F : Type} [Field F] [NumberField F] {r : ℕ}

omit [NumberField F] in
theorem w011305 (s : Fin r → 𝓞 F) (Q : MvPolynomial (Fin r) ℤ) :
    w923389 1 (w576920 s Q) (C (aeval s Q)) := by
  intro μ hμ
  have hμ0 : μ = 0 := by
    rw [Nat.lt_one_iff, Finsupp.degree_eq_zero_iff] at hμ
    exact hμ
  subst hμ0
  rw [coeff_zero_C, ← constantCoeff_eq]
  unfold w576920
  induction Q using MvPolynomial.induction_on with
  | C n => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp]

omit [NumberField F] in
theorem w247804 (s : Fin r → 𝓞 F) (P Q : MvPolynomial (Fin r) ℤ) :
    w576920 s (P + Q) = w576920 s P + w576920 s Q := map_add _ P Q

omit [NumberField F] in
theorem w459146 (s : Fin r → 𝓞 F) (P Q : MvPolynomial (Fin r) ℤ) :
    w576920 s (P * Q) = w576920 s P * w576920 s Q := map_mul _ P Q

omit [NumberField F] in
theorem w560795 {ι : Type} (s : Fin r → 𝓞 F) (t : Finset ι) (P : ι → MvPolynomial (Fin r) ℤ) :
    w576920 s (∑ i ∈ t, P i) = ∑ i ∈ t, w576920 s (P i) := map_sum _ P t

omit [NumberField F] in
theorem w082479 {ι : Type} (s : Fin r → 𝓞 F) (t : Finset ι) (P : ι → MvPolynomial (Fin
    r) ℤ)
    (n : ι → ℕ) : w576920 s (∏ i ∈ t, P i ^ n i) = ∏ i ∈ t, w576920 s (P i) ^ n i := by
  simp only [w576920, map_prod, map_pow]

omit [NumberField F] in
theorem w885598 {ι : Type} (s : Fin r → 𝓞 F) (t : Finset ι) (P : ι → MvPolynomial (Fin r) ℤ) :
    w576920 s (∏ i ∈ t, P i) = ∏ i ∈ t, w576920 s (P i) := map_prod _ P t

omit [NumberField F] in
theorem w276052 {ι : Type} [Fintype ι] (s : Fin r → 𝓞 F)
    (κ : ι → MvPolynomial (Fin r) ℤ) (hκ : ∀ j, aeval s (κ j) = 0) (n : ℕ) (x : MvPolynomial (Fin
        r) ℤ)
    (hx : x ∈ Ideal.span (Set.range κ) ^ n) : ∃ q : (Fin n → ι) → 𝓞 F,
      w923389 (n + 1) (w576920 s x) (∑ f, C (q f) * w576920 s (∏ k, κ (f k))) := by
  classical
  have w169478 : ∀ j, w923389 1 (w576920 s (κ j)) 0 := fun j => by
    have h := w011305 s (κ j)
    rwa [hκ j, map_zero] at h
  have w579418 : ∀ α : MvPolynomial (Fin r) (𝓞 F), w923389 0 α 0 := fun _ μ hμ => absurd hμ
      (Nat.not_lt_zero _)
  have w728137 : ∀ (i : ℕ) (f : Fin i → ι), w923389 i (w576920 s (∏ k, κ (f k))) 0 := by
    intro i
    induction i with
    | zero => exact fun _ => w579418 _
    | succ i ih =>
      intro f
      have h := w632760 (w169478 (f 0)) (ih (fun k => f k.succ))
      rw [show 1 + i = i + 1 by omega] at h
      simpa only [Fin.prod_univ_succ, w576920, map_mul] using h
  have w220495 : ∀ (i : ℕ) (q : (Fin i → ι) → 𝓞 F),
      w923389 i (∑ f, C (q f) * w576920 s (∏ k, κ (f k))) 0 := by
    intro i q
    have h := w923389.v078602 (m := i) (Finset.univ : Finset (Fin i → ι))
      (α := fun f => C (q f) * w576920 s (∏ k, κ (f k))) (β := fun _ => 0)
      (fun f _ => by simpa only [zero_add] using w632760 (w579418 (C (q f))) (w728137 i f))
    simpa only [Finset.sum_const_zero] using h
  refine Submodule.pow_induction_on_left' (M := Ideal.span (Set.range κ))
    (C := fun n x _ => ∃ q : (Fin n → ι) → 𝓞 F,
      w923389 (n + 1) (w576920 s x) (∑ f, C (q f) * w576920 s (∏ k, κ (f k)))) ?_ ?_ ?_ hx
  · intro Q
    refine ⟨fun _ => aeval s Q, ?_⟩
    simpa [w576920] using w011305 s Q
  · rintro x y i - - ⟨q, hq⟩ ⟨q', hq'⟩
    refine ⟨q + q', ?_⟩
    have h := w923389.add hq hq'
    rw [← Finset.sum_add_distrib] at h
    simpa only [w576920, map_add, Pi.add_apply, add_mul] using h
  · rintro m hm i x - ⟨q, hq⟩
    obtain ⟨c, rfl⟩ := Ideal.mem_span_range_iff_exists_fun.mp hm
    set A : MvPolynomial (Fin r) (𝓞 F) := ∑ j, C (aeval s (c j)) * w576920 s (κ j) with w948971
    set w720778 : MvPolynomial (Fin r) (𝓞 F) := ∑ f, C (q f) * w576920 s (∏ k, κ (f k)) with w332491
    have hA : w923389 2 (w576920 s (∑ j, c j * κ j)) A := by
      have h := w923389.v078602 (m := 2) (Finset.univ : Finset ι)
        (α := fun j => w576920 s (c j) * w576920 s (κ j))
        (β := fun j => C (aeval s (c j)) * w576920 s (κ j))
        (fun j _ => w923389.mul (m := 0) (k := 1) (w011305 s (c j)) (w579418 _)
          (fun μ _ => rfl) (w169478 j))
      rw [w948971]
      simpa only [w576920, map_sum, map_mul] using h
    have w671926 : w923389 1 A 0 := by
      have h := w923389.v078602 (m := 1) (Finset.univ : Finset ι)
        (α := fun j => C (aeval s (c j)) * w576920 s (κ j)) (β := fun _ => 0)
        (fun j _ => by simpa only [zero_add] using w632760 (w579418 (C (aeval s (c j)))) (w169478
            j))
      rw [w948971]
      simpa only [Finset.sum_const_zero] using h
    have hm0 : w923389 1 (w576920 s (∑ j, c j * κ j)) 0 := w923389.trans' (w923389.mono hA (by
        norm_num)) w671926
    have hx0 : w923389 i (w576920 s x) 0 := w923389.trans' (w923389.mono hq (Nat.le_succ i)) (w220495 i q)
    have h := w923389.mul (m := 1) (k := i) hA hm0 hq hx0
    rw [show 1 + i + 1 = i.succ + 1 by omega] at h
    refine ⟨fun g => aeval s (c (g 0)) * q (fun k => g k.succ), ?_⟩
    have hsum : A * w720778 = ∑ g : Fin (i + 1) → ι,
        C (aeval s (c (g 0)) * q (fun k => g k.succ)) * w576920 s (∏ k, κ (g k)) := by
      rw [w948971, w332491, Finset.sum_mul_sum, ← Fintype.sum_prod_type']
      refine Fintype.sum_equiv (Fin.consEquiv fun _ : Fin (i + 1) => ι) _ _ ?_
      rintro ⟨j, f⟩
      simp only [Fin.consEquiv_apply, Fin.cons_zero, Fin.prod_univ_succ, Fin.cons_succ,
        w576920, map_mul]
      ring
    rw [← hsum]
    simpa only [w576920, map_mul] using h

end Taylor


section Bounds
variable {r : ℕ} {ℓ : ℝ}

theorem w465618.mono {k k' : ℕ} {P : MvPolynomial (Fin r) ℤ} {B B' : ℝ} (h : w465618 ℓ k P B) (hk :
    k ≤ k')
    (hB : B ≤ B') : w465618 ℓ k' P B' :=
  ⟨fun i => (h.1 i).trans hk, fun μ => (h.2 μ).trans hB⟩

theorem w465618.add {k : ℕ} {P P' : MvPolynomial (Fin r) ℤ} {B B' : ℝ} (h : w465618 ℓ k P B)
    (h' : w465618 ℓ k P' B') : w465618 ℓ k (P + P') (B + B') := by
  refine ⟨fun i => (degreeOf_add_le i P P').trans (max_le (h.1 i) (h'.1 i)), fun μ => ?_⟩
  rw [show (P + P').coeff μ = P.coeff μ + P'.coeff μ by simp, Int.cast_add]
  calc |((P.coeff μ : ℤ) : ℝ) + ((P'.coeff μ : ℤ) : ℝ)| * Real.exp (ℓ * μ.degree)
      ≤ (|((P.coeff μ : ℤ) : ℝ)| + |((P'.coeff μ : ℤ) : ℝ)|) * Real.exp (ℓ * μ.degree) :=
        mul_le_mul_of_nonneg_right (abs_add_le _ _) (Real.exp_pos _).le
    _ = |((P.coeff μ : ℤ) : ℝ)| * Real.exp (ℓ * μ.degree) + |((P'.coeff μ : ℤ) : ℝ)| * Real.exp (ℓ
        * μ.degree) :=
        add_mul _ _ _
    _ ≤ B + B' := add_le_add (h.2 μ) (h'.2 μ)

theorem w465618.v078602 {ι : Type} {k : ℕ} (t : Finset ι) {P : ι → MvPolynomial (Fin r) ℤ} {B : ι → ℝ}
    (h : ∀ i ∈ t, w465618 ℓ k (P i) (B i)) : w465618 ℓ k (∑ i ∈ t, P i) (∑ i ∈ t, B i) := by
  classical
  induction t using Finset.induction_on with
  | empty => exact ⟨fun i => by simp [degreeOf_zero], fun μ => by simp⟩
  | @insert j t hj ih =>
    rw [Finset.sum_insert hj, Finset.sum_insert hj]
    exact w465618.add (h j (Finset.mem_insert_self j t)) (ih fun i hi => h i
        (Finset.mem_insert_of_mem hi))

theorem w276350 : w465618 (r := r) ℓ 0 1 1 := by
  classical
  refine ⟨fun i => by simp [degreeOf_one], fun μ => ?_⟩
  rw [coeff_one]
  split_ifs with hμ
  · subst hμ
    simp
  · simp

theorem w465618.pow
    (hmul : ∀ (k k' : ℕ) (P P' : MvPolynomial (Fin r) ℤ) (B B' : ℝ), w465618 ℓ k P B → w465618 ℓ k'
        P' B' →
      w465618 ℓ (k + k') (P * P') (Real.exp (k * r) * (B * B')))
    {p : MvPolynomial (Fin r) ℤ} {k : ℕ} {b : ℝ} (hb : 0 ≤ b) (h : w465618 ℓ k p b) (n : ℕ) :
    w465618 ℓ (n * k) (p ^ n) (b ^ n * Real.exp (k * r * (n : ℝ) ^ 2)) := by
  induction n with
  | zero => simpa using (w276350 (r := r) (ℓ := ℓ))
  | succ n ih =>
    have h1 := hmul (n * k) k (p ^ n) p _ _ ih h
    rw [← pow_succ] at h1
    refine w465618.mono h1 (le_of_eq (by ring)) ?_
    have w370123 : (0 : ℝ) ≤ k * r := by positivity
    calc Real.exp (((n * k : ℕ) : ℝ) * r) * (b ^ n * Real.exp (k * r * (n : ℝ) ^ 2) * b)
        = b ^ (n + 1) * Real.exp (((n * k : ℕ) : ℝ) * r + k * r * (n : ℝ) ^ 2) := by
          rw [Real.exp_add, pow_succ]; ring
      _ ≤ b ^ (n + 1) * Real.exp (k * r * ((n + 1 : ℕ) : ℝ) ^ 2) := by
          refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (pow_nonneg hb _)
          push_cast
          nlinarith [mul_nonneg w370123 (by positivity : (0 : ℝ) ≤ (n : ℝ) + 1)]

theorem w465618.v629363
    (hmul : ∀ (k k' : ℕ) (P P' : MvPolynomial (Fin r) ℤ) (B B' : ℝ), w465618 ℓ k P B → w465618 ℓ k'
        P' B' →
      w465618 ℓ (k + k') (P * P') (Real.exp (k * r) * (B * B')))
    {ι : Type} (t : Finset ι) (p : ι → MvPolynomial (Fin r) ℤ) (n : ι → ℕ) {k : ℕ} {b : ℝ} (hb : 0
        ≤ b)
    (h : ∀ i ∈ t, w465618 ℓ k (p i) b) :
    w465618 ℓ ((∑ i ∈ t, n i) * k) (∏ i ∈ t, p i ^ n i)
      (b ^ (∑ i ∈ t, n i) * Real.exp (k * r * ((∑ i ∈ t, n i : ℕ) : ℝ) ^ 2)) := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using (w276350 (r := r) (ℓ := ℓ))
  | @insert j t hj ih =>
    have ih' := ih fun i hi => h i (Finset.mem_insert_of_mem hi)
    rw [Finset.prod_insert hj, Finset.sum_insert hj]
    set N := ∑ i ∈ t, n i
    set m := n j
    have hp := w465618.pow hmul hb (h j (Finset.mem_insert_self j t)) m
    rcases Nat.eq_zero_or_pos m with hm | hm
    · rw [hm, pow_zero, one_mul, zero_add]
      exact ih'
    · have h1 := hmul (N * k) (m * k) _ _ _ _ ih' hp
      rw [mul_comm (∏ i ∈ t, p i ^ n i)] at h1
      refine w465618.mono h1 (le_of_eq (by ring)) ?_
      have w370123 : (0 : ℝ) ≤ k * r := by positivity
      have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
      have hN : (0 : ℝ) ≤ N := by positivity
      calc Real.exp (((N * k : ℕ) : ℝ) * r) * (b ^ N * Real.exp (k * r * (N : ℝ) ^ 2) *
            (b ^ m * Real.exp (k * r * (m : ℝ) ^ 2)))
          = b ^ (m + N) * Real.exp (((N * k : ℕ) : ℝ) * r + k * r * (N : ℝ) ^ 2 + k * r * (m : ℝ)
              ^ 2) := by
            rw [Real.exp_add, Real.exp_add, pow_add]; ring
        _ ≤ b ^ (m + N) * Real.exp (k * r * ((m + N : ℕ) : ℝ) ^ 2) := by
            refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (pow_nonneg hb _)
            push_cast
            nlinarith [mul_nonneg (mul_nonneg w370123 hN) (by linarith : (0 : ℝ) ≤ 2 * m - 1)]

end Bounds

end w439130.w906888.w945279
