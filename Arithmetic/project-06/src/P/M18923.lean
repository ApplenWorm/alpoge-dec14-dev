import P.M36312

noncomputable section
namespace w439130.w906888
open NumberField Module MvPolynomial

section w090445
variable {R : Type} [CommRing R] {r : ℕ}

private def w540850 (n : ℕ) (p : MvPolynomial (Fin r) R) : Prop :=
  ∀ μ : Fin r →₀ ℕ, μ.degree < n → p.coeff μ = 0

private lemma w247945 (p : MvPolynomial (Fin r) R) : w540850 0 p :=
  fun _ h => absurd h (Nat.not_lt_zero _)

private lemma w540850.mono {a b : ℕ} {p : MvPolynomial (Fin r) R} (h : w540850 a p)
    (hb : b ≤ a) : w540850 b p :=
  fun μ hμ => h μ (lt_of_lt_of_le hμ hb)

private lemma w540850.mul {a b : ℕ} {p q : MvPolynomial (Fin r) R} (hp : w540850 a p)
    (hq : w540850 b q) : w540850 (a + b) (p * q) := by
  intro μ hμ
  rw [coeff_mul]
  refine Finset.sum_eq_zero fun x hx => ?_
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
  have w795580 : x.1.degree + x.2.degree = μ.degree := by rw [← map_add, hx]
  by_cases h1 : x.1.degree < a
  · rw [hp _ h1, zero_mul]
  · rw [hq _ (by omega), mul_zero]

private lemma w817038 {p : MvPolynomial (Fin r) R} (h : constantCoeff p = 0) :
    w540850 1 p := by
  intro μ hμ
  have hμ0 : μ = 0 := (Finsupp.degree_eq_zero_iff μ).1 (by omega)
  subst hμ0
  exact h

private lemma w540850.pow {a : ℕ} {p : MvPolynomial (Fin r) R} (hp : w540850 a p) (k : ℕ) :
    w540850 (a * k) (p ^ k) := by
  induction k with
  | zero => rw [Nat.mul_zero]; exact w247945 _
  | succ k ih => rw [pow_succ, Nat.mul_succ]; exact ih.mul hp

private lemma w534621 {ι : Type} (s : Finset ι) (f : ι → MvPolynomial (Fin r) R)
    (a : ι → ℕ) (h : ∀ i ∈ s, w540850 (a i) (f i)) :
    w540850 (∑ i ∈ s, a i) (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using w247945 (1 : MvPolynomial (Fin r) R)
  | insert j s hj ih =>
    rw [Finset.sum_insert hj, Finset.prod_insert hj]
    exact (h j (Finset.mem_insert_self j s)).mul
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

private lemma w339152 {ι : Type} (s : Finset ι) (f : ι → MvPolynomial (Fin r) R) {n : ℕ}
    (h : ∀ i ∈ s, w540850 n (f i)) : w540850 n (∑ i ∈ s, f i) := by
  intro μ hμ
  rw [coeff_sum]
  exact Finset.sum_eq_zero fun i hi => h i hi μ hμ

private lemma w709001 {Φ : Fin r → MvPolynomial (Fin r) R}
    (hΦ : ∀ i, constantCoeff (Φ i) = 0) {n : ℕ} {p : MvPolynomial (Fin r) R}
    (hp : w540850 n p) : w540850 n (aeval Φ p) := by
  rw [aeval_def, eval₂_eq']
  refine w339152 _ _ fun d hd => ?_
  have hn : n ≤ d.degree := by
    by_contra hlt
    exact (mem_support_iff.1 hd) (hp d (by omega))
  have w728137 : w540850 d.degree (∏ i, Φ i ^ d i) := by
    have := w534621 Finset.univ (fun i => Φ i ^ d i) (fun i => 1 * d i)
      fun i _ => (w817038 (hΦ i)).pow (d i)
    simpa [Finsupp.degree_eq_sum] using this
  simpa using (w247945 (algebraMap R (MvPolynomial (Fin r) R) (p.coeff d))).mul
    (w728137.mono hn)

private lemma w935829 {Φ : Fin r → MvPolynomial (Fin r) R}
    (hΦ : ∀ i, constantCoeff (Φ i) = 0) {m : ℕ} {η η' : MvPolynomial (Fin r) R}
    (h : w923389 m η η') : w923389 m (aeval Φ η) (aeval Φ η') := by
  have hd : w540850 m (η - η') := fun μ hμ => by rw [coeff_sub, h μ hμ, sub_self]
  intro μ hμ
  have := w709001 hΦ hd μ hμ
  rwa [map_sub, coeff_sub, sub_eq_zero] at this

end w090445

section w991617
variable {F : Type} [Field F] [NumberField F] {r : ℕ}

omit [NumberField F] in
private lemma w857475 (s : Fin r → 𝓞 F) (P : MvPolynomial (Fin r) ℤ) :
    constantCoeff (w576920 s P) = aeval s P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp [w576920]
  | add p q hp hq => simp only [w576920, map_add] at hp hq ⊢; rw [hp, hq]
  | mul_X p i hp => simp only [w576920, map_mul] at hp ⊢; rw [hp]; simp

private lemma w110655 {s : Fin r → 𝓞 F} {m : ℕ} (hm : 1 ≤ m)
    {P P' : MvPolynomial (Fin r) ℤ} (hP : P ∈ v064536 s)
    (h : w923389 m (w576920 s P') (w576920 s P)) : P' ∈ v064536 s := by
  have h0 := h 0 (by simp; omega)
  change constantCoeff (w576920 s P') = constantCoeff (w576920 s P) at h0
  rw [w857475, w857475] at h0
  simp only [v064536, RingHom.mem_ker] at hP ⊢
  rw [h0]
  exact hP

private lemma w592509 {m : ℕ} {μ : Fin r →₀ ℕ} (h : μ ∈ w891010 r m) :
    μ.degree < m := by
  simp only [w891010, Finset.mem_biUnion, Finset.mem_Ico, Finset.mem_finsuppAntidiag] at h
  obtain ⟨k, ⟨_, hk⟩, hsum, _⟩ := h
  rw [Finsupp.degree_eq_sum, hsum]
  exact hk

private lemma w027250 (μ : Fin r →₀ ℕ) (i : Fin r) : μ i ≤ μ.degree := by
  rw [Finsupp.degree_eq_sum]
  exact Finset.single_le_sum (fun j _ => Nat.zero_le (μ j)) (Finset.mem_univ i)

variable (F) in
private lemma w904142 : 0 ≤ w836812 F := by
  unfold w836812
  refine div_nonneg (Real.log_nonneg ?_) (Nat.cast_nonneg _)
  have h := Int.one_le_abs (NumberField.discr_ne_zero F)
  rw [← Int.cast_abs]
  exact_mod_cast h

variable (F) in
private lemma w643381 : 2 ≤ w640820 F := by
  unfold w640820
  have hd : (1 : ℝ) ≤ finrank ℚ F := by exact_mod_cast Module.finrank_pos (R := ℚ) (M := F)
  have he : 1 ≤ Real.exp (w836812 F) := Real.one_le_exp (w904142 F)
  have w469865 : (1 : ℝ) ≤ (finrank ℚ F : ℝ) ^ 2 := one_le_pow₀ hd
  nlinarith

variable (F) in
private lemma w078925 : Real.log (w640820 F) ≤ w740804 F := by
  unfold w740804
  have hc := w643381 F
  have := Real.log_le_log (by linarith) (by linarith : w640820 F ≤ 3 * w640820 F)
  linarith [w904142 F]

variable (F) in
private lemma w209647 : 0 ≤ w740804 F := by
  have := Real.log_nonneg (by linarith [w643381 F] : (1 : ℝ) ≤ w640820 F)
  linarith [w078925 F]

variable (F) in
private lemma w478076 : 0 ≤ Real.log (w423536 F) := by
  unfold w423536
  rw [Real.log_exp]
  positivity

variable (F) in
private lemma w155573 : (2 : ℝ) ≤ v436608 F := by
  unfold v436608
  push_cast
  linarith [(Nat.cast_nonneg _ : (0 : ℝ) ≤ (Nat.clog 2 (finrank ℚ F) : ℝ))]

private lemma w640770 (m : ℕ) : (8 : ℝ) ^ m ≤ Real.exp (3 * m) := by
  have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  calc (8 : ℝ) ^ m = 2 ^ (3 * m) := by rw [pow_mul]; norm_num
    _ ≤ Real.exp 1 ^ (3 * m) := pow_le_pow_left₀ (by norm_num) h2 _
    _ = Real.exp (3 * m) := by rw [← Real.exp_nat_mul]; push_cast; ring_nf

private lemma w412451 {a b H : ℝ} (ha : a ≤ H - 1) (hb : b ≤ H - 1) :
    Real.exp a + Real.exp b ≤ Real.exp H := by
  have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have hH : Real.exp H = Real.exp (H - 1) * Real.exp 1 := by rw [← Real.exp_add]; ring_nf
  have h1 := Real.exp_le_exp.2 ha
  have h3 := Real.exp_le_exp.2 hb
  have h4 := Real.exp_pos (H - 1)
  nlinarith

end w991617

theorem w520628 : w123130 := by
  intro w500537 hlift hnormal hinv hshift horder F _ _ r m s i₁ i₂ ℓ Λ δ hs h12 hδ w006139 w792096 w472571
  obtain ⟨w122429, w302672, w239079⟩ := hs.size
  have w205449 := w209647 F
  have hbl := w478076 F
  have w375690 := w155573 F
  have hr1 : (1 : ℝ) ≤ r := by
    have : 1 ≤ r := Nat.one_le_iff_ne_zero.2 fun h => by subst h; exact i₁.elim0
    exact_mod_cast this
  have w393323 : (r : ℝ) ≤ Λ := by linarith
  have w438249 : w740804 F ≤ Λ := by linarith
  have w726492 : ℓ ≤ Λ := by
    have := mul_le_mul_of_nonneg_left hr1 w122429
    linarith
  have w437587 : 0 ≤ Λ := by linarith
  have w262360 : 0 ≤ Λ + v436608 F := by linarith
  have w152520 : 0 ≤ 500 * ((m : ℝ) + 1) ^ 5 * (Λ + v436608 F) := mul_nonneg (by positivity) w262360
  have w076856 : (0 : ℝ) ≤ m ^ 5 * w740804 F + 40 * m ^ 4 * (r + v436608 F) * (r + 1) ^ m :=
    add_nonneg (mul_nonneg (by positivity) w205449) (by positivity)
  have w313712 : house ((1 : 𝓞 F) : F) = 1 := by simpa using house_intCast (K := F) 1
  by_cases hm : m < 2
  · have w611795 : w891010 r m = ∅ := by
      unfold w891010
      rw [Finset.Ico_eq_empty_of_le (by omega : m ≤ 1), Finset.biUnion_empty]
    refine ⟨⟨X, ⟨X, fun i => ⟨constantCoeff_X _ i, constantCoeff_X _ i⟩, fun η => ?_⟩,
      fun _ => 0, ?_, fun _ => 1, fun _ => ⟨one_ne_zero, ?_⟩, fun _ => 0, ?_, ?_, ?_⟩⟩
    · simp only [aeval_X_left_apply]
      exact ⟨fun _ _ => rfl, fun _ _ => rfl⟩
    · rw [w611795]
      simp
    · rw [w313712]
      exact Real.one_le_exp w152520
    · simp [w611795]
    · simp [w611795]
    · rw [w611795, Finset.sum_empty]
      exact w076856
  have w304552 : 2 ≤ m := by omega
  have hM : (2 : ℝ) ≤ m := by exact_mod_cast w304552
  have hM1 : (1 : ℝ) ≤ m := by linarith
  have hsurj : Function.Surjective (v080867 s) := fun x => by
    obtain ⟨c, hc, _⟩ := hs.w215121.lift x
    exact ⟨c, hc⟩
  have w528902 : δ ^ m ^ 3 ≠ 0 := pow_ne_zero _ hδ
  have w400602 := w500537 F r m s δ hsurj w792096
  have w853705 : house ((δ ^ m ^ 3 : 𝓞 F) : F) ≤ Real.exp (m ^ 3 * w740804 F) := by
    have hc : ((δ ^ m ^ 3 : 𝓞 F) : F) = (δ : F) ^ m ^ 3 := by push_cast; rfl
    rw [hc, house_pow]
    calc house (δ : F) ^ m ^ 3 ≤ Real.exp (w740804 F) ^ m ^ 3 :=
          pow_le_pow_left₀ (house_nonneg _) w006139 _
      _ = Real.exp (m ^ 3 * w740804 F) := by rw [← Real.exp_nat_mul]; push_cast; rfl
  have w299640 := w643381 F
  have w325725 := w078925 F
  have w938857 : 0 ≤ Real.log (w640820 F) := Real.log_nonneg (by linarith)
  obtain ⟨β, w499597⟩ : ∃ β : ℝ, β = Real.log (w640820 F) + m ^ 3 * w740804 F := ⟨_, rfl⟩
  obtain ⟨A, w948971⟩ : ∃ A : ℝ, A = ℓ + 3 * β + 3 * m * (r + 3) := ⟨_, rfl⟩
  have w979199 : 0 ≤ (m : ℝ) ^ 3 * w740804 F := mul_nonneg (by positivity) w205449
  have w814361 : 0 ≤ β := by rw [w499597]; linarith
  have w393177 : β ≤ A := by
    rw [w948971]
    have : (0 : ℝ) ≤ 3 * m * (r + 3) := by positivity
    linarith
  have w671926 : 0 ≤ A := by linarith
  have w051187 : w640820 F * house ((δ ^ m ^ 3 : 𝓞 F) : F) ≤ Real.exp β := by
    rw [w499597, Real.exp_add, Real.exp_log (by linarith)]
    exact mul_le_mul_of_nonneg_left w853705 (by linarith)
  obtain ⟨NF⟩ := hnormal F r m s i₁ i₂ (δ ^ m ^ 3) β A w304552 h12 w528902 w400602 w472571 w051187 w393177
  obtain ⟨Φ, hΦ⟩ := hinv (𝓞 F) r m i₁ NF.a NF.h NF.first.1 fun i => (NF.w517867 i).1
  have w800729 := hshift F r m s i₁ i₂ ℓ β A NF Φ (δ ^ m ^ 3) h12 w122429 w814361 w948971.ge hΦ w528902 w400602 w051187
  obtain ⟨⟨rank, w968779, hrank⟩, hsum, hcard, hpure⟩ := horder r m i₁ i₂
  have w120671 : ∀ i, constantCoeff (Φ i) = 0 := fun i => (hΦ.1 i).1
  have hM3 : (m : ℝ) ≤ (m : ℝ) ^ 3 := by
    simpa using pow_le_pow_right₀ hM1 (by norm_num : 1 ≤ 3)
  have hmono : ∀ k ≤ 5, (m : ℝ) ^ k * (Λ + v436608 F) ≤ (m : ℝ) ^ 5 * (Λ + v436608 F) :=
    fun k hk => mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hM1 hk) w262360
  have hA : A ≤ 15 * (m : ℝ) ^ 3 * (Λ + v436608 F) := by
    have p1 : (m : ℝ) ^ 3 * w740804 F ≤ (m : ℝ) ^ 3 * Λ :=
      mul_le_mul_of_nonneg_left w438249 (by positivity)
    have p2 : (m : ℝ) * r ≤ m * Λ := mul_le_mul_of_nonneg_left w393323 (by positivity)
    have w182631 : (m : ℝ) * Λ ≤ m ^ 3 * Λ := mul_le_mul_of_nonneg_right hM3 w437587
    have w682313 : Λ ≤ (m : ℝ) ^ 3 * Λ := le_mul_of_one_le_left w437587 (one_le_pow₀ hM1)
    have w868376 : (m : ℝ) ^ 3 * 2 ≤ m ^ 3 * (Λ + v436608 F) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have w849435 : 0 ≤ (m : ℝ) ^ 3 * v436608 F := by positivity
    rw [w948971, w499597]
    linarith
  have w256699 : 500 * (m : ℝ) ^ 5 * (Λ + v436608 F) ≤ 500 * ((m : ℝ) + 1) ^ 5 * (Λ + v436608 F) :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) (by linarith) 5) (by norm_num)) w262360
  have w340479 : (2 : ℝ) ≤ (m : ℝ) ^ 5 * (Λ + v436608 F) := by
    have := hmono 0 (by norm_num)
    simp only [pow_zero, one_mul] at this
    linarith
  have w975158 : (m : ℝ) ^ 3 * (r + v436608 F) ≤ (m : ℝ) ^ 3 * (Λ + v436608 F) :=
    mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  obtain ⟨wt, hwt⟩ : ∃ wt : (Fin r →₀ ℕ) → ℝ, ∀ μ, wt μ = 30 * (m : ℝ) ^ 3 * (r + v436608 F) +
      (if μ.degree = μ i₁ then (m : ℝ) ^ 3 * w740804 F else 0) + 3 * m + ℓ * μ.degree -
        ((μ i₁ : ℝ) - μ i₂) * A := ⟨_, fun _ => rfl⟩
  refine ⟨⟨Φ, ⟨_, hΦ⟩, rank, w968779, fun μ => if μ.degree = μ i₁ then δ ^ m ^ 3 else 1, ?_, wt,
    ?_, ?_, ?_⟩⟩
  · intro μ
    split_ifs
    · refine ⟨w528902, w853705.trans (Real.exp_le_exp.2 ?_)⟩
      have := hmono 3 (by norm_num)
      have : (m : ℝ) ^ 3 * w740804 F ≤ (m : ℝ) ^ 3 * (Λ + v436608 F) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      linarith
    · exact ⟨one_ne_zero, by rw [w313712]; exact Real.one_le_exp w152520⟩
  · intro μ hμ
    have hD : (μ.degree : ℝ) ≤ m := by exact_mod_cast (w592509 hμ).le
    have w350689 : (μ i₁ : ℝ) ≤ μ.degree := by exact_mod_cast w027250 μ i₁
    have w158765 : (μ i₂ : ℝ) ≤ μ.degree := by exact_mod_cast w027250 μ i₂
    have hp : 0 ≤ (if μ.degree = μ i₁ then (m : ℝ) ^ 3 * w740804 F else 0) ∧
        (if μ.degree = μ i₁ then (m : ℝ) ^ 3 * w740804 F else 0) ≤
          (m : ℝ) ^ 3 * w740804 F := by
      split_ifs
      · exact ⟨w979199, le_rfl⟩
      · exact ⟨le_rfl, w979199⟩
    have e1 : ℓ * μ.degree ≤ Λ * m := mul_le_mul w726492 hD (Nat.cast_nonneg _) w437587
    have e2 : 0 ≤ ℓ * μ.degree := mul_nonneg w122429 (Nat.cast_nonneg _)
    have w694113 : (μ i₂ : ℝ) * A ≤ m * A := mul_le_mul_of_nonneg_right (w158765.trans hD) w671926
    have w033666 : 0 ≤ (μ i₂ : ℝ) * A := mul_nonneg (Nat.cast_nonneg _) w671926
    have w574061 : (μ i₁ : ℝ) * A ≤ m * A := mul_le_mul_of_nonneg_right (w350689.trans hD) w671926
    have w727708 : 0 ≤ (μ i₁ : ℝ) * A := mul_nonneg (Nat.cast_nonneg _) w671926
    have w586233 : (m : ℝ) * A ≤ m * (15 * (m : ℝ) ^ 3 * (Λ + v436608 F)) :=
      mul_le_mul_of_nonneg_left hA (by positivity)
    have w734877 : (m : ℝ) ^ 3 * w740804 F ≤ (m : ℝ) ^ 3 * (Λ + v436608 F) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have w089285 : (m : ℝ) * 2 ≤ m * (Λ + v436608 F) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have w931234 : Λ * m ≤ m * (Λ + v436608 F) := by
      have : 0 ≤ (m : ℝ) * v436608 F := by positivity
      linarith
    have w341140 : 0 ≤ 30 * (m : ℝ) ^ 3 * (r + v436608 F) := by positivity
    have h1 := hmono 1 (by norm_num)
    have h3 := hmono 3 (by norm_num)
    have h4 := hmono 4 (by norm_num)
    rw [hwt μ, abs_le]
    constructor <;> linarith
  · intro μ hμ n
    have w795580 := w592509 hμ
    obtain ⟨P, w614946, w341724, w463814, w704251⟩ := w800729 μ hμ n
    have hc0 : 0 ≤ (if μ.degree = μ i₁ then house ((δ ^ m ^ 3 : 𝓞 F) : F) else 1) := by
      split_ifs
      · exact house_nonneg _
      · exact zero_le_one
    have hc : (if μ.degree = μ i₁ then house ((δ ^ m ^ 3 : 𝓞 F) : F) else 1) ≤
        Real.exp (if μ.degree = μ i₁ then (m : ℝ) ^ 3 * w740804 F else 0) := by
      split_ifs
      · exact w853705
      · simp
    obtain ⟨P', w976730, w216837⟩ := hlift F r m s ℓ Λ _ hs
      (add_nonneg (mul_nonneg (abs_nonneg _) (mul_nonneg (mul_nonneg hc0 (by positivity))
        (Real.exp_pos _).le)) (Real.exp_pos _).le) P w704251
    refine ⟨P', w110655 (by omega) w614946 w976730, ?_, ?_, ?_⟩
    · rw [w935829 w120671 w976730 μ w795580]
      exact w341724
    · intro ν hν hlt
      rw [w935829 w120671 w976730 ν (w592509 hν)]
      refine w463814 ν hν ?_ ?_
      · rintro rfl
        exact lt_irrefl _ hlt
      · intro hE
        exact absurd hlt (not_lt.2 (hrank μ hμ ν hν hE).le)
    · refine ⟨w216837.1, fun ν => (w216837.2 ν).trans ?_⟩
      have key : Real.exp (30 * m ^ 3 * (r + v436608 F)) *
          ((if μ.degree = μ i₁ then house ((δ ^ m ^ 3 : 𝓞 F) : F) else 1) * 8 ^ m *
            Real.exp (ℓ * μ.degree - ((μ i₁ : ℝ) - μ i₂) * A)) ≤ Real.exp (wt μ) := by
        have e : wt μ = 30 * (m : ℝ) ^ 3 * (r + v436608 F) +
            ((if μ.degree = μ i₁ then (m : ℝ) ^ 3 * w740804 F else 0) +
              (3 * m + (ℓ * μ.degree - ((μ i₁ : ℝ) - μ i₂) * A))) := by rw [hwt μ]; ring
        rw [e, Real.exp_add, Real.exp_add, Real.exp_add, mul_assoc _ (8 ^ m)]
        exact mul_le_mul_of_nonneg_left (mul_le_mul hc (mul_le_mul_of_nonneg_right
          (w640770 m) (Real.exp_pos _).le) (by positivity) (Real.exp_pos _).le)
          (Real.exp_pos _).le
      have w623877 : 30 * (m : ℝ) ^ 3 * (r + v436608 F) + 6 * m ^ 2 * A ≤
          500 * ((m : ℝ) + 1) ^ 5 * (Λ + v436608 F) - 1 := by
        have f1 : 6 * (m : ℝ) ^ 2 * A ≤ 6 * m ^ 2 * (15 * (m : ℝ) ^ 3 * (Λ + v436608 F)) :=
          mul_le_mul_of_nonneg_left hA (by positivity)
        have h3 := hmono 3 (by norm_num)
        linarith
      have w522194 : 200 * (m : ℝ) ^ 3 * Λ ≤ 500 * ((m : ℝ) + 1) ^ 5 * (Λ + v436608 F) - 1 := by
        have h3 := hmono 3 (by norm_num)
        have : (m : ℝ) ^ 3 * Λ ≤ (m : ℝ) ^ 3 * (Λ + v436608 F) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        linarith
      calc Real.exp (30 * m ^ 3 * (r + v436608 F)) * (|(n : ℝ)| *
            ((if μ.degree = μ i₁ then house ((δ ^ m ^ 3 : 𝓞 F) : F) else 1) * 8 ^ m *
              Real.exp (ℓ * μ.degree - ((μ i₁ : ℝ) - μ i₂) * A)) + Real.exp (6 * m ^ 2 * A)) +
            Real.exp (200 * m ^ 3 * Λ)
          = |(n : ℝ)| * (Real.exp (30 * m ^ 3 * (r + v436608 F)) *
            ((if μ.degree = μ i₁ then house ((δ ^ m ^ 3 : 𝓞 F) : F) else 1) * 8 ^ m *
              Real.exp (ℓ * μ.degree - ((μ i₁ : ℝ) - μ i₂) * A))) +
            (Real.exp (30 * m ^ 3 * (r + v436608 F) + 6 * m ^ 2 * A) +
              Real.exp (200 * m ^ 3 * Λ)) := by rw [Real.exp_add]; ring
        _ ≤ |(n : ℝ)| * Real.exp (wt μ) + Real.exp (500 * ((m : ℝ) + 1) ^ 5 * (Λ + v436608 F)) :=
          add_le_add (mul_le_mul_of_nonneg_left key (abs_nonneg _))
            (w412451 w623877 w522194)
  · have w220495 : ∀ μ ∈ w891010 r m, ((m : ℝ) - μ.degree) * (wt μ - ℓ * μ.degree) =
        ((m : ℝ) - μ.degree) * (30 * (m : ℝ) ^ 3 * (r + v436608 F) + 3 * m) +
          ((m : ℝ) - μ.degree) * (if μ.degree = μ i₁ then (m : ℝ) ^ 3 * w740804 F else 0) -
          A * (((m : ℝ) - μ.degree) * ((μ i₁ : ℝ) - μ i₂)) := fun μ _ => by rw [hwt μ]; ring
    rw [Finset.sum_congr rfl w220495, Finset.sum_sub_distrib, Finset.sum_add_distrib,
      ← Finset.mul_sum, hsum, mul_zero, sub_zero]
    have h1 : ∑ μ ∈ w891010 r m, ((m : ℝ) - μ.degree) * (30 * (m : ℝ) ^ 3 * (r + v436608 F) + 3 * m) ≤
        ∑ μ ∈ w891010 r m, (m : ℝ) * (30 * (m : ℝ) ^ 3 * (r + v436608 F) + 3 * m) :=
      Finset.sum_le_sum fun μ _ => mul_le_mul_of_nonneg_right
        (by linarith [(Nat.cast_nonneg μ.degree : (0 : ℝ) ≤ _)]) (by positivity)
    rw [Finset.sum_const, nsmul_eq_mul] at h1
    have h2 : ∑ μ ∈ w891010 r m, ((m : ℝ) - μ.degree) *
          (if μ.degree = μ i₁ then (m : ℝ) ^ 3 * w740804 F else 0) ≤
        ∑ μ ∈ (w891010 r m).filter (fun μ => μ.degree = μ i₁),
          (m : ℝ) * ((m : ℝ) ^ 3 * w740804 F) := by
      rw [Finset.sum_filter]
      refine Finset.sum_le_sum fun μ _ => ?_
      split_ifs
      · exact mul_le_mul_of_nonneg_right
          (by linarith [(Nat.cast_nonneg μ.degree : (0 : ℝ) ≤ _)]) w979199
      · simp
    rw [Finset.sum_const, nsmul_eq_mul] at h2
    have w559366 : ((w891010 r m).card : ℝ) ≤ ((r : ℝ) + 1) ^ m := by exact_mod_cast hcard
    have w185655 : (((w891010 r m).filter fun μ => μ.degree = μ i₁).card : ℝ) ≤ m := by
      exact_mod_cast hpure
    have hT : (2 : ℝ) ≤ r + v436608 F := by linarith
    have w456038 := mul_le_mul_of_nonneg_right w559366
      (by positivity : (0 : ℝ) ≤ (m : ℝ) * (30 * (m : ℝ) ^ 3 * (r + v436608 F) + 3 * m))
    have w475049 : (m : ℝ) * (30 * (m : ℝ) ^ 3 * (r + v436608 F) + 3 * m) ≤
        40 * m ^ 4 * (r + v436608 F) := by
      have f1 : (m : ℝ) ^ 2 ≤ m ^ 4 := pow_le_pow_right₀ hM1 (by norm_num)
      have f2 : (m : ℝ) ^ 4 * 2 ≤ m ^ 4 * (r + v436608 F) :=
        mul_le_mul_of_nonneg_left hT (by positivity)
      have w207706 : (0 : ℝ) ≤ (m : ℝ) ^ 4 := by positivity
      linarith
    have w303567 := mul_le_mul_of_nonneg_left w475049 (by positivity : (0 : ℝ) ≤ ((r : ℝ) + 1) ^ m)
    have w824431 := mul_le_mul_of_nonneg_right w185655
      (mul_nonneg (by positivity) w979199 : (0 : ℝ) ≤ (m : ℝ) * ((m : ℝ) ^ 3 * w740804 F))
    linarith

end w439130.w906888
