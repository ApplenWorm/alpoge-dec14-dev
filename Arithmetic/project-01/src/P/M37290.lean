module
public import P.M87805
public import P.M52286

@[expose] public section

noncomputable section

namespace w439130.w611278

open NumberField Height MvPolynomial IsDedekindDomain Module

private lemma w525258 {ι : Type} (M : ℕ) (hM : 1 ≤ M) (T : Finset ι) :
    (∀ m, |(((∏ j ∈ T, (1 - X j ^ M : MvPolynomial ι ℤ)).coeff m : ℤ) : ℝ)| ≤ 1) ∧
      ∀ m j, j ∉ T → m j ≠ 0 → (∏ j ∈ T, (1 - X j ^ M : MvPolynomial ι ℤ)).coeff m = 0 := by
  classical
  induction T using Finset.induction_on with
  | empty =>
    refine ⟨fun m => ?_, fun m j _ hm => ?_⟩
    · simp only [Finset.prod_empty, coeff_one]
      split_ifs <;> simp
    · simp only [Finset.prod_empty, coeff_one]
      rw [ite_eq_right_iff]
      rintro rfl
      exact absurd rfl hm
  | insert a T w404379 ih =>
    obtain ⟨hb, hs⟩ := ih
    rw [Finset.prod_insert w404379]
    set p := ∏ j ∈ T, (1 - X j ^ M : MvPolynomial ι ℤ)
    have key : ∀ m, ((1 - X a ^ M) * p).coeff m =
        p.coeff m - if Finsupp.single a M ≤ m then p.coeff (m - Finsupp.single a M) else 0 := by
      intro m
      rw [sub_mul, one_mul, coeff_sub, mul_comm, X_pow_eq_monomial, coeff_mul_monomial']
      simp
    refine ⟨fun m => ?_, fun m j hj hm => ?_⟩
    · rw [key]
      split_ifs with h
      · have w960052 : m a ≠ 0 := by
          have := h a
          simp only [Finsupp.single_eq_same] at this
          omega
        rw [hs m a w404379 w960052, zero_sub]
        push_cast
        rw [abs_neg]
        exact hb _
      · simpa using hb m
    · rw [key]
      have w110581 : j ≠ a := fun h => hj (h ▸ Finset.mem_insert_self _ _)
      have w415066 : j ∉ T := fun h => hj (Finset.mem_insert_of_mem h)
      rw [hs m j w415066 hm]
      split_ifs with h
      · rw [hs _ j w415066]
        · simp
        · simpa [Finsupp.single_apply, Ne.symm w110581] using hm
      · simp

private lemma w575444 (d g : ℕ) (ι : Type) [Fintype ι] (L : Type)
    [Field L] [NumberField L] (hL : finrank ℚ L ≤ d) (ω : ι → 𝓞 L) (q : ℕ) (hq : q.Prime)
    (w146431 : q ≤ d)
    (hω : ∀ w : HeightOneSpectrum (𝓞 L), (q : 𝓞 L) ∈ w.asIdeal → ∃ f, ω f ∉ w.asIdeal) :
    ∃ Φ : ι → MvPolynomial ι ℤ,
      (∀ f, (Φ f).totalDegree ≤ (Fintype.card ι + 1) * ((g + 1) * (d ^ d).factorial)) ∧
        (∀ f m, |(((Φ f).coeff m : ℤ) : ℝ)| ≤ 1) ∧
        ∀ w : HeightOneSpectrum (𝓞 L), (q : 𝓞 L) ∈ w.asIdeal →
          ∑ f, aeval ω (Φ f) * ω f ^ g ∉ w.asIdeal := by
  classical
  set M := (g + 1) * (d ^ d).factorial with hM
  have hM1 : 1 ≤ M := Nat.one_le_iff_ne_zero.mpr (by positivity)
  have w998494 : g ≤ M := le_trans (Nat.le_succ g) (Nat.le_mul_of_pos_right _ (Nat.factorial_pos _))
  set σ := Fintype.equivFin ι
  let Φ : ι → MvPolynomial ι ℤ := fun f =>
    X f ^ (M - g) * ∏ j ∈ Finset.univ.filter (fun j => σ j < σ f), (1 - X j ^ M)
  refine ⟨Φ, fun f => ?_, fun f m => ?_, fun w hw => ?_⟩
  ·
    have h1 : ∀ j, (1 - X j ^ M : MvPolynomial ι ℤ).totalDegree ≤ M := fun j =>
      (totalDegree_sub _ _).trans (by simp)
    calc (Φ f).totalDegree
        ≤ (X f ^ (M - g) : MvPolynomial ι ℤ).totalDegree +
            (∏ j ∈ Finset.univ.filter (fun j => σ j < σ f), (1 - X j ^ M :
              MvPolynomial ι ℤ)).totalDegree := totalDegree_mul _ _
      _ ≤ M + Fintype.card ι * M := by
          gcongr
          · rw [totalDegree_X_pow]
            omega
          · refine (totalDegree_finsetProd _ _).trans ?_
            refine (Finset.sum_le_card_nsmul _ _ M fun j _ => h1 j).trans ?_
            rw [smul_eq_mul]
            gcongr
            exact Finset.card_filter_le _ _
      _ = (Fintype.card ι + 1) * M := by ring
  ·
    obtain ⟨hb, -⟩ :=
      w525258 M hM1 (Finset.univ.filter (fun j => σ j < σ f))
    change |(((X f ^ (M - g) * ∏ j ∈ Finset.univ.filter (fun j => σ j < σ f),
      (1 - X j ^ M : MvPolynomial ι ℤ)).coeff m : ℤ) : ℝ)| ≤ 1
    rw [mul_comm, X_pow_eq_monomial, coeff_mul_monomial']
    split_ifs
    · simpa using hb _
    · simp
  ·
    intro hmem
    set F := 𝓞 L ⧸ w.asIdeal
    let _ : Field F := Ideal.Quotient.field w.asIdeal
    let _ : Fintype F := Fintype.ofFinite F
    set π := Ideal.Quotient.mk w.asIdeal
    have hcard : Fintype.card F ≤ d ^ d := by
      have hdvd : ((Ideal.absNorm w.asIdeal : ℕ) : ℤ) ∣ Algebra.norm ℤ (q : 𝓞 L) :=
        Ideal.absNorm_dvd_norm_of_mem hw
      rw [show (q : 𝓞 L) = algebraMap ℤ (𝓞 L) (q : ℤ) by simp, Algebra.norm_algebraMap,
        RingOfIntegers.rank] at hdvd
      have w956047 : Ideal.absNorm w.asIdeal ∣ q ^ finrank ℚ L := by exact_mod_cast hdvd
      have hpos : 0 < q ^ finrank ℚ L := pow_pos hq.pos _
      have habs : Ideal.absNorm w.asIdeal = Fintype.card F := by
        rw [Ideal.absNorm_apply, Submodule.cardQuot_apply, Nat.card_eq_fintype_card]
      rw [← habs]
      calc Ideal.absNorm w.asIdeal ≤ q ^ finrank ℚ L := Nat.le_of_dvd hpos w956047
        _ ≤ q ^ d := Nat.pow_le_pow_right hq.pos hL
        _ ≤ d ^ d := Nat.pow_le_pow_left w146431 d
    have w461576 : ∀ a : F, a ≠ 0 → a ^ M = 1 := by
      intro a ha
      have h1 : a ^ (Fintype.card F - 1) = 1 := FiniteField.pow_card_sub_one_eq_one a ha
      have h2 : 1 < Fintype.card F := Fintype.one_lt_card
      have w672845 : Fintype.card F - 1 ∣ M :=
        (Nat.dvd_factorial (by omega) (by omega)).trans (Dvd.intro_left _ rfl)
      obtain ⟨k, hk⟩ := w672845
      rw [hk, pow_mul, h1, one_pow]
    obtain ⟨f₀, hf₀, w159613⟩ :=
      (Finset.univ.filter (fun f => ω f ∉ w.asIdeal)).exists_min_image σ
        (by obtain ⟨f, hf⟩ := hω w hw; exact ⟨f, by simp [hf]⟩)
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hf₀ w159613
    have hbelow : ∀ j, σ j < σ f₀ → π (ω j) = 0 := by
      intro j hj
      rw [Ideal.Quotient.eq_zero_iff_mem]
      by_contra w462557
      exact absurd (w159613 j w462557) (not_le.mpr hj)
    have w300848 : π (ω f₀) ^ M = 1 := w461576 _ (by rwa [Ne, Ideal.Quotient.eq_zero_iff_mem])
    have hsum : π (∑ f, aeval ω (Φ f) * ω f ^ g) = 1 := by
      have w220495 : ∀ f, π (aeval ω (Φ f) * ω f ^ g) = π (ω f) ^ M *
          ∏ j ∈ Finset.univ.filter (fun j => σ j < σ f), (1 - π (ω j) ^ M) := by
        intro f
        simp only [Φ, map_mul, map_pow, map_prod, map_sub, map_one, aeval_X]
        rw [mul_right_comm, ← pow_add, Nat.sub_add_cancel w998494]
      rw [map_sum, Finset.sum_eq_single f₀]
      · rw [w220495, w300848, one_mul]
        refine Finset.prod_eq_one fun j hj => ?_
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
        rw [hbelow j hj, zero_pow (by omega), sub_zero]
      · intro f _ hf
        rw [w220495]
        rcases lt_or_gt_of_ne (σ.injective.ne hf) with h | h
        · rw [hbelow f h, zero_pow (by omega), zero_mul]
        · refine mul_eq_zero_of_right _ (Finset.prod_eq_zero (i := f₀) (by simp [h]) ?_)
          rw [w300848, sub_self]
      · simp
    rw [(Ideal.Quotient.eq_zero_iff_mem).mpr hmem] at hsum
    exact zero_ne_one hsum

def w877332 (N : ℕ) : ℕ := (N + 1) * ((N + 1) * (N ^ N).factorial)

def w382128 (N : ℕ) : ℕ :=
  (N + 1) * (w877332 N + 1) ^ N *
    (N * (w877332 N + 1) + N + 3 + w877332 N) + N

private lemma w352543 {N d g k : ℕ} (hd : d ≤ N) (hg : g ≤ N)
    (hk : k ≤ N) : (k + 1) * ((g + 1) * (d ^ d).factorial) ≤ w877332 N := by
  have h1 : d ^ d ≤ N ^ N := by
    rcases Nat.eq_zero_or_pos d with rfl | w579870
    · rcases Nat.eq_zero_or_pos N with rfl | w595136
      · simp
      · simpa using Nat.one_le_pow N N w595136
    · calc d ^ d ≤ N ^ d := Nat.pow_le_pow_left hd d
        _ ≤ N ^ N := Nat.pow_le_pow_right (by omega) hd
  have h2 := Nat.factorial_le h1
  unfold w877332
  exact Nat.mul_le_mul (by omega) (Nat.mul_le_mul (by omega) h2)

private lemma w783949 : Primrec₂ fun a n : ℕ => a ^ n := by
  have h : Primrec fun p : ℕ × ℕ => (fun x => p.1 * x)^[p.2] 1 :=
    Primrec.nat_iterate Primrec.snd (Primrec.const 1)
      (Primrec.nat_mul.comp (Primrec.fst.comp Primrec.fst) Primrec.snd).to₂
  refine h.of_eq fun p => ?_
  obtain ⟨a, n⟩ := p
  dsimp only
  induction n with
  | zero => simp
  | succ n ih => rw [Function.iterate_succ_apply', ih, pow_succ, mul_comm]

private lemma w438686 : Primrec Nat.factorial := by
  have h : Primrec fun n : ℕ => Nat.rec (motive := fun _ => ℕ) 1 (fun y IH => (y + 1) * IH) n :=
    Primrec.nat_rec' Primrec.id (Primrec.const 1)
      (Primrec.nat_mul.comp (Primrec.succ.comp (Primrec.fst.comp Primrec.snd))
        (Primrec.snd.comp Primrec.snd)).to₂
  refine h.of_eq fun n => ?_
  induction n with
  | zero => rfl
  | succ k ih => rw [Nat.factorial_succ, ← ih]

private lemma w489239 : Primrec w877332 := by
  have hsucc : Primrec fun N : ℕ => N + 1 := Primrec.succ
  have h : Primrec fun N : ℕ => (N + 1) * ((N + 1) * (N ^ N).factorial) :=
    Primrec.nat_mul.comp hsucc (Primrec.nat_mul.comp hsucc
      (w438686.comp (w783949.comp Primrec.id Primrec.id)))
  exact h.of_eq fun N => rfl

theorem w397589 : Computable w382128 := by
  have hE := w489239
  have hsucc : Primrec fun N : ℕ => N + 1 := Primrec.succ
  have w400209 : Primrec fun N : ℕ => w877332 N + 1 := Primrec.succ.comp hE
  have hP : Primrec fun N : ℕ => (w877332 N + 1) ^ N :=
    w783949.comp w400209 Primrec.id
  have hX : Primrec fun N : ℕ =>
      N * (w877332 N + 1) + N + 3 + w877332 N :=
    Primrec.nat_add.comp (Primrec.nat_add.comp (Primrec.nat_add.comp
      (Primrec.nat_mul.comp Primrec.id w400209) Primrec.id) (Primrec.const 3)) hE
  have h : Primrec fun N : ℕ => (N + 1) * (w877332 N + 1) ^ N *
      (N * (w877332 N + 1) + N + 3 + w877332 N) + N :=
    Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.nat_mul.comp hsucc hP) hX) Primrec.id
  exact (h.of_eq fun N => rfl).to_comp

private lemma w328203 {N k g D₀ : ℕ}
    (w341762 : w877332 N = D₀)
    (hk : k ≤ N) (hg : g ≤ N) :
    (g : ℝ) ≤ w382128 N ∧
      (k + 1) * ((D₀ : ℝ) + 1) ^ k * (k * Real.log (D₀ + 1) + Real.log ((N : ℝ) + 1)) +
        Real.log k ≤ w382128 N ∧
      2 * (k + 1) * ((D₀ : ℝ) + 1) ^ k ≤ w382128 N ∧
      (k + 1) * ((D₀ : ℝ) + 1) ^ k * D₀ + g ≤ w382128 N := by
  have w595136 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have hD0 : (0 : ℝ) ≤ D₀ := Nat.cast_nonneg D₀
  have w290670 : (k : ℝ) ≤ N := by exact_mod_cast hk
  have w141222 : (g : ℝ) ≤ N := by exact_mod_cast hg
  set a : ℝ := ((D₀ : ℝ) + 1) ^ k with ha
  set β : ℝ := k * Real.log (D₀ + 1) + Real.log ((N : ℝ) + 1) with hβ
  set P : ℝ := ((D₀ : ℝ) + 1) ^ N with hP
  have hP0 : 0 ≤ P := by positivity
  have w350689 : 1 ≤ a := one_le_pow₀ (by linarith)
  have w745873 : a ≤ P := pow_le_pow_right₀ (by linarith) hk
  have w003307 : 0 ≤ ((N : ℝ) + 1) * P := by positivity
  have w814361 : 0 ≤ β := by
    have : 0 ≤ Real.log ((D₀ : ℝ) + 1) := Real.log_nonneg (by linarith)
    have : 0 ≤ Real.log ((N : ℝ) + 1) := Real.log_nonneg (by linarith)
    positivity
  have hF : (w382128 N : ℝ) =
      (N + 1) * P * (N * ((D₀ : ℝ) + 1) + N + 3 + D₀) + N := by
    rw [hP, ← w341762]
    unfold w382128
    push_cast
    ring
  have w621846 : β ≤ N * ((D₀ : ℝ) + 1) + (N + 1) := by
    have h1 : Real.log ((D₀ : ℝ) + 1) ≤ (D₀ : ℝ) + 1 := Real.log_le_self (by linarith)
    have h2 : Real.log ((N : ℝ) + 1) ≤ N + 1 := Real.log_le_self (by linarith)
    have h3 : (k : ℝ) * Real.log ((D₀ : ℝ) + 1) ≤ N * ((D₀ : ℝ) + 1) :=
      mul_le_mul w290670 h1 (Real.log_nonneg (by linarith)) w595136
    rw [hβ]
    linarith
  have hka : (k + 1) * a ≤ (N + 1) * P := mul_le_mul (by linarith) w745873 (by linarith) (by linarith)
  rw [hF]
  refine ⟨?_, ?_, ?_, ?_⟩
  · have : 0 ≤ (N + 1) * P * (N * ((D₀ : ℝ) + 1) + N + 3 + D₀) := by positivity
    linarith
  · have h1 : (k + 1) * a * β ≤ (N + 1) * P * (N * ((D₀ : ℝ) + 1) + (N + 1)) :=
      mul_le_mul hka w621846 w814361 w003307
    have h2 : Real.log k ≤ N := (Real.log_le_self (Nat.cast_nonneg k)).trans w290670
    have h3 : 0 ≤ (N + 1) * P * (2 + D₀) := by positivity
    have h4 : (N + 1) * P * (N * ((D₀ : ℝ) + 1) + N + 3 + D₀) + N =
        (N + 1) * P * (N * ((D₀ : ℝ) + 1) + (N + 1)) + (N + 1) * P * (2 + D₀) + N := by ring
    linarith
  · have h1 : 2 * (k + 1) * a ≤ (N + 1) * P * 2 := by nlinarith
    have h3 : 0 ≤ (N + 1) * P * (N * ((D₀ : ℝ) + 1) + N + 1 + D₀) := by positivity
    have h4 : (N + 1) * P * (N * ((D₀ : ℝ) + 1) + N + 3 + D₀) + N =
        (N + 1) * P * 2 + (N + 1) * P * (N * ((D₀ : ℝ) + 1) + N + 1 + D₀) + N := by ring
    linarith
  · have h1 : (k + 1) * a * D₀ ≤ (N + 1) * P * D₀ := mul_le_mul_of_nonneg_right hka hD0
    have h3 : 0 ≤ (N + 1) * P * (N * ((D₀ : ℝ) + 1) + N + 3) := by positivity
    have h4 : (N + 1) * P * (N * ((D₀ : ℝ) + 1) + N + 3 + D₀) + N =
        (N + 1) * P * D₀ + (N + 1) * P * (N * ((D₀ : ℝ) + 1) + N + 3) + N := by ring
    linarith

theorem w843105 : w813327 w382128 := by
  classical
  intro N d g ι _ w490760 w469849 w844260 L _ _ hL ω S w038838 hint hprim
  set D₀ : ℕ := w877332 N with w341762
  set k : ℕ := Fintype.card ι with hk
  have w059454 : (k + 1) * ((g + 1) * (d ^ d).factorial) ≤ D₀ :=
    w352543 w490760 w469849 w844260
  set c : ℝ := N + 1 with hc
  set a : ℝ := ((D₀ : ℝ) + 1) ^ k with ha
  set β : ℝ := k * Real.log (D₀ + 1) + Real.log c with hβ
  have w595136 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have hD0 : (0 : ℝ) ≤ D₀ := Nat.cast_nonneg D₀
  have hc1 : 1 ≤ c := by rw [hc]; linarith
  have w350689 : 1 ≤ a := one_le_pow₀ (by linarith)
  have w814361 : 0 ≤ β := by
    have : 0 ≤ Real.log ((D₀ : ℝ) + 1) := Real.log_nonneg (by linarith)
    have : 0 ≤ Real.log c := Real.log_nonneg hc1
    positivity
  have w890963 : 0 ≤ Real.log k := Real.log_natCast_nonneg k
  have w828552 := w328203 (D₀ := D₀) w341762.symm w844260 w469849
  set w016332 : ℝ := (w382128 N : ℝ) with w659589
  have w822889 : (g : ℝ) ≤ w016332 := w828552.1
  have hA1 : (k + 1) * a * β + Real.log k ≤ w016332 := w828552.2.1
  have hA2 : 2 * (k + 1) * a ≤ w016332 := w828552.2.2.1
  have w427030 : (k + 1) * a * D₀ + g ≤ w016332 := w828552.2.2.2
  have w819175 : 0 ≤ w016332 := Nat.cast_nonneg _
  clear w828552
  set n : ℝ := (finrank ℚ L : ℝ) with hn
  have w143865 : 0 ≤ n := Nat.cast_nonneg _
  have hδ : 0 ≤ Real.log |(discr L : ℝ)| := by
    apply Real.log_nonneg
    rw [← Int.cast_abs]
    exact_mod_cast Int.one_le_abs (discr_ne_zero L)
  have hswap : ∀ y : L, logHeight ![(1 : L), y] = logHeight₁ y := fun y => by
    rw [logHeight_swap, logHeight₁_eq_logHeight]
  simp only [hswap]
  set T : ℝ := ∑ f, logHeight₁ (ω f) with hT
  have w404670 : 0 ≤ T := Finset.sum_nonneg fun _ _ => zero_le_logHeight₁ _
  let ω' : ι → 𝓞 L := fun f => ⟨ω f, hint f⟩
  have w673705 : ∀ f, algebraMap (𝓞 L) L (ω' f) = ω f := fun _ => rfl
  rcases S.eq_empty_or_nonempty with rfl | hS
  ·
    obtain ⟨f₀, hf₀⟩ := Function.ne_iff.mp w038838
    have hf₀' : ω f₀ ≠ 0 := by simpa using hf₀
    let A : ι → L := Pi.single f₀ (ω f₀ ^ g)⁻¹
    refine ⟨A, ?_, by simp, fun f => ?_⟩
    · rw [Fintype.sum_eq_single f₀ (fun f hf => by simp [A, hf])]
      simpa [A] using inv_mul_cancel₀ (pow_ne_zero g hf₀')
    · have hA : logHeight₁ (A f) ≤ g * T := by
        by_cases hf : f = f₀
        · subst hf
          rw [show A f = (ω f ^ g)⁻¹ by simp [A], logHeight₁_inv, logHeight₁_pow]
          exact mul_le_mul_of_nonneg_left
            (Finset.single_le_sum (fun _ _ => zero_le_logHeight₁ _) (Finset.mem_univ _))
            (Nat.cast_nonneg g)
        · rw [show A f = 0 by simp [A, hf], logHeight₁_zero]
          positivity
      simp only [Finset.sum_empty, zero_add, mul_one]
      have h1 : (g : ℝ) * T ≤ w016332 * T := mul_le_mul_of_nonneg_right w822889 w404670
      have h2 : 0 ≤ w016332 * Real.log |(discr L : ℝ)| := mul_nonneg w819175 hδ
      have h3 : 0 ≤ w016332 * n := mul_nonneg w819175 w143865
      have h4 : w016332 * (T + Real.log |(discr L : ℝ)| + n) =
          w016332 * T + w016332 * Real.log |(discr L : ℝ)| + w016332 * n := by ring
      linarith
  have w259098 : ∀ q ∈ S, ∀ w : HeightOneSpectrum (𝓞 L), ((q : ℕ) : 𝓞 L) ∈ w.asIdeal →
      ∃ f, ω' f ∉ w.asIdeal := by
    intro q hq w hw
    obtain ⟨f, hf⟩ := hprim q hq w hw
    refine ⟨f, ?_⟩
    rw [← HeightOneSpectrum.valuation_eq_one_iff_notMem (v := w) (K := L), w673705]
    exact hf
  have key : ∀ q ∈ S, ∃ Φ : ι → MvPolynomial ι ℤ, (∀ f, (Φ f).totalDegree ≤ D₀) ∧
      (∀ f m, |(((Φ f).coeff m : ℤ) : ℝ)| ≤ c) ∧
      ∀ w : HeightOneSpectrum (𝓞 L), ((q : ℕ) : 𝓞 L) ∈ w.asIdeal →
        ∑ f, aeval ω' (Φ f) * ω' f ^ g ∉ w.asIdeal := by
    intro q hq
    by_cases w146431 : (q : ℕ) ≤ d
    · obtain ⟨Φ, h1, h2, h3⟩ :=
        w575444 d g ι L hL ω' q q.prop w146431 (w259098 q hq)
      exact ⟨Φ, fun f => (h1 f).trans w059454, fun f m => (h2 f m).trans hc1, h3⟩
    · obtain ⟨l, hl, hw⟩ :=
        w155738 d g ι L hL ω' q q.prop (not_le.mp w146431) (w259098 q hq)
      refine ⟨fun f => MvPolynomial.C (l f : ℤ),
        fun f => by rw [MvPolynomial.totalDegree_C]; exact Nat.zero_le _, fun f m => ?_,
        fun w hqw => by simpa using hw w hqw⟩
      rw [MvPolynomial.coeff_C]
      split_ifs
      · rw [hc]
        push_cast
        rw [abs_of_nonneg (by positivity)]
        have : (l f : ℝ) ≤ N := by exact_mod_cast (hl f).trans w490760
        linarith
      · simp only [Int.cast_zero, abs_zero]
        linarith
  choose! w174210 w860004 w140745 w769486 using key
  obtain ⟨e, he1, he0, w768638⟩ := w717843 S
  set Φ : ι → MvPolynomial ι ℤ := fun f => ∑ q ∈ S, MvPolynomial.C (e q) * w174210 q f with hΦ
  set B : ι → 𝓞 L := fun f => aeval ω' (Φ f) with hB
  set x : 𝓞 L := ∑ f, B f * ω' f ^ g with hx
  set X : Nat.Primes → 𝓞 L := fun q => ∑ f, aeval ω' (w174210 q f) * ω' f ^ g with hX
  have w912682 : x = ∑ q ∈ S, (e q : 𝓞 L) * X q := by
    simp only [hx, hB, hΦ, hX, map_sum, map_mul, MvPolynomial.aeval_C, Finset.sum_mul,
      Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun f _ => ?_
    simp [mul_assoc]
  have hxw : ∀ q ∈ S, ∀ w : HeightOneSpectrum (𝓞 L), ((q : ℕ) : 𝓞 L) ∈ w.asIdeal →
      x ∉ w.asIdeal := by
    intro q hq w hw w940419
    apply w769486 q hq w hw
    have hsplit : x = X q + ((e q - 1 : ℤ) : 𝓞 L) * X q +
        ∑ p ∈ S.erase q, (e p : 𝓞 L) * X p := by
      rw [w912682, ← Finset.add_sum_erase S _ hq]
      push_cast
      ring
    have w316973 : ∀ z : ℤ, ((q : ℕ) : ℤ) ∣ z → (z : 𝓞 L) ∈ w.asIdeal := by
      rintro z ⟨t, rfl⟩
      push_cast
      exact w.asIdeal.mul_mem_right _ hw
    have h1 : ((e q - 1 : ℤ) : 𝓞 L) * X q ∈ w.asIdeal :=
      w.asIdeal.mul_mem_right _ (w316973 _ (he1 q hq))
    have h2 : ∑ p ∈ S.erase q, (e p : 𝓞 L) * X p ∈ w.asIdeal :=
      w.asIdeal.sum_mem fun p hp => w.asIdeal.mul_mem_right _
        (w316973 _ (he0 p (Finset.mem_of_mem_erase hp) q hq (Finset.ne_of_mem_erase hp).symm))
    have h3 : X q = x - ((e q - 1 : ℤ) : 𝓞 L) * X q - ∑ p ∈ S.erase q, (e p : 𝓞 L) * X p := by
      rw [hsplit]
      ring
    change X q ∈ w.asIdeal
    rw [h3]
    exact w.asIdeal.sub_mem (w.asIdeal.sub_mem w940419 h1) h2
  obtain ⟨q₀, hq₀⟩ := hS
  obtain ⟨w₀, hw₀⟩ := w154426 L q₀ q₀.prop
  have hx0 : x ≠ 0 := fun h => hxw q₀ hq₀ w₀ hw₀ (h ▸ w₀.asIdeal.zero_mem)
  set w229205 : L := algebraMap (𝓞 L) L x with hxL
  have w908370 : w229205 ≠ 0 := by
    rw [hxL, ← map_zero (algebraMap (𝓞 L) L)]
    exact (FaithfulSMul.algebraMap_injective (𝓞 L) L).ne hx0
  refine ⟨fun f => algebraMap (𝓞 L) L (B f) / w229205, ?_, ?_, fun f => ?_⟩
  · have hsum : ∑ f, algebraMap (𝓞 L) L (B f) / w229205 * ω f ^ g = w229205 / w229205 := by
      rw [hxL, hx, map_sum, Finset.sum_div]
      refine Finset.sum_congr rfl fun f _ => ?_
      rw [map_mul, map_pow, w673705]
      ring
    rw [hsum, div_self w908370]
  · intro f q hq w hw
    have w573381 : w.valuation L w229205 = 1 :=
      (HeightOneSpectrum.valuation_eq_one_iff_notMem (v := w) (K := L)).mpr (hxw q hq w hw)
    rw [map_div₀, w573381, div_one]
    exact w.valuation_le_one _
  set w682678 : ℝ := ∏ p ∈ S, ((p : ℕ) : ℝ) with w895930
  set sq : ℝ := ∑ p ∈ S, Real.log ((p : ℕ) : ℝ) with hsq
  have hp1 : ∀ p : Nat.Primes, (1 : ℝ) ≤ ((p : ℕ) : ℝ) := fun p => by
    exact_mod_cast p.prop.one_lt.le
  have w900948 : w682678 = ((∏ p ∈ S, (p : ℕ) : ℕ) : ℝ) := by
    rw [w895930]
    push_cast
    rfl
  have w287166 : 2 ^ S.card ≤ ∏ p ∈ S, (p : ℕ) :=
    Finset.pow_card_le_prod S _ 2 fun p _ => p.prop.two_le
  have w705706 : 1 ≤ w682678 := by
    rw [w900948]
    exact_mod_cast (Nat.one_le_two_pow).trans w287166
  have w979672 : Real.log w682678 = sq := by
    rw [w895930, Real.log_prod]
    exact fun p _ => by linarith [hp1 p]
  have w494859 : 0 ≤ sq := Finset.sum_nonneg fun p _ => Real.log_nonneg (hp1 p)
  have w795580 : ∀ f, (Φ f).totalDegree ≤ D₀ := fun f => by
    refine (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun q hq => ?_)
    refine (MvPolynomial.totalDegree_mul _ _).trans ?_
    rw [MvPolynomial.totalDegree_C, zero_add]
    exact w860004 q hq f
  have hcoeff : ∀ f m, |(((Φ f).coeff m : ℤ) : ℝ)| ≤ w682678 * w682678 * c := fun f m => by
    have w672386 : (Φ f).coeff m = ∑ q ∈ S, e q * (w174210 q f).coeff m := by
      simp only [hΦ, MvPolynomial.coeff_sum, MvPolynomial.coeff_C_mul]
    rw [w672386]
    push_cast
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have w220495 : ∀ q ∈ S, |(e q : ℝ) * ((w174210 q f).coeff m : ℝ)| ≤ w682678 * c := fun q hq => by
      rw [abs_mul]
      have he : |(e q : ℝ)| ≤ w682678 := by
        rw [abs_of_nonneg (by exact_mod_cast (w768638 q hq).1), w895930]
        exact_mod_cast (w768638 q hq).2
      exact mul_le_mul he (w140745 q hq f m) (abs_nonneg _) (by linarith)
    refine (Finset.sum_le_sum w220495).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul]
    have hcard : (S.card : ℝ) ≤ w682678 := by
      rw [w900948]
      exact_mod_cast (Nat.lt_two_pow_self).le.trans w287166
    have : 0 ≤ w682678 * c := by positivity
    nlinarith
  have w009678 : 1 ≤ w682678 * w682678 * c := by
    have : 1 ≤ w682678 * w682678 := one_le_mul_of_one_le_of_one_le w705706 w705706
    nlinarith
  set R : ℝ := a * (n * (k * Real.log (D₀ + 1) + Real.log (w682678 * w682678 * c)) + D₀ * T) with hR
  have w081617 : ∀ f, logHeight₁ (algebraMap (𝓞 L) L (B f)) ≤ R := fun f => by
    have w000881 : algebraMap (𝓞 L) L (B f) = aeval ω (Φ f) := by
      rw [hB, ← MvPolynomial.aeval_algebraMap_apply]
      rfl
    rw [w000881]
    exact w240756 ω (Φ f) D₀ (w682678 * w682678 * c) (w795580 f) (hcoeff f) w009678
  have hxh : logHeight₁ w229205 ≤ n * Real.log k + (k * R + g * T) := by
    have hxs : w229205 = ∑ f, algebraMap (𝓞 L) L (B f) * ω f ^ g := by
      rw [hxL, hx, map_sum]
      refine Finset.sum_congr rfl fun f _ => ?_
      rw [map_mul, map_pow, w673705]
    rw [hxs]
    refine (logHeight₁_sum_le _ _).trans ?_
    rw [totalWeight_eq_finrank, Finset.card_univ, ← hk, ← hn]
    gcongr
    refine (Finset.sum_le_sum fun f _ => (logHeight₁_mul_le _ _).trans
      (add_le_add (w081617 f) (logHeight₁_pow (ω f) g).le)).trans ?_
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, ← hk, nsmul_eq_mul,
      ← Finset.mul_sum]
  have w318764 : logHeight₁ (algebraMap (𝓞 L) L (B f) / w229205) ≤
      R + (n * Real.log k + (k * R + g * T)) := by
    rw [div_eq_mul_inv]
    refine (logHeight₁_mul_le _ _).trans ?_
    rw [logHeight₁_inv]
    exact add_le_add (w081617 f) hxh
  refine w318764.trans ?_
  rw [hR, Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity)
    (by positivity), w979672]
  have w654061 : 0 ≤ n * sq := mul_nonneg w143865 w494859
  calc _ = ((k + 1) * a * β + Real.log k) * n + (2 * (k + 1) * a) * (n * sq) +
        ((k + 1) * a * D₀ + g) * T := by rw [hβ]; ring
    _ ≤ w016332 * n + w016332 * (n * sq) + w016332 * T := by
        gcongr
    _ ≤ w016332 * (T + Real.log |(discr L : ℝ)| + n * (sq + 1)) := by
        have := mul_nonneg w819175 hδ
        have : w016332 * (T + Real.log |(discr L : ℝ)| + n * (sq + 1)) =
            w016332 * n + w016332 * (n * sq) + w016332 * T + w016332 * Real.log |(discr L : ℝ)| := by ring
        linarith

theorem w766584 : w253405 :=
  ⟨w382128, w397589, w843105⟩

end w439130.w611278
