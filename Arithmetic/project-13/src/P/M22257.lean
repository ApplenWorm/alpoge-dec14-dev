import P.M97681
import P.M77753

namespace w439130.w906888
open NumberField Module MvPolynomial

private theorem w585188 (hA : w070592) {r k : ℕ} {ℓ B : ℝ} {ι : Type}
    (u : Finset ι) (f : ι → MvPolynomial (Fin r) ℤ) (hf : ∀ j ∈ u, w465618 ℓ k (f j) B) :
    w465618 ℓ k (∑ j ∈ u, f j) (u.card * B) := by
  classical
  induction u using Finset.induction_on with
  | empty => simpa using (hA r k k ℓ 0 0).1
  | insert a u ha ih =>
    rw [Finset.sum_insert ha, Finset.card_insert_of_notMem ha, Nat.cast_succ, add_mul, one_mul,
      add_comm ((u.card : ℝ) * B) B]
    exact (hA r k k ℓ B (u.card * B)).2.2.1 _ _ (hf a (Finset.mem_insert_self a u))
      (ih fun j hj => hf j (Finset.mem_insert_of_mem hj))

private theorem w428692 {F : Type} [Field F] [NumberField F] {r : ℕ} {s : Fin r → 𝓞 F}
    {ℓ Λ : ℝ} (hP : v381033 s ℓ Λ) (hr : 0 < r) :
    8 * (finrank ℚ F : ℝ) ^ 2 ≤ Real.exp Λ ∧ w423536 F ≤ Real.exp Λ ∧
      w423536 F * Real.exp (w836812 F) ≤ Real.exp Λ ∧ Real.exp ℓ ≤ Real.exp Λ ∧
      Real.exp r ≤ Real.exp Λ := by
  obtain ⟨w122429, w302672, hsize⟩ := hP.size
  have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have w110546 : (1 : ℝ) ≤ finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have hD : (1 : ℝ) ≤ |(discr F : ℝ)| := by
    rw [← Int.cast_abs]
    exact_mod_cast Int.one_le_abs (discr_ne_zero F)
  have hL : 0 ≤ w836812 F := div_nonneg (Real.log_nonneg hD) (Nat.cast_nonneg _)
  have w842380 : 1 ≤ Real.exp (w836812 F) := Real.one_le_exp hL
  have hS : 1 ≤ w423536 F := Real.one_le_exp (by positivity)
  have w270717 : 2 ≤ Real.exp r := by linarith [Real.add_one_le_exp (r : ℝ)]
  have w469865 : 1 ≤ (finrank ℚ F : ℝ) ^ 2 := one_le_pow₀ w110546
  have hc : 0 < 3 * (2 * (finrank ℚ F : ℝ) ^ 2 * Real.exp (w836812 F)) := by positivity
  have w137697 : 3 * (2 * (finrank ℚ F : ℝ) ^ 2 * Real.exp (w836812 F)) *
      Real.exp (w836812 F) * w423536 F * Real.exp r ≤ Real.exp Λ := by
    have h := Real.exp_le_exp.2 hsize
    rwa [Real.exp_add, Real.exp_add, w740804, Real.exp_add, w640820, Real.exp_log hc,
      Real.exp_log (by linarith)] at h
  have hde : 1 ≤ (finrank ℚ F : ℝ) ^ 2 * Real.exp (w836812 F) :=
    one_le_mul_of_one_le_of_one_le w469865 w842380
  have w147088 : 1 ≤ Real.exp (w836812 F) * w423536 F := one_le_mul_of_one_le_of_one_le w842380 hS
  have w862524 : w423536 F * Real.exp (w836812 F) ≤ Real.exp Λ := by
    calc w423536 F * Real.exp (w836812 F)
        ≤ (6 * ((finrank ℚ F : ℝ) ^ 2 * Real.exp (w836812 F)) * Real.exp r) *
          (w423536 F * Real.exp (w836812 F)) :=
          le_mul_of_one_le_left (by positivity) (by nlinarith)
      _ = _ := by ring
      _ ≤ _ := w137697
  refine ⟨?_, ?_, w862524, Real.exp_le_exp.2 (by nlinarith), ?_⟩
  · calc 8 * (finrank ℚ F : ℝ) ^ 2
        ≤ (6 * (Real.exp (w836812 F) * (Real.exp (w836812 F) * w423536 F)) *
          Real.exp r) * (finrank ℚ F : ℝ) ^ 2 := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          have h1 : 1 ≤ Real.exp (w836812 F) * (Real.exp (w836812 F) * w423536 F) :=
            one_le_mul_of_one_le_of_one_le w842380 w147088
          nlinarith
      _ = _ := by ring
      _ ≤ _ := w137697
  · nlinarith
  · calc Real.exp r
        ≤ (6 * ((finrank ℚ F : ℝ) ^ 2 * Real.exp (w836812 F)) *
          (Real.exp (w836812 F) * w423536 F)) * Real.exp r :=
          le_mul_of_one_le_left (by positivity) (by nlinarith)
      _ = _ := by ring
      _ ≤ _ := w137697

theorem w627119 : w168130 := by
  intro hT w513829 hA hN hV F _ _ r s ℓ Λ δ hP hδ w649866 i
  obtain ⟨ω, hω⟩ := w749658 F
  obtain ⟨ω', -, hsum, hmul, w239820, hdiff⟩ := hT F ω hω
  choose z hz using hdiff δ hδ
  obtain ⟨w794527, w695223, w862524, w772402, w939143⟩ := w428692 hP i.pos
  have w110546 : (1 : ℝ) ≤ finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have lift : ∀ x : 𝓞 F, ∃ P : MvPolynomial (Fin r) ℤ,
      w465618 ℓ 1 P (8 * (finrank ℚ F : ℝ) ^ 2 * house (x : F) + Real.exp (2 * Λ)) ∧
        aeval s P = x := by
    intro x
    obtain ⟨c, hc, hw⟩ := hV F r s ℓ Λ hP x
    obtain ⟨P, hP1, hP2⟩ := (hN F r 1 1 1 s ℓ _ 0 hP.w671160).2.2 c hw
    exact ⟨P, hP1, hP2.trans hc⟩
  choose Ω w976298 w288727 using fun j => lift (ω j)
  choose w061356 w917961 w187510 using fun j => lift (z j)
  have h1 : ∀ j, s i * aeval s (Ω j) =
      ∑ k, ((ω.repr (s i * ω j) k : ℤ) : 𝓞 F) * aeval s (Ω k) := by
    intro j
    simp only [w288727]
    conv_lhs => rw [← ω.sum_repr (s i * ω j)]
    simp only [zsmul_eq_mul]
  have h2 : ∀ k, s i * aeval s (w061356 k) =
      ∑ j, ((ω.repr (s i * ω j) k : ℤ) : 𝓞 F) * aeval s (w061356 j) := by
    intro k
    simp only [w187510]
    apply RingOfIntegers.ext
    simp only [RingOfIntegers.coe_eq_algebraMap, map_mul, map_sum, map_intCast] at hz hmul ⊢
    rw [hz k, mul_left_comm, hmul (s i) k, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hz j]
    ring
  have h3 : ∑ j, aeval s (Ω j) * aeval s (w061356 j) = δ := by
    simp only [w288727, w187510]
    apply RingOfIntegers.ext
    push_cast
    simp_rw [hz]
    calc ∑ j, ((ω j : 𝓞 F) : F) * ((δ : F) * ω' j)
        = (δ : F) * ∑ j, ((ω j : 𝓞 F) : F) * ω' j := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun j _ => by ring
      _ = δ := by rw [hsum, mul_one]
  refine ⟨_, w513829 F r _ s i (fun j k => ω.repr (s i * ω j) k) Ω w061356 δ h1 h2 h3, ?_⟩
  set E := Real.exp Λ with hE
  have w957510 : 8 ≤ E := by nlinarith
  have w400209 : 1 ≤ E := by linarith
  have w177687 : (finrank ℚ F : ℝ) ≤ E := by nlinarith
  have w238992 : Real.exp (2 * Λ) = E ^ 2 := by
    rw [hE, ← Real.exp_nat_mul]
    norm_num
  have w348608 : ∀ k : ℕ, Real.exp (k * r) ≤ E ^ k := fun k => by
    rw [Real.exp_nat_mul]
    exact pow_le_pow_left₀ (Real.exp_pos _).le w939143 k
  have w424931 : ∀ (c : ℝ) (n : ℕ), c ≤ E → c * E ^ n ≤ E ^ (n + 1) := fun c n h => by
    rw [pow_succ']
    exact mul_le_mul_of_nonneg_right h (by positivity)
  have mono : ∀ (k k' : ℕ) (B B' : ℝ) (P : MvPolynomial (Fin r) ℤ), k ≤ k' → B ≤ B' →
      w465618 ℓ k P B → w465618 ℓ k' P B' :=
    fun k k' B B' P hk hB h => (hA r k k' ℓ B B').2.2.2.2 P hk hB h
  have w252653 : ∀ j, house ((ω j : 𝓞 F) : F) ≤ E := fun j => (hω.w671160 j).trans w862524
  have w355847 : ∀ j, house ((z j : 𝓞 F) : F) ≤ 2 * E ^ 2 := by
    intro j
    rw [hz j]
    calc house ((δ : F) * ω' j) ≤ house (δ : F) * house (ω' j) := house_mul_le _ _
      _ ≤ E * (2 * E) :=
          mul_le_mul w649866 (by linarith [w239820 j]) (house_nonneg _) (Real.exp_pos _).le
      _ = 2 * E ^ 2 := by ring
  have ht : ∀ j k, |((ω.repr (s i * ω j) k : ℤ) : ℝ)| ≤ E ^ 3 := by
    intro j k
    have hh : house (((s i * ω j : 𝓞 F)) : F) ≤ E * E := by
      calc house (((s i * ω j : 𝓞 F)) : F)
          = house (((s i : 𝓞 F) : F) * ((ω j : 𝓞 F) : F)) := by norm_cast
        _ ≤ house ((s i : 𝓞 F) : F) * house ((ω j : 𝓞 F) : F) := house_mul_le _ _
        _ ≤ E * E := mul_le_mul ((hP.w671160 i).trans w772402) (w252653 j) (house_nonneg _)
            (Real.exp_pos _).le
    calc _ ≤ w423536 F * house (((s i * ω j : 𝓞 F)) : F) := hω.w721637 _ k
      _ ≤ E * (E * E) := mul_le_mul w695223 hh (house_nonneg _) (Real.exp_pos _).le
      _ = E ^ 3 := by ring
  have w621633 : ∀ j, w465618 ℓ 1 (Ω j) (E ^ 3) := fun j => mono 1 1 _ _ _ le_rfl (by
      rw [w238992]
      have := mul_le_mul w794527 (w252653 j) (house_nonneg _) (by positivity)
      have : 2 * E ^ 2 ≤ E ^ 3 := w424931 2 2 (by linarith)
      linarith) (w976298 j)
  have w229907 : ∀ j, w465618 ℓ 1 (w061356 j) (E ^ 4) := fun j => mono 1 1 _ _ _ le_rfl (by
      rw [w238992]
      have := mul_le_mul w794527 (w355847 j) (house_nonneg _) (by positivity)
      have : 3 * E ^ 3 ≤ E ^ 4 := w424931 3 3 (by linarith)
      have : E ^ 2 ≤ E ^ 3 := pow_le_pow_right₀ w400209 (by norm_num)
      linarith) (w917961 j)
  have hX : w465618 ℓ 1 (X i : MvPolynomial (Fin r) ℤ) E :=
    mono 1 1 _ _ _ le_rfl w772402 ((hA r 1 1 ℓ 0 0).2.1 i)
  have w574537 : ∀ j, w465618 ℓ 2 (X i * Ω j) (E ^ 5) := fun j =>
    mono _ 2 _ _ _ le_rfl (by
      have := mul_le_mul_of_nonneg_right (w348608 1) (by positivity : (0 : ℝ) ≤ E * E ^ 3)
      linarith) ((hN F r 1 1 1 s ℓ E (E ^ 3) hP.w671160).2.1 _ _ hX (w621633 j))
  have w060101 : ∀ j, w465618 ℓ 2 (∑ k, C (ω.repr (s i * ω j) k) * Ω k) (E ^ 7) := fun j =>
    mono 2 2 _ _ _ le_rfl (by
      rw [Finset.card_univ, Fintype.card_fin]
      exact w424931 _ 6 w177687) (w585188 hA Finset.univ _ fun k _ =>
        mono 1 2 _ _ _ (by norm_num) (by
          have := mul_le_mul_of_nonneg_right (ht j k) (by positivity : (0 : ℝ) ≤ E ^ 3)
          linarith) ((hA r 1 1 ℓ (E ^ 3) 0).2.2.2.1 (Ω k) _ (w621633 k)))
  have hκ : ∀ j, w465618 ℓ 2 (X i * Ω j - ∑ k, C (ω.repr (s i * ω j) k) * Ω k) (E ^ 8) := by
    intro j
    have hneg := (hA r 2 2 ℓ (E ^ 7) 0).2.2.2.1 _ (-1) (w060101 j)
    have w081924 := (hA r 2 2 ℓ (E ^ 5) _).2.2.1 _ _ (w574537 j) hneg
    rw [map_neg, map_one, neg_one_mul, ← sub_eq_add_neg] at w081924
    refine mono 2 2 _ _ _ le_rfl ?_ w081924
    have : 2 * E ^ 7 ≤ E ^ 8 := w424931 2 7 (by linarith)
    have : E ^ 5 ≤ E ^ 7 := pow_le_pow_right₀ w400209 (by norm_num)
    norm_num
    linarith
  have w709706 : ∀ j, w465618 ℓ 3 ((X i * Ω j - ∑ k, C (ω.repr (s i * ω j) k) * Ω k) * w061356 j)
      (E ^ 14) := fun j =>
    mono _ 3 _ _ _ le_rfl (by
      have := mul_le_mul_of_nonneg_right (w348608 2) (by positivity : (0 : ℝ) ≤ E ^ 8 * E ^ 4)
      linarith) ((hN F r 2 1 1 s ℓ (E ^ 8) (E ^ 4) hP.w671160).2.1 _ _ (hκ j) (w229907 j))
  refine mono 3 4 _ _ _ (by norm_num) ?_ (w585188 hA Finset.univ _ fun j _ => w709706 j)
  rw [Finset.card_univ, Fintype.card_fin,
    show (40 : ℝ) * Λ = ((40 : ℕ) : ℝ) * Λ by norm_num, Real.exp_nat_mul]
  exact (w424931 _ 14 w177687).trans (pow_le_pow_right₀ w400209 (by norm_num))

end w439130.w906888

noncomputable section
namespace w439130.w906888
open NumberField MvPolynomial

private theorem w161012 {σ R : Type*} [CommRing R] {μ : σ →₀ ℕ}
    (hμ : μ.degree = 1) (p q : MvPolynomial σ R) :
    (p * q).coeff μ = p.coeff 0 * q.coeff μ + p.coeff μ * q.coeff 0 := by
  classical
  have h0 : μ ≠ 0 := by rintro rfl; simp at hμ
  have hanti : Finset.HasAntidiagonal.antidiagonal μ = {(0, μ), (μ, 0)} := by
    ext ⟨a, b⟩
    simp only [Finset.HasAntidiagonal.mem_antidiagonal, Finset.mem_insert, Finset.mem_singleton,
      Prod.mk.injEq]
    constructor
    · rintro rfl
      rw [map_add] at hμ
      rcases (by omega : a.degree = 0 ∨ b.degree = 0) with h | h
      · rw [Finsupp.degree_eq_zero_iff] at h; subst h; simp
      · rw [Finsupp.degree_eq_zero_iff] at h; subst h; simp
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> simp
  rw [coeff_mul, hanti, Finset.sum_pair (by simp [Ne.symm h0])]

private theorem w831944 {σ R : Type*} [CommRing R] (s : σ → R)
    (P : MvPolynomial σ ℤ) : constantCoeff (aeval (fun i => C (s i) + X i) P) = aeval s P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp]

theorem w290285 : w223650 := by
  intro F _ _ r n s i t ω L δ hω hL hδ μ hμ
  have w404670 : ∀ P : MvPolynomial (Fin r) ℤ, (w576920 s P).coeff 0 = aeval s P := fun P => by
    exact w831944 s P
  have w336326 : ∀ j, aeval s (X i * ω j - ∑ k, C (t j k) * ω k) = 0 := fun j => by
    simp [hω j]
  have hsum : w576920 s (∑ j, (X i * ω j - ∑ k, C (t j k) * ω k) * L j) =
      ∑ j, w576920 s (X i * ω j - ∑ k, C (t j k) * ω k) * w576920 s (L j) := by
    simp only [w576920, map_sum, map_mul]
  rw [hsum]
  rcases (by omega : μ.degree = 0 ∨ μ.degree = 1) with h | h
  · rw [Finsupp.degree_eq_zero_iff] at h
    subst h
    simp only [← constantCoeff_eq, map_sum, map_mul, constantCoeff_X, mul_zero]
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [constantCoeff_eq, w404670, w336326, zero_mul]
  · simp only [coeff_sum, w161012 h, w404670, w336326, zero_mul, zero_add]
    have hμ0 : (0 : Fin r →₀ ℕ) ≠ μ := by rintro rfl; simp at h
    have w745081 : ∀ j, (w576920 s (X i * ω j - ∑ k, C (t j k) * ω k)).coeff μ =
        (if Finsupp.single i 1 = μ then aeval s (ω j) else 0) +
          s i * (w576920 s (ω j)).coeff μ - ∑ k, (t j k : 𝓞 F) * (w576920 s (ω k)).coeff μ := by
      intro j
      have e : w576920 s (X i * ω j - ∑ k, C (t j k) * ω k) =
          (C (s i) + X i) * w576920 s (ω j) - ∑ k, C (t j k : 𝓞 F) * w576920 s (ω k) := by
        simp [w576920]
      rw [e, coeff_sub, w161012 h, coeff_sum]
      simp only [coeff_C_mul]
      simp [coeff_C, coeff_X, hμ0, w404670]
      ring
    have hr : (C δ : MvPolynomial (Fin r) (𝓞 F)).coeff 0 *
          (X i : MvPolynomial (Fin r) (𝓞 F)).coeff μ +
        (C δ : MvPolynomial (Fin r) (𝓞 F)).coeff μ *
          (X i : MvPolynomial (Fin r) (𝓞 F)).coeff 0 =
        if Finsupp.single i 1 = μ then δ else 0 := by
      simp [coeff_C, coeff_X, hμ0]
    have key : ∑ j, (s i * (w576920 s (ω j)).coeff μ -
        ∑ k, (t j k : 𝓞 F) * (w576920 s (ω k)).coeff μ) * aeval s (L j) = 0 := by
      have e : ∀ j, (s i * (w576920 s (ω j)).coeff μ -
          ∑ k, (t j k : 𝓞 F) * (w576920 s (ω k)).coeff μ) * aeval s (L j) =
          (∑ k, (t k j : 𝓞 F) * aeval s (L k)) * (w576920 s (ω j)).coeff μ -
            ∑ k, (t j k : 𝓞 F) * (w576920 s (ω k)).coeff μ * aeval s (L j) := by
        intro j
        rw [← hL j]
        simp only [sub_mul, Finset.sum_mul]
        ring
      rw [Finset.sum_congr rfl fun j _ => e j, Finset.sum_sub_distrib, sub_eq_zero]
      simp_rw [Finset.sum_mul]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by ring
    have hsplit : ∀ j, ((if Finsupp.single i 1 = μ then aeval s (ω j) else 0) +
        s i * (w576920 s (ω j)).coeff μ - ∑ k, (t j k : 𝓞 F) * (w576920 s (ω k)).coeff μ) *
          aeval s (L j) = (if Finsupp.single i 1 = μ then aeval s (ω j) else 0) * aeval s (L j) +
        (s i * (w576920 s (ω j)).coeff μ -
          ∑ k, (t j k : 𝓞 F) * (w576920 s (ω k)).coeff μ) * aeval s (L j) := fun j => by ring
    rw [Finset.sum_congr rfl fun j _ => by rw [w745081 j, hsplit j], Finset.sum_add_distrib, key,
      add_zero, hr]
    by_cases hi : Finsupp.single i 1 = μ <;> simp [hi, hδ]

theorem w253439 : w223650 := w290285

end w439130.w906888

end

noncomputable section
namespace w439130.w906888
open MvPolynomial

private lemma w512145 {r : ℕ} (ℓ : ℝ) (k : ℕ) :
    w465618 ℓ k (0 : MvPolynomial (Fin r) ℤ) 0 := by
  refine ⟨fun i => by simp [degreeOf_zero], fun μ => by simp⟩

private lemma w647351 {r : ℕ} (ℓ : ℝ) (i : Fin r) :
    w465618 ℓ 1 (X i : MvPolynomial (Fin r) ℤ) (Real.exp ℓ) := by
  classical
  refine ⟨fun j => ?_, fun μ => ?_⟩
  · rw [degreeOf_X]
    split_ifs <;> simp
  · rw [coeff_X]
    split_ifs with h
    · subst h
      simp [Finsupp.degree_single]
    · simpa using (Real.exp_pos ℓ).le

private lemma w963000 {r : ℕ} {ℓ B B' : ℝ} {k : ℕ} {P Q : MvPolynomial (Fin r) ℤ}
    (hP : w465618 ℓ k P B) (hQ : w465618 ℓ k Q B') : w465618 ℓ k (P + Q) (B + B') := by
  refine ⟨fun i => (degreeOf_add_le i P Q).trans (max_le (hP.1 i) (hQ.1 i)), fun μ => ?_⟩
  have hw : 0 ≤ Real.exp (ℓ * μ.degree) := (Real.exp_pos _).le
  calc |((P + Q).coeff μ : ℝ)| * Real.exp (ℓ * μ.degree)
      ≤ (|(P.coeff μ : ℝ)| + |(Q.coeff μ : ℝ)|) * Real.exp (ℓ * μ.degree) := by
        rw [show ((P + Q).coeff μ : ℝ) = P.coeff μ + Q.coeff μ by simp]
        exact mul_le_mul_of_nonneg_right (abs_add_le _ _) hw
    _ = |(P.coeff μ : ℝ)| * Real.exp (ℓ * μ.degree) +
          |(Q.coeff μ : ℝ)| * Real.exp (ℓ * μ.degree) := add_mul _ _ _
    _ ≤ B + B' := add_le_add (hP.2 μ) (hQ.2 μ)

private lemma w823276 {r : ℕ} {ℓ B : ℝ} {k : ℕ} {P : MvPolynomial (Fin r) ℤ} (n : ℤ)
    (hP : w465618 ℓ k P B) : w465618 ℓ k (C n * P) (|(n : ℝ)| * B) := by
  refine ⟨fun i => (degreeOf_C_mul_le P i n).trans (hP.1 i), fun μ => ?_⟩
  rw [coeff_C_mul, Int.cast_mul, abs_mul, mul_assoc]
  exact mul_le_mul_of_nonneg_left (hP.2 μ) (abs_nonneg _)

private lemma w008806 {r : ℕ} {ℓ B B' : ℝ} {k k' : ℕ} {P : MvPolynomial (Fin r) ℤ}
    (hk : k ≤ k') (hB : B ≤ B') (hP : w465618 ℓ k P B) : w465618 ℓ k' P B' :=
  ⟨fun i => (hP.1 i).trans hk, fun μ => (hP.2 μ).trans hB⟩

theorem w844701 : w070592 := fun _ _ _ ℓ _ _ =>
  ⟨w512145 ℓ _, w647351 ℓ, fun _ _ hP hQ => w963000 hP hQ,
    fun _ n hP => w823276 n hP, fun _ hk hB hP => w008806 hk hB hP⟩

theorem w782330 : w070592 := w844701

end w439130.w906888

end

namespace w439130.w906888
open Polynomial

private theorem w447537 {A : Type} [CommRing A] [IsJacobsonRing A] {n : ℕ}
    (h : ∀ M : Ideal A, M.IsMaximal → ∃ g : Fin (n + 1) → A, Ideal.span (Set.range g) = M)
    (N : Ideal A[X]) (hN : N.IsMaximal) :
    ∃ g : Fin (n + 2) → A[X], Ideal.span (Set.range g) = N := by
  have hM : (N.comap (C : A →+* A[X])).IsMaximal :=
    _root_.Polynomial.isMaximal_comap_C_of_isJacobsonRing N
  obtain ⟨g, hg⟩ := h _ hM
  let _ : Field (A ⧸ N.comap (C : A →+* A[X])) := Ideal.Quotient.field _
  let φ : A[X] →+* (A ⧸ N.comap (C : A →+* A[X]))[X] := mapRingHom (Ideal.Quotient.mk _)
  have hφ : Function.Surjective φ := map_surjective _ Ideal.Quotient.mk_surjective
  obtain ⟨q, hq⟩ := (IsPrincipalIdealRing.principal (N.map φ)).principal
  obtain ⟨f, rfl⟩ := hφ q
  have w441061 : RingHom.ker φ ≤ Ideal.span (Set.range (C ∘ g)) := by
    intro x hx
    rw [Set.range_comp, ← Ideal.map_span, hg]
    refine Ideal.mem_map_C_iff.2 fun k => ?_
    rw [RingHom.mem_ker] at hx
    have hk := congrArg (fun y => Polynomial.coeff y k) hx
    simpa [φ, Ideal.Quotient.eq_zero_iff_mem] using hk
  have w226095 : Ideal.span (Set.range (C ∘ g)) ≤ N := by
    rw [Ideal.span_le]
    rintro _ ⟨i, rfl⟩
    have hi : g i ∈ N.comap (C : A →+* A[X]) := hg ▸ Ideal.subset_span ⟨i, rfl⟩
    exact hi
  have hfN : f ∈ N := by
    have hf : φ f ∈ N.map φ := by rw [hq]; exact Submodule.mem_span_singleton_self _
    rw [← Ideal.mem_comap, Ideal.comap_map_of_surjective _ hφ] at hf
    obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.1 hf
    exact N.add_mem hy (w226095 (w441061 hz))
  refine ⟨Fin.cons f (C ∘ g), ?_⟩
  rw [Fin.range_cons, Ideal.span_insert]
  apply le_antisymm
  · refine sup_le ?_ w226095
    rw [Ideal.span_le, Set.singleton_subset_iff]
    exact hfN
  · intro x hx
    have w827762 : φ x ∈ N.map φ := Ideal.mem_map_of_mem φ hx
    rw [hq] at w827762
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 w827762
    obtain ⟨c', rfl⟩ := hφ c
    have hdiff : x - c' * f ∈ RingHom.ker φ := by
      rw [RingHom.mem_ker, map_sub, map_mul, ← smul_eq_mul, hc, sub_self]
    rw [show x = c' * f + (x - c' * f) by ring]
    exact Submodule.add_mem_sup (Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self f))
      (w441061 hdiff)

private theorem w386378 : IsJacobsonRing ℤ := by
  refine isJacobsonRing_iff_prime_eq.2 fun P hP => ?_
  by_cases h : P = ⊥
  · subst h
    refine le_antisymm (fun x hx => ?_) bot_le
    have hu := Ideal.mem_jacobson_bot.1 hx x
    rw [Ideal.mem_bot]
    rcases Int.isUnit_iff.1 hu with h1 | h1 <;> nlinarith
  · have : P.IsMaximal := _root_.IsPrime.to_maximal_ideal h
    exact Ideal.jacobson_eq_self_of_isMaximal

private theorem w392718 (r : ℕ) (M : Ideal (MvPolynomial (Fin r) ℤ))
    (hM : M.IsMaximal) :
    ∃ g : Fin (r + 1) → MvPolynomial (Fin r) ℤ, Ideal.span (Set.range g) = M := by
  induction r with
  | zero =>
    have : IsPrincipalIdealRing (MvPolynomial (Fin 0) ℤ) :=
      IsPrincipalIdealRing.of_surjective (MvPolynomial.C : ℤ →+* MvPolynomial (Fin 0) ℤ)
        (MvPolynomial.C_surjective (Fin 0))
    obtain ⟨a, ha⟩ := (IsPrincipalIdealRing.principal M).principal
    exact ⟨fun _ => a, by rw [Set.range_const, ha]⟩
  | succ n ih =>
    have := w386378
    let e := (MvPolynomial.finSuccEquiv ℤ n).toRingEquiv
    have hN : (M.comap e.symm).IsMaximal := Ideal.comap_isMaximal_of_surjective _ e.symm.surjective
    obtain ⟨g, hg⟩ := w447537 ih _ hN
    refine ⟨fun i => e.symm (g i), ?_⟩
    rw [show Set.range (fun i => e.symm (g i)) = e.symm '' Set.range g from Set.range_comp _ _,
      ← Ideal.map_span, hg, Ideal.map_comap_of_surjective _ e.symm.surjective]

theorem w924042 : w196673 :=
  fun r M _ hM _ _ => w392718 r M hM

end w439130.w906888
