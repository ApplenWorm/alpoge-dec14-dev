import P.M87434
import P.M37283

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
