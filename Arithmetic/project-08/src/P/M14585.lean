module
public import P.M99718

@[expose] public section

noncomputable section
namespace w387988.Integral
open NumberField Height Module Polynomial w439130.V w351061 w387988.w897473

private lemma w552000 {F : Type} [Field F] [NumberField F] (x : F) : 0 ≤ ht x :=
  div_nonneg (zero_le_logHeight₁ x) (Nat.cast_nonneg _)

theorem w385828 (w580392 : w127424) (facts : w643253)
    (sum : ∀ d, w106776 {d} fun C L => L + C) (d c : ℕ) (hc : c ≠ 0) (A : ℝ) : ∃ L : ℕ,
    ∀ (K : Type) [Field K] [NumberField K] (a b : K) (G : Set K) (T : Set (K × K)) (H : ℝ), finrank ℚ K ≤ d →
      4 * a ^ 3 + 27 * b ^ 2 ≠ 0 → IntermediateField.adjoin ℚ G = ⊤ → 0 ≤ H → (∀ z ∈ G, ht z ≤ A * (1 + H)) →
      ht a + ht b ≤ A * (1 + H) → (∀ p ∈ T, p.2 ^ 2 = p.1 ^ 3 + a * p.1 + b ∧ H ≤ w557612 a b p.1 ∧
        ∀ w : FinitePlace K, w 6 = 1 → w (c : K) = 1 → w a ≤ 1 → w b ≤ 1 → w (4 * a ^ 3 + 27 * b ^ 2) = 1 → w p.1 ≤ 1) →
      T.encard ≤ L := by
  obtain ⟨w151962, w595930, w436837⟩ := w580392
  obtain ⟨hdisc, w292634, hinv⟩ := facts
  obtain ⟨cd, hcd⟩ := hdisc d
  choose w732326 w109975 using w292634 d
  set A' : ℝ := max A 0 with hA'
  set c' : ℝ := max cd 0 with hc'
  set hc0 : ℝ := ht ((c : ℕ) : ℚ) with w857114
  set η : ℝ := 1 / (2 * (1 + A' * (1 + c'))) with hη
  have w671926 : 0 ≤ A' := le_max_right _ _
  have w911698 : 0 ≤ c' := le_max_right _ _
  have w458178 : 0 < η := by positivity
  have w606940 : η * (A' * (1 + c')) ≤ 1 / 2 := by
    rw [hη, div_mul_eq_mul_div, one_mul, div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith [mul_nonneg w671926 (by linarith : (0 : ℝ) ≤ 1 + c')]
  have w966652 : ∀ ε > (0 : ℝ), ∀ d' : ℕ, ∃ (N : ℕ) (C : ℝ), ∀ (F : Type) [Field F] [NumberField F] (a b c : F)
      (T : Set (F × F)), finrank ℚ F = d' → c ≠ 0 → 4 * a ^ 3 + 27 * b ^ 2 ≠ 0 →
      (∀ p ∈ T, p.2 ^ 2 = p.1 ^ 3 + a * p.1 + b ∧ ∀ w : FinitePlace F, w 6 = 1 → w c = 1 → w a ≤ 1 → w b ≤ 1 →
        w (4 * a ^ 3 + 27 * b ^ 2) = 1 → w p.1 ≤ 1) → N < T.encard →
      ∃ p ∈ T, w557612 a b p.1 ≤ ε * (ht a + ht b + ht c + max 0 (Real.log |(discr F : ℝ)| + C)) + N := by
    intro ε hε d'
    obtain ⟨N, hN⟩ := sum d' ε hε
    obtain ⟨C, hC⟩ := hN d' rfl
    exact ⟨N, C, hC⟩
  choose N₁ C₁ hN₁ using w966652 η w458178
  choose N₂ C₂ hN₂ using w966652 1 one_pos
  set B : ℕ → ℝ := fun d' => 1 + 2 * (η * (hc0 + c' + |C₁ d'|) + N₁ d') with hB
  set B₂ : ℕ → ℝ := fun d' => A' * (1 + B d') + hc0 + c' * (1 + A' * (1 + B d')) + |C₂ d'| + N₂ d' with hB₂
  set B₃ : ℕ → ℝ := fun d' => w151962 * (1 + A' * (1 + B d') + B₂ d') with w028606
  refine ⟨∑ d' ∈ Finset.range (d + 1), (N₁ d' + (N₂ d' + w732326 (B₃ d') ^ 2)), ?_⟩
  intro K _ _ a b G T H hd hΔ hG hH w091380 hab hT
  set d' := finrank ℚ K with hd'
  set D : ℝ := Real.log |(discr K : ℝ)| with hD
  have hD0 : 0 ≤ D := by
    apply Real.log_nonneg
    rw [← Int.cast_abs]
    exact_mod_cast Int.one_le_abs (discr_ne_zero K)
  have w982931 : ht (c : K) = hc0 := by
    rw [w857114, ← hinv ℚ K (algebraMap ℚ K) ((c : ℕ) : ℚ), map_natCast]
  have w284725 : (c : K) ≠ 0 := Nat.cast_ne_zero.mpr hc
  have hab' : ht a + ht b ≤ A' * (1 + H) :=
    hab.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by linarith))
  have w795290 : D ≤ c' * (1 + A' * (1 + H)) := by
    have hX : 0 ≤ A' * (1 + H) := by positivity
    refine (hcd K G (A' * (1 + H)) hd hG hX fun z hz => ?_).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (by linarith))
    exact (w091380 z hz).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by linarith))
  have hT' : ∀ p ∈ T, p.2 ^ 2 = p.1 ^ 3 + a * p.1 + b ∧ ∀ w : FinitePlace K, w 6 = 1 → w (c : K) = 1 → w a ≤ 1 →
      w b ≤ 1 → w (4 * a ^ 3 + 27 * b ^ 2) = 1 → w p.1 ≤ 1 := fun p hp => ⟨(hT p hp).1, (hT p hp).2.2⟩
  have hmem : d' ∈ Finset.range (d + 1) := Finset.mem_range.mpr (Nat.lt_succ_of_le hd)
  have hL : ((N₁ d' + (N₂ d' + w732326 (B₃ d') ^ 2) : ℕ) : ℕ∞) ≤
      ((∑ d' ∈ Finset.range (d + 1), (N₁ d' + (N₂ d' + w732326 (B₃ d') ^ 2)) : ℕ) : ℕ∞) :=
    Nat.cast_le.mpr (Finset.single_le_sum (f := fun d' => N₁ d' + (N₂ d' + w732326 (B₃ d') ^ 2))
      (fun _ _ => Nat.zero_le _) hmem)
  refine le_trans ?_ hL
  rcases le_or_gt T.encard (N₁ d') with h1 | h1
  · exact h1.trans (Nat.cast_le.mpr (Nat.le_add_right _ _))
  obtain ⟨p, hp, hwp⟩ := hN₁ d' K a b (c : K) T rfl w284725 hΔ hT' h1
  have w388882 : max 0 (D + C₁ d') ≤ D + |C₁ d'| := max_le (by positivity) (by linarith [le_abs_self (C₁ d')])
  have hsum : ht a + ht b + ht (c : K) + max 0 (D + C₁ d') ≤
      A' * (1 + c') * (1 + H) + (hc0 + c' + |C₁ d'|) := by
    have : A' * (1 + c') * (1 + H) = A' * (1 + H) + c' * (A' * (1 + H)) := by ring
    nlinarith
  have w252779 : H ≤ B d' := by
    have h2 := (hT p hp).2.1
    have h3 := mul_le_mul_of_nonneg_left hsum w458178.le
    have h4 : η * (A' * (1 + c') * (1 + H)) ≤ 1 / 2 * (1 + H) := by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right w606940 (by linarith)
    simp only [hB]
    nlinarith
  have w634891 : D ≤ c' * (1 + A' * (1 + B d')) := w795290.trans (by gcongr)
  have w669183 : ht a + ht b ≤ A' * (1 + B d') := hab'.trans (by gcongr)
  set T₂ : Set (K × K) := {p ∈ T | B₂ d' < w557612 a b p.1} with hT₂
  have w027738 : T₂.encard ≤ N₂ d' := by
    by_contra hlt
    replace hlt := not_le.mp hlt
    obtain ⟨q, hq, hwq⟩ := hN₂ d' K a b (c : K) T₂ rfl w284725 hΔ (fun q hq => hT' q hq.1) hlt
    have w188816 : max 0 (D + C₂ d') ≤ c' * (1 + A' * (1 + B d')) + |C₂ d'| :=
      max_le (by linarith [abs_nonneg (C₂ d')]) (by linarith [le_abs_self (C₂ d')])
    have := hq.2
    simp only [hB₂] at this
    rw [w982931] at hwq
    linarith
  set S : Set K := {x | ht x ≤ B₃ d'} with hS
  have hsub : T ⊆ T₂ ∪ S ×ˢ S := by
    intro q hq
    by_cases w619423 : B₂ d' < w557612 a b q.1
    · exact Or.inl ⟨hq, w619423⟩
    · replace w619423 := not_lt.mp w619423
      have w423175 := (w436837 K a b q.1 q.2 (hT q hq).1 hΔ).2.1
      have hle : ht q.1 + ht q.2 ≤ B₃ d' := w423175.trans (mul_le_mul_of_nonneg_left (by linarith) w595930)
      have w254759 := w552000 q.1
      have w574193 := w552000 q.2
      exact Or.inr ⟨show ht q.1 ≤ B₃ d' by linarith, show ht q.2 ≤ B₃ d' by linarith⟩
  have hSB : S.encard ≤ w732326 (B₃ d') := w109975 (B₃ d') K hd
  calc T.encard ≤ T₂.encard + (S ×ˢ S).encard := (Set.encard_mono hsub).trans (Set.encard_union_le _ _)
    _ ≤ N₂ d' + (w732326 (B₃ d') : ℕ∞) * w732326 (B₃ d') := by
      rw [Set.encard_prod]
      gcongr
    _ ≤ _ := by
      push_cast
      rw [sq]
      exact le_add_self

end w387988.Integral
