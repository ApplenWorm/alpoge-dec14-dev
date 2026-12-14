module

public import P.M11976

@[expose] public section

noncomputable section

open scoped BigOperators

namespace w920300.w953319

section Group

variable {G : Type*} [Group G] [Fintype G] [DecidableEq G]

theorem w327490 {p j : ℕ} {ξ : ℝ} (hp : p.Prime) (hj : 1 ≤ j)
    (h : (p : ℝ) ^ j ≤ ξ) : p ≤ ⌊ξ⌋₊ ∧ j ≤ ⌊ξ⌋₊ := by
  have h2 : (2 : ℝ) ^ j ≤ (p : ℝ) ^ j :=
    pow_le_pow_left₀ (by norm_num) (by exact_mod_cast hp.two_le) j
  have w070888 : (j : ℝ) < 2 ^ j := by exact_mod_cast Nat.lt_two_pow_self
  have hpp : (p : ℝ) ≤ (p : ℝ) ^ j :=
    le_self_pow₀ (by exact_mod_cast hp.one_lt.le) (by omega)
  exact ⟨Nat.le_floor (by linarith), Nat.le_floor (by linarith)⟩

theorem w838754 (sh : G → ℕ → ℝ) {ξ : ℝ} {N : ℕ} (hN : ⌊ξ⌋₊ ≤ N) :
    w169000 sh 0 1 ξ = ∑ p ∈ Finset.Iic N with p.Prime, ∑ j ∈ Finset.Icc 1 N,
      if (p : ℝ) ^ j ≤ ξ then
        Real.log p * ∑ c ∈ Finset.univ.filter (fun c : G => c ^ j = 1), sh c p
      else 0 := by
  unfold w169000
  rw [Finset.sum_subset (s₁ := (Finset.Iic ⌊ξ⌋₊).filter (fun p => p.Prime ∧ 0 < p))
    (s₂ := (Finset.Iic N).filter (fun p => p.Prime))]
  · apply Finset.sum_congr rfl
    intro p hp
    have hpr : p.Prime := (Finset.mem_filter.1 hp).2
    rw [Finset.sum_filter]
    apply Finset.sum_subset
    · intro j hj
      simp only [Finset.mem_Icc] at hj ⊢
      omega
    · intro j hj hj'
      have hj1 : 1 ≤ j := (Finset.mem_Icc.1 hj).1
      rw [if_neg]
      intro hle
      apply hj'
      exact Finset.mem_Icc.2 ⟨hj1, (w327490 hpr hj1 hle).2⟩
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_Iic] at hp ⊢
    exact ⟨hp.1.trans hN, hp.2.1⟩
  · intro p hp hp'
    simp only [Finset.mem_filter, Finset.mem_Iic] at hp hp'
    apply Finset.sum_eq_zero
    intro j hj
    exfalso
    simp only [Finset.mem_filter, Finset.mem_Icc] at hj
    exact hp' ⟨(w327490 hp.2 hj.1.1 hj.2).1, hp.2, hp.2.pos⟩

theorem w579594 (sh : G → ℕ → ℝ) {X : ℝ} (hX : 0 ≤ X) :
    w169000 sh 0 1 (2 * X) - w169000 sh 0 1 X =
      ∑ p ∈ Finset.Iic ⌊2 * X⌋₊ with p.Prime, ∑ j ∈ Finset.Icc 1 ⌊2 * X⌋₊,
        if X < (p : ℝ) ^ j ∧ (p : ℝ) ^ j ≤ 2 * X then
          Real.log p * ∑ c ∈ Finset.univ.filter (fun c : G => c ^ j = 1), sh c p
        else 0 := by
  rw [w838754 sh le_rfl, w838754 sh (Nat.floor_mono (by linarith) : ⌊X⌋₊ ≤ ⌊2 * X⌋₊),
    ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro p _
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro j _
  rcases le_or_gt ((p : ℝ) ^ j) X with h1 | h1
  · rw [if_pos (by linarith), if_pos h1, if_neg (fun h => by linarith [h.1])]
    ring
  · rcases le_or_gt ((p : ℝ) ^ j) (2 * X) with h2 | h2
    · rw [if_pos h2, if_neg (by linarith), if_pos ⟨h1, h2⟩]
      ring
    · rw [if_neg (by linarith), if_neg (by linarith), if_neg (fun h => by linarith [h.2])]
      ring

theorem w872510 (sh : G → ℕ → ℝ) (h0 : ∀ c p, 0 ≤ sh c p) (h1 : ∀ c p, sh c p ≤ 1)
    {X : ℝ} (hX : 1 ≤ X) (H : ∀ p : ℕ, p.Prime → X ≤ p → (p : ℝ) ≤ 2 * X → sh 1 p = 0) :
    w169000 sh 0 1 (2 * X) - w169000 sh 0 1 X ≤
      (Real.sqrt (2 * X) + 1) * (Real.log (2 * X) / Real.log 2) *
        (Real.log (2 * X) * Fintype.card G) := by
  rw [w579594 sh (by linarith)]
  set N := ⌊2 * X⌋₊ with w902749
  set B := Real.log (2 * X) * Fintype.card G with hB
  have hB0 : 0 ≤ B := mul_nonneg (Real.log_nonneg (by linarith)) (Nat.cast_nonneg _)
  set g : ℕ → ℕ → ℝ := fun p j => if X < (p : ℝ) ^ j ∧ (p : ℝ) ^ j ≤ 2 * X then
      Real.log p * ∑ c ∈ Finset.univ.filter (fun c : G => c ^ j = 1), sh c p else 0 with hg
  have hsupp : ∀ p j, p.Prime → 1 ≤ j → g p j ≠ 0 →
      (p : ℝ) ^ 2 ≤ 2 * X ∧ (2 : ℝ) ^ j ≤ 2 * X := by
    intro p j hp hj w713276
    have hc : X < (p : ℝ) ^ j ∧ (p : ℝ) ^ j ≤ 2 * X := by
      by_contra hc
      exact w713276 (by simp only [hg]; rw [if_neg hc])
    have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast hp.one_lt.le
    have hj2 : 2 ≤ j := by
      by_contra hj2
      have hj1 : j = 1 := by omega
      subst hj1
      apply w713276
      simp only [hg]
      rw [if_pos hc]
      have : Finset.univ.filter (fun c : G => c ^ 1 = 1) = {1} := by
        ext c; simp
      rw [this, Finset.sum_singleton, H p hp (by simpa using hc.1.le) (by simpa using hc.2)]
      ring
    refine ⟨le_trans (pow_le_pow_right₀ hp1 hj2) hc.2, le_trans ?_ hc.2⟩
    exact pow_le_pow_left₀ (by norm_num) (by exact_mod_cast hp.two_le) j
  have hle : ∀ p j, p.Prime → 1 ≤ j → g p j ≤ B := by
    intro p j hp hj
    simp only [hg]
    split_ifs with hc
    · have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast hp.one_lt.le
      have hpX : (p : ℝ) ≤ 2 * X := le_trans (le_self_pow₀ hp1 (by omega)) hc.2
      have w463900 : Real.log p ≤ Real.log (2 * X) := Real.log_le_log (by linarith) hpX
      have hsum : ∑ c ∈ Finset.univ.filter (fun c : G => c ^ j = 1), sh c p ≤ Fintype.card G := by
        calc ∑ c ∈ Finset.univ.filter (fun c : G => c ^ j = 1), sh c p
            ≤ ∑ c ∈ Finset.univ.filter (fun c : G => c ^ j = 1), (1 : ℝ) :=
              Finset.sum_le_sum (fun c _ => h1 c p)
          _ = ((Finset.univ.filter (fun c : G => c ^ j = 1)).card : ℝ) := by simp
          _ ≤ Fintype.card G := by
              exact_mod_cast (Finset.card_filter_le _ _).trans (le_of_eq Finset.card_univ)
      have hs0 : 0 ≤ ∑ c ∈ Finset.univ.filter (fun c : G => c ^ j = 1), sh c p :=
        Finset.sum_nonneg (fun c _ => h0 c p)
      have w308160 : 0 ≤ Real.log p := Real.log_nonneg hp1
      calc Real.log p * ∑ c ∈ Finset.univ.filter (fun c : G => c ^ j = 1), sh c p
          ≤ Real.log (2 * X) * Fintype.card G := mul_le_mul w463900 hsum hs0 (by linarith)
        _ = B := rfl
    · exact hB0
  set P' := ((Finset.Iic N).filter (fun p : ℕ => p.Prime)).filter (fun p : ℕ => (p : ℝ) ^ 2 ≤ 2 * X)
  set J' := (Finset.Icc 1 N).filter (fun j : ℕ => (2 : ℝ) ^ j ≤ 2 * X)
  have w563147 : ∑ p ∈ Finset.Iic N with p.Prime, ∑ j ∈ Finset.Icc 1 N, g p j =
      ∑ p ∈ P', ∑ j ∈ J', g p j := by
    rw [← Finset.sum_filter_of_ne (p := fun p : ℕ => (p : ℝ) ^ 2 ≤ 2 * X)]
    · apply Finset.sum_congr rfl
      intro p hp
      have hpr : p.Prime := (Finset.mem_filter.1 (Finset.mem_filter.1 hp).1).2
      symm
      apply Finset.sum_filter_of_ne
      intro j hj w713276
      exact (hsupp p j hpr (Finset.mem_Icc.1 hj).1 w713276).2
    · intro p hp w713276
      obtain ⟨j, hj, hne'⟩ := Finset.exists_ne_zero_of_sum_ne_zero w713276
      exact (hsupp p j (Finset.mem_filter.1 hp).2 (Finset.mem_Icc.1 hj).1 hne').1
  have w866331 : ∑ p ∈ P', ∑ j ∈ J', g p j ≤ (P'.card : ℝ) * ((J'.card : ℝ) * B) := by
    calc ∑ p ∈ P', ∑ j ∈ J', g p j ≤ ∑ p ∈ P', ∑ j ∈ J', B := by
          apply Finset.sum_le_sum
          intro p hp
          apply Finset.sum_le_sum
          intro j hj
          exact hle p j (Finset.mem_filter.1 (Finset.mem_filter.1 hp).1).2
            (Finset.mem_Icc.1 (Finset.mem_filter.1 hj).1).1
      _ = (P'.card : ℝ) * ((J'.card : ℝ) * B) := by simp [Finset.sum_const, nsmul_eq_mul]
  have hP' : (P'.card : ℝ) ≤ Real.sqrt (2 * X) + 1 := by
    have hsub : P' ⊆ Finset.Iic ⌊Real.sqrt (2 * X)⌋₊ := by
      intro p hp
      have h2 : (p : ℝ) ^ 2 ≤ 2 * X := (Finset.mem_filter.1 hp).2
      exact Finset.mem_Iic.2 (Nat.le_floor (Real.le_sqrt_of_sq_le h2))
    have := Finset.card_le_card hsub
    rw [Nat.card_Iic] at this
    have hfl : (⌊Real.sqrt (2 * X)⌋₊ : ℝ) ≤ Real.sqrt (2 * X) := Nat.floor_le (Real.sqrt_nonneg _)
    have : (P'.card : ℝ) ≤ (⌊Real.sqrt (2 * X)⌋₊ : ℝ) + 1 := by exact_mod_cast this
    linarith
  have w667311 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hJ' : (J'.card : ℝ) ≤ Real.log (2 * X) / Real.log 2 := by
    have hsub : J' ⊆ Finset.Icc 1 ⌊Real.log (2 * X) / Real.log 2⌋₊ := by
      intro j hj
      obtain ⟨hj1, h2⟩ := Finset.mem_filter.1 hj
      refine Finset.mem_Icc.2 ⟨(Finset.mem_Icc.1 hj1).1, Nat.le_floor ?_⟩
      rw [le_div_iff₀ w667311]
      have := Real.log_le_log (by positivity) h2
      rwa [Real.log_pow] at this
    have := Finset.card_le_card hsub
    rw [Nat.card_Icc] at this
    have hfl : (⌊Real.log (2 * X) / Real.log 2⌋₊ : ℝ) ≤ Real.log (2 * X) / Real.log 2 :=
      Nat.floor_le (div_nonneg (Real.log_nonneg (by linarith)) w667311.le)
    have : (J'.card : ℝ) ≤ (⌊Real.log (2 * X) / Real.log 2⌋₊ : ℝ) := by
      exact_mod_cast this.trans (by omega)
    linarith
  have hg' : (∑ p ∈ Finset.Iic N with p.Prime, ∑ j ∈ Finset.Icc 1 N,
      if X < (p : ℝ) ^ j ∧ (p : ℝ) ^ j ≤ 2 * X then
        Real.log p * ∑ c ∈ Finset.univ.filter (fun c : G => c ^ j = 1), sh c p else 0) =
      ∑ p ∈ Finset.Iic N with p.Prime, ∑ j ∈ Finset.Icc 1 N, g p j := rfl
  rw [hg', w563147]
  refine w866331.trans ?_
  calc (P'.card : ℝ) * ((J'.card : ℝ) * B)
      ≤ (Real.sqrt (2 * X) + 1) * ((Real.log (2 * X) / Real.log 2) * B) := by
        apply mul_le_mul hP' (mul_le_mul_of_nonneg_right hJ' hB0) (by positivity) (by positivity)
    _ = (Real.sqrt (2 * X) + 1) * (Real.log (2 * X) / Real.log 2) * B := by ring

end Group

end w920300.w953319
