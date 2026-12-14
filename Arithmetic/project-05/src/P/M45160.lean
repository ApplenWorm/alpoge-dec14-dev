module
public import P.M77324

@[expose] public section

noncomputable section

namespace w387988.w703637

open Polynomial Finset

private def w269813 (f : ℤ[X]) (k p : ℕ) : ℝ :=
  1 - (w073897 f (p ^ k) : ℝ) / (p : ℝ) ^ k

private def w528352 (f : ℤ[X]) (k z : ℕ) : ℝ :=
  ∏ p ∈ (range (z + 1)).filter Nat.Prime, w269813 f k p

private theorem w971932 (f : ℤ[X]) (q : ℕ) : w073897 f q ≤ q := by
  unfold w073897
  exact (card_filter_le _ _).trans (card_range q).le

private theorem w324606 (f : ℤ[X]) (k : ℕ) {p : ℕ} (hp : p.Prime) :
    0 ≤ (w073897 f (p ^ k) : ℝ) / (p : ℝ) ^ k ∧
      (w073897 f (p ^ k) : ℝ) / (p : ℝ) ^ k ≤ 1 := by
  have hpos : (0 : ℝ) < (p : ℝ) ^ k := pow_pos (by exact_mod_cast hp.pos) k
  refine ⟨div_nonneg (Nat.cast_nonneg _) hpos.le, (div_le_one hpos).2 ?_⟩
  have := w971932 f (p ^ k)
  exact_mod_cast this

private theorem w650193 (f : ℤ[X]) (k : ℕ) {p : ℕ} (hp : p.Prime) :
    0 ≤ w269813 f k p :=
  sub_nonneg.2 (w324606 f k hp).2

private theorem w551309 (f : ℤ[X]) (k : ℕ) {p : ℕ} (hp : p.Prime) :
    w269813 f k p ≤ 1 :=
  sub_le_self _ (w324606 f k hp).1

private theorem w308658 (f : ℤ[X]) {k p r : ℕ} (hk : 2 ≤ k) (hp : p.Prime)
    (hr : w073897 f (p ^ k) ≤ r) :
    (w073897 f (p ^ k) : ℝ) / (p : ℝ) ^ k ≤ r * ((p : ℝ) ^ 2)⁻¹ := by
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast hp.one_lt.le
  have hp2 : (0 : ℝ) < (p : ℝ) ^ 2 := by positivity
  have hpk : (p : ℝ) ^ 2 ≤ (p : ℝ) ^ k := pow_le_pow_right₀ hp1 hk
  rw [← div_eq_mul_inv]
  calc (w073897 f (p ^ k) : ℝ) / (p : ℝ) ^ k ≤ (r : ℝ) / (p : ℝ) ^ k := by
        gcongr
    _ ≤ (r : ℝ) / (p : ℝ) ^ 2 := div_le_div_of_nonneg_left (Nat.cast_nonneg _) hp2 hpk

private theorem w739729 (s : Finset ℕ) (x : ℕ → ℝ)
    (h0 : ∀ i ∈ s, 0 ≤ x i) (h1 : ∀ i ∈ s, x i ≤ 1) :
    1 - ∑ i ∈ s, x i ≤ ∏ i ∈ s, (1 - x i) := by
  revert h0 h1
  refine Finset.induction_on s (by simp) ?_
  intro a s ha ih h0 h1
  rw [sum_insert ha, prod_insert ha]
  have hs0 : 0 ≤ ∑ i ∈ s, x i := sum_nonneg fun i hi => h0 i (mem_insert_of_mem hi)
  have ih' := ih (fun i hi => h0 i (mem_insert_of_mem hi))
    (fun i hi => h1 i (mem_insert_of_mem hi))
  have ha0 := h0 a (mem_insert_self a s)
  have w350689 := h1 a (mem_insert_self a s)
  nlinarith [mul_le_mul_of_nonneg_left ih' (sub_nonneg.2 w350689), mul_nonneg ha0 hs0]

private theorem w766523 (f : ℤ[X]) (k z : ℕ) :
    0 ≤ w528352 f k z ∧ w528352 f k z ≤ 1 :=
  ⟨prod_nonneg fun _ hp => w650193 f k (mem_filter.1 hp).2,
    prod_le_one₀ (fun _ hp => w650193 f k (mem_filter.1 hp).2)
      fun _ hp => w551309 f k (mem_filter.1 hp).2⟩

private theorem w083524 (f : ℤ[X]) (k : ℕ) {z w : ℕ} (h : z ≤ w) :
    w528352 f k w ≤ w528352 f k z := by
  have hsub : (range (z + 1)).filter Nat.Prime ⊆ (range (w + 1)).filter Nat.Prime := by
    intro p hp
    rw [mem_filter, mem_range] at hp ⊢
    exact ⟨by omega, hp.2⟩
  unfold w528352
  rw [← prod_sdiff hsub]
  refine mul_le_of_le_one_left (prod_nonneg fun _ hp => ?_) (prod_le_one₀ (fun _ hp => ?_)
    fun _ hp => ?_)
  · exact w650193 f k (mem_filter.1 hp).2
  · exact w650193 f k (mem_filter.1 (mem_sdiff.1 hp).1).2
  · exact w551309 f k (mem_filter.1 (mem_sdiff.1 hp).1).2

private theorem v931431 (z : ℕ) (hz : 1 ≤ z) {w : ℕ} (hzw : z ≤ w) :
    ∑ i ∈ Ioc z w, ((i : ℝ) ^ 2)⁻¹ ≤ (z : ℝ)⁻¹ - (w : ℝ)⁻¹ := by
  induction w, hzw using Nat.le_induction with
  | base => simp
  | succ n w815141 ih =>
    rw [sum_Ioc_succ_top w815141]
    have hn : (1 : ℝ) ≤ n := by exact_mod_cast hz.trans w815141
    have w424931 : ((((n + 1 : ℕ) : ℝ)) ^ 2)⁻¹ ≤ (n : ℝ)⁻¹ - (((n + 1 : ℕ) : ℝ))⁻¹ := by
      push_cast
      rw [inv_eq_one_div, inv_eq_one_div, inv_eq_one_div, div_sub_div _ _ (by positivity)
        (by positivity), div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    linarith

private theorem w368131 (z : ℕ) (hz : 1 ≤ z) (w : ℕ) :
    ∑ i ∈ Ioc z w, ((i : ℝ) ^ 2)⁻¹ ≤ (z : ℝ)⁻¹ := by
  rcases le_total z w with hzw | hwz
  · have := v931431 z hz hzw
    have : (0 : ℝ) ≤ (w : ℝ)⁻¹ := inv_nonneg.2 (Nat.cast_nonneg _)
    linarith
  · rw [Ioc_eq_empty_of_le hwz, sum_empty]
    exact inv_nonneg.2 (Nat.cast_nonneg _)

theorem w917048 : w455329 := by
  intro hB hR f hf H hH k hk z hz
  obtain ⟨u, v, D, hD0, w348618, hUV⟩ := hB f hf H hH
  set d := f.natDegree
  have w444698 : D.natAbs ≤ w214784 d H := by
    rw [Int.abs_eq_natAbs] at w348618
    exact_mod_cast w348618
  have hD1 : 1 ≤ D.natAbs := Int.natAbs_pos.2 hD0
  have w922698 : 1 ≤ z := by omega
  have hzpos : (0 : ℝ) < z := by exact_mod_cast w922698
  have w441784 : (0 : ℝ) ≤ (d : ℝ) / z := div_nonneg (Nat.cast_nonneg _) hzpos.le
  change 0 ≤ w528352 f k z - ⨅ w : ℕ, w528352 f k w ∧
    w528352 f k z - ⨅ w : ℕ, w528352 f k w ≤ (d : ℝ) / z
  have hbdd : BddBelow (Set.range (w528352 f k)) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨w, rfl⟩
    exact (w766523 f k w).1
  have w800715 : ∀ w, w528352 f k z - (d : ℝ) / z ≤ w528352 f k w := by
    intro w
    rcases le_total w z with hwz | hzw
    · have := w083524 f k hwz
      linarith
    set T := ((range (w + 1)).filter Nat.Prime).filter (fun p => ¬ p ≤ z) with hT
    have hsplit : w528352 f k w =
        w528352 f k z * ∏ p ∈ T, w269813 f k p := by
      unfold w528352
      rw [← prod_filter_mul_prod_filter_not ((range (w + 1)).filter Nat.Prime)
        (fun p => p ≤ z)]
      congr 1
      refine prod_congr ?_ fun _ _ => rfl
      ext p
      simp only [mem_filter, mem_range]
      constructor
      · rintro ⟨⟨_, hp⟩, hpz⟩; exact ⟨by omega, hp⟩
      · rintro ⟨hpz, hp⟩; exact ⟨⟨by omega, hp⟩, by omega⟩
    have w163522 : ∀ p ∈ T, p.Prime ∧ z < p ∧ p ≤ w := by
      intro p hp
      rw [hT, mem_filter, mem_filter, mem_range] at hp
      exact ⟨hp.1.2, by omega, by omega⟩
    have w502249 : ∀ p ∈ T, (w073897 f (p ^ k) : ℝ) / (p : ℝ) ^ k ≤
        d * ((p : ℝ) ^ 2)⁻¹ := by
      intro p hp
      obtain ⟨hpp, hpz, _⟩ := w163522 p hp
      have w105227 : ¬ (p : ℤ) ∣ D := by
        intro hdvd
        have := Nat.le_of_dvd (Int.natAbs_pos.2 hD0) (Int.ofNat_dvd_left.1 hdvd)
        omega
      exact w308658 f hk hpp (hR f u v D p k hpp (by omega) hUV w105227)
    have hsum : ∑ p ∈ T, (w073897 f (p ^ k) : ℝ) / (p : ℝ) ^ k ≤
        (d : ℝ) / z := by
      calc ∑ p ∈ T, (w073897 f (p ^ k) : ℝ) / (p : ℝ) ^ k
          ≤ ∑ p ∈ T, (d : ℝ) * ((p : ℝ) ^ 2)⁻¹ := sum_le_sum w502249
        _ ≤ ∑ i ∈ Ioc z w, (d : ℝ) * ((i : ℝ) ^ 2)⁻¹ := by
          refine sum_le_sum_of_subset_of_nonneg (fun p hp => ?_) fun i _ _ => by positivity
          obtain ⟨_, h1, h2⟩ := w163522 p hp
          exact mem_Ioc.2 ⟨h1, h2⟩
        _ = (d : ℝ) * ∑ i ∈ Ioc z w, ((i : ℝ) ^ 2)⁻¹ := by rw [mul_sum]
        _ ≤ (d : ℝ) * (z : ℝ)⁻¹ :=
          mul_le_mul_of_nonneg_left (w368131 z w922698 w) (Nat.cast_nonneg _)
        _ = (d : ℝ) / z := (div_eq_mul_inv _ _).symm
    have w728137 : 1 - (d : ℝ) / z ≤ ∏ p ∈ T, w269813 f k p := by
      have := w739729 T
        (fun p => (w073897 f (p ^ k) : ℝ) / (p : ℝ) ^ k)
        (fun p hp => (w324606 f k (w163522 p hp).1).1)
        (fun p hp => (w324606 f k (w163522 p hp).1).2)
      unfold w269813
      linarith
    obtain ⟨hP0, hP1⟩ := w766523 f k z
    rw [hsplit]
    have h1 := mul_le_mul_of_nonneg_left w728137 hP0
    have h2 : w528352 f k z * ((d : ℝ) / z) ≤ (d : ℝ) / z :=
      mul_le_of_le_one_left w441784 hP1
    nlinarith
  refine ⟨sub_nonneg.2 (ciInf_le hbdd z), ?_⟩
  have := le_ciInf w800715
  linarith

end w387988.w703637
