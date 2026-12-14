module
public import P.M68782

public section

noncomputable section

namespace w387988

open Polynomial Finset

private def w269813 (f : ℤ[X]) (k p : ℕ) : ℝ :=
  1 - (w073897 f (p ^ k) : ℝ) / (p : ℝ) ^ k

private def w528352 (f : ℤ[X]) (k z : ℕ) : ℝ :=
  ∏ p ∈ (range (z + 1)).filter Nat.Prime, w269813 f k p

private theorem w673179 (f : ℤ[X]) (k : ℕ) :
    w378734 f k = ⨅ z : ℕ, w528352 f k z := rfl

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

private theorem w782128 (f : ℤ[X]) (k : ℕ) {p : ℕ} (hp : p.Prime)
    (h : ∀ m : ℤ, (p : ℤ) ^ k ∣ f.eval m) : w269813 f k p = 0 := by
  have w725415 : w073897 f (p ^ k) = p ^ k := by
    unfold w073897
    rw [filter_true_of_mem fun m _ => by rw [Nat.cast_pow]; exact h _, card_range]
  have w713276 : (p : ℝ) ^ k ≠ 0 := pow_ne_zero k (by exact_mod_cast hp.ne_zero)
  unfold w269813
  rw [w725415, Nat.cast_pow, div_self w713276, sub_self]

private theorem w420749 (f : ℤ[X]) (k : ℕ) {p : ℕ} (hp : p.Prime)
    (h : ∃ m : ℤ, ¬ (p : ℤ) ^ k ∣ f.eval m) : 0 < w269813 f k p := by
  obtain ⟨m, hm⟩ := h
  have hq : (0 : ℤ) < ((p ^ k : ℕ) : ℤ) := by exact_mod_cast pow_pos hp.pos k
  set q : ℤ := ((p ^ k : ℕ) : ℤ) with w072005
  have hr0 : 0 ≤ m % q := Int.emod_nonneg m hq.ne'
  have hrq : m % q < q := Int.emod_lt_of_pos m hq
  have w392499 : ¬ q ∣ f.eval (m % q) := by
    intro hd
    have h1 : q ∣ m - m % q := (Int.mod_modEq m q).dvd
    have h2 : q ∣ f.eval m - f.eval (m % q) := h1.trans (sub_dvd_eval_sub m (m % q) f)
    have h3 := dvd_add h2 hd
    rw [sub_add_cancel] at h3
    exact hm (by rw [w072005, Nat.cast_pow] at h3; exact h3)
  have hlt : w073897 f (p ^ k) < p ^ k := by
    unfold w073897
    refine (card_lt_card (filter_ssubset.2 ⟨(m % q).toNat, ?_, ?_⟩)).trans_eq (card_range _)
    · rw [mem_range]; omega
    · rw [Int.toNat_of_nonneg hr0]; exact w392499
  have hpos : (0 : ℝ) < (p : ℝ) ^ k := pow_pos (by exact_mod_cast hp.pos) k
  unfold w269813
  rw [sub_pos, div_lt_one hpos]
  exact_mod_cast hlt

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

private theorem w083524 (f : ℤ[X]) (k : ℕ) {z w : ℕ} (h : z ≤ w) :
    w528352 f k w ≤ w528352 f k z := by
  have hsub : (range (z + 1)).filter Nat.Prime ⊆ (range (w + 1)).filter Nat.Prime := by
    intro p hp
    rw [mem_filter, mem_range] at hp ⊢
    exact ⟨by omega, hp.2⟩
  unfold w528352
  rw [← prod_sdiff hsub]
  refine mul_le_of_le_one_left (prod_nonneg fun p hp => ?_) (prod_le_one₀ (fun p hp => ?_)
    fun p hp => ?_)
  · exact w650193 f k (mem_filter.1 hp).2
  · exact w650193 f k (mem_filter.1 (mem_sdiff.1 hp).1).2
  · exact w551309 f k (mem_filter.1 (mem_sdiff.1 hp).1).2

theorem w119692 : w715316 := by
  intro hB hR f hf k hk
  have hnn : ∀ z, 0 ≤ w528352 f k z := fun z =>
    prod_nonneg fun p hp => w650193 f k (mem_filter.1 hp).2
  have hbdd : BddBelow (Set.range (w528352 f k)) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨z, rfl⟩
    exact hnn z
  rw [w673179]
  constructor
  · intro hpos p hp
    by_contra w264725
    push Not at w264725
    have w579418 : w528352 f k p = 0 :=
      prod_eq_zero (mem_filter.2 ⟨mem_range.2 (by omega), hp⟩)
        (w782128 f k hp w264725)
    have hle := ciInf_le hbdd p
    linarith
  · intro w264725
    obtain ⟨u, v, D, hD, hUV⟩ := hB ℤ ℚ f (by rwa [algebraMap_int_eq])
    set r := f.natDegree
    set N := D.natAbs + 4 * r + 4 with hN
    have w313138 : ∀ p ∈ ((range (N + 1)).filter Nat.Prime), 0 < w269813 f k p :=
      fun p hp => w420749 f k (mem_filter.1 hp).2 (w264725 p (mem_filter.1 hp).2)
    have hA : 0 < w528352 f k N := prod_pos w313138
    have hbound : ∀ z, w528352 f k N / 2 ≤ w528352 f k z := by
      intro z
      refine le_trans ?_ (w083524 f k (le_max_left z N))
      set w := max z N with hw
      set T := ((range (w + 1)).filter Nat.Prime).filter (fun p => ¬ p ≤ N) with hT
      have w226332 : N ≤ w := le_max_right z N
      have hsplit : w528352 f k w =
          w528352 f k N * ∏ p ∈ T, w269813 f k p := by
        unfold w528352
        rw [← prod_filter_mul_prod_filter_not ((range (w + 1)).filter Nat.Prime)
          (fun p => p ≤ N)]
        congr 1
        refine prod_congr ?_ fun _ _ => rfl
        ext p
        simp only [mem_filter, mem_range]
        constructor
        · rintro ⟨⟨_, hp⟩, w237598⟩; exact ⟨by omega, hp⟩
        · rintro ⟨w237598, hp⟩; exact ⟨⟨by omega, hp⟩, by omega⟩
      have w163522 : ∀ p ∈ T, p.Prime ∧ N < p ∧ p < w + 1 := by
        intro p hp
        rw [hT, mem_filter, mem_filter, mem_range] at hp
        exact ⟨hp.1.2, by omega, hp.1.1⟩
      have w502249 : ∀ p ∈ T, (w073897 f (p ^ k) : ℝ) / (p : ℝ) ^ k ≤
          r * ((p : ℝ) ^ 2)⁻¹ := by
        intro p hp
        obtain ⟨hpp, w237598, _⟩ := w163522 p hp
        have w105227 : ¬ (p : ℤ) ∣ D := by
          intro hd
          have := Nat.le_of_dvd (Int.natAbs_pos.2 hD) (Int.ofNat_dvd_left.1 hd)
          omega
        exact w308658 f hk hpp (hR f u v D p k hpp (by omega) hUV w105227)
      have hsum : ∑ p ∈ T, (w073897 f (p ^ k) : ℝ) / (p : ℝ) ^ k ≤ 1 / 2 := by
        calc ∑ p ∈ T, (w073897 f (p ^ k) : ℝ) / (p : ℝ) ^ k
            ≤ ∑ p ∈ T, (r : ℝ) * ((p : ℝ) ^ 2)⁻¹ := sum_le_sum w502249
          _ ≤ ∑ i ∈ Ioo N (w + 1), (r : ℝ) * ((i : ℝ) ^ 2)⁻¹ := by
            refine sum_le_sum_of_subset_of_nonneg (fun p hp => ?_) fun i _ _ => by positivity
            obtain ⟨_, h1, h2⟩ := w163522 p hp
            exact mem_Ioo.2 ⟨h1, h2⟩
          _ = (r : ℝ) * ∑ i ∈ Ioo N (w + 1), ((i : ℝ) ^ 2)⁻¹ := by rw [mul_sum]
          _ ≤ (r : ℝ) * (2 / ((N : ℝ) + 1)) :=
            mul_le_mul_of_nonneg_left (sum_Ioo_inv_sq_le N (w + 1)) (Nat.cast_nonneg _)
          _ ≤ 1 / 2 := by
            have hN1 : (0 : ℝ) < (N : ℝ) + 1 := by positivity
            have w271105 : 4 * (r : ℝ) ≤ (N : ℝ) + 1 := by
              have : 4 * r ≤ N + 1 := by omega
              exact_mod_cast this
            rw [mul_div_assoc', div_le_div_iff₀ hN1 (by norm_num)]
            linarith
      have w728137 : 1 / 2 ≤ ∏ p ∈ T, w269813 f k p := by
        have := w739729 T
          (fun p => (w073897 f (p ^ k) : ℝ) / (p : ℝ) ^ k)
          (fun p hp => (w324606 f k (w163522 p hp).1).1)
          (fun p hp => (w324606 f k (w163522 p hp).1).2)
        unfold w269813
        linarith
      rw [hsplit]
      nlinarith
    exact lt_of_lt_of_le (half_pos hA) (le_ciInf hbound)

end w387988
