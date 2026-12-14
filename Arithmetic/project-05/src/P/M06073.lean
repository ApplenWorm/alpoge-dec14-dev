module
public import P.M77324

public section

noncomputable section

namespace w387988.w703637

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

private theorem w079692 (f : ℤ[X]) (k : ℕ) {p : ℕ} (hp : p.Prime)
    (h : ∃ m : ℤ, ¬ (p : ℤ) ^ k ∣ f.eval m) : w073897 f (p ^ k) < p ^ k := by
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
  unfold w073897
  refine (card_lt_card (filter_ssubset.2 ⟨(m % q).toNat, ?_, ?_⟩)).trans_eq (card_range _)
  · rw [mem_range]; omega
  · rw [Int.toNat_of_nonneg hr0]; exact w392499

private theorem w764094 (f : ℤ[X]) (k : ℕ) {p : ℕ} (hp : p.Prime)
    (h : ∃ m : ℤ, ¬ (p : ℤ) ^ k ∣ f.eval m) : ((p : ℝ) ^ k)⁻¹ ≤ w269813 f k p := by
  have hlt := w079692 f k hp h
  have hpos : (0 : ℝ) < (p : ℝ) ^ k := pow_pos (by exact_mod_cast hp.pos) k
  have hle : (w073897 f (p ^ k) : ℝ) + 1 ≤ (p : ℝ) ^ k := by
    exact_mod_cast Nat.succ_le_of_lt hlt
  unfold w269813
  rw [inv_eq_one_div, le_sub_iff_add_le, ← add_div, div_le_one hpos]
  linarith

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

private theorem w346688 (f : ℤ[X]) (k N : ℕ)
    (w264725 : ∀ p : ℕ, p.Prime → ∃ m : ℤ, ¬ (p : ℤ) ^ k ∣ f.eval m) :
    ((4 : ℝ) ^ (k * N))⁻¹ ≤ w528352 f k N := by
  have hprim : ((primorial N : ℕ) : ℝ) ^ k ≤ (4 : ℝ) ^ (k * N) := by
    rw [mul_comm, pow_mul]
    gcongr
    exact_mod_cast primorial_le_four_pow N
  have w607871 : (0 : ℝ) < ((primorial N : ℕ) : ℝ) ^ k := by
    have := primorial_pos N
    positivity
  calc ((4 : ℝ) ^ (k * N))⁻¹ ≤ (((primorial N : ℕ) : ℝ) ^ k)⁻¹ := inv_anti₀ w607871 hprim
    _ = ∏ p ∈ (range (N + 1)).filter Nat.Prime, ((p : ℝ) ^ k)⁻¹ := by
      rw [primorial, Nat.cast_prod, ← prod_pow, prod_inv_distrib]
    _ ≤ w528352 f k N :=
      prod_le_prod₀ (fun p _ => by positivity)
        fun p hp => w764094 f k (mem_filter.1 hp).2
          (w264725 p (mem_filter.1 hp).2)

private theorem w316311 {f : ℤ[X]} (hf : f ≠ 0) {H : ℕ}
    (hH : ∀ i, |f.coeff i| ≤ (H : ℤ)) : 1 ≤ H := by
  have h1 : (1 : ℤ) ≤ |f.coeff f.natDegree| :=
    Int.one_le_abs (leadingCoeff_ne_zero.2 hf)
  have h2 := h1.trans (hH f.natDegree)
  exact_mod_cast h2

private theorem w492957 (d : ℕ) {H : ℕ} (hH : 1 ≤ H) : 2 * d + 1 ≤ w214784 d H := by
  unfold w214784
  have h1 : 2 * d + 1 ≤ (2 * d + 1) * ((d + 1) * H) :=
    Nat.le_mul_of_pos_right _ (Nat.mul_pos (Nat.succ_pos d) hH)
  exact h1.trans (Nat.le_self_pow (by omega) _)

theorem w097319 : w392431 := by
  intro hB hR f hf H hH k hk w264725
  obtain ⟨u, v, D, hD, w348618, hUV⟩ := hB f hf H hH
  have w029106 : f ≠ 0 := by
    rintro rfl
    exact hf.ne_zero (Polynomial.map_zero _)
  have w119855 : 1 ≤ H := w316311 w029106 hH
  set r := f.natDegree
  set N := w493095 r H with hN
  have w358853 := w492957 r w119855
  have w285351 : D.natAbs ≤ w214784 r H := by
    rw [Int.abs_eq_natAbs] at w348618
    exact_mod_cast w348618
  have hDN : D.natAbs < N := by
    rw [hN]; unfold w493095; omega
  have hrN : 4 * r ≤ N + 1 := by
    rw [hN]; unfold w493095; omega
  have hA := w346688 f k N w264725
  have hbound : ∀ z, w528352 f k N / 2 ≤ w528352 f k z := by
    intro z
    refine le_trans ?_ (w083524 f k (le_max_left z N))
    set w := max z N with hw
    set T := ((range (w + 1)).filter Nat.Prime).filter (fun p => ¬ p ≤ N) with hT
    have hsplit : w528352 f k w =
        w528352 f k N * ∏ p ∈ T, w269813 f k p := by
      have w226332 : N ≤ w := le_max_right z N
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
          have w271105 : 4 * (r : ℝ) ≤ (N : ℝ) + 1 := by exact_mod_cast hrN
          rw [mul_div_assoc', div_le_div_iff₀ hN1 (by norm_num)]
          linarith
    have w728137 : 1 / 2 ≤ ∏ p ∈ T, w269813 f k p := by
      have := w739729 T
        (fun p => (w073897 f (p ^ k) : ℝ) / (p : ℝ) ^ k)
        (fun p hp => (w324606 f k (w163522 p hp).1).1)
        (fun p hp => (w324606 f k (w163522 p hp).1).2)
      unfold w269813
      linarith
    have w671926 : 0 ≤ w528352 f k N :=
      prod_nonneg fun p hp => w650193 f k (mem_filter.1 hp).2
    rw [hsplit]
    nlinarith
  rw [w673179]
  refine le_ciInf fun z => ?_
  have heq : w057405 r H k = ((4 : ℝ) ^ (k * N))⁻¹ / 2 := by
    unfold w057405
    rw [← hN]
    ring
  rw [heq]
  linarith [hbound z]

end w387988.w703637
