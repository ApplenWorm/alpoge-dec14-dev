module
public import P.M56327

namespace w387988

open Real

private theorem w643199 (n : ℕ) :
    (n.divisors.card : ℝ) ≤ 2 * √(n : ℝ) := by
  have hsub : n.divisors ⊆ Finset.Icc 1 n.sqrt ∪ (Finset.Icc 1 n.sqrt).image (n / ·) := by
    intro d hd
    rw [Nat.mem_divisors] at hd
    obtain ⟨⟨e, he⟩, hn⟩ := hd
    have w579870 : 0 < d := Nat.pos_of_ne_zero (by rintro rfl; exact hn (by simpa using he))
    have he0 : 0 < e := Nat.pos_of_ne_zero (by rintro rfl; exact hn (by simpa using he))
    rcases Nat.le_sqrt_of_eq_mul he with h | h
    · exact Finset.mem_union_left _ (Finset.mem_Icc.2 ⟨w579870, h⟩)
    · refine Finset.mem_union_right _ (Finset.mem_image.2 ⟨e, Finset.mem_Icc.2 ⟨he0, h⟩, ?_⟩)
      rw [he, Nat.mul_div_cancel _ he0]
  have hcard : n.divisors.card ≤ 2 * n.sqrt := by
    have h1 := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    have h2 := Finset.card_image_le (s := Finset.Icc 1 n.sqrt) (f := (n / ·))
    simp only [Nat.card_Icc, Nat.add_sub_cancel] at h1 h2
    omega
  calc (n.divisors.card : ℝ) ≤ ((2 * n.sqrt : ℕ) : ℝ) := by exact_mod_cast hcard
    _ ≤ 2 * √(n : ℝ) := by
      push_cast
      exact mul_le_mul_of_nonneg_left Real.nat_sqrt_le_real_sqrt (by norm_num)

private theorem w304696 (a : ℕ → ℤ) (ha : w041862 a) {s : ℂ}
    (hs : 4 ≤ s.re) (n : ℕ) :
    ‖LSeries.term (fun n => (a n : ℂ)) s n‖ ≤ 2 / ((n : ℝ) ^ 3) := by
  rw [LSeries.norm_term_eq]
  split_ifs with hn
  · subst hn; simp
  · have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast Nat.one_le_iff_ne_zero.2 hn
    have w143865 : (0 : ℝ) < n := by linarith
    have h1 : ‖(a n : ℂ)‖ ≤ 2 * n := by
      rw [Complex.norm_intCast]
      calc |(a n : ℝ)| ≤ n.divisors.card * √(n : ℝ) := ha n
        _ ≤ 2 * √(n : ℝ) * √(n : ℝ) := by
          gcongr; exact w643199   n
        _ = 2 * n := by rw [mul_assoc, Real.mul_self_sqrt w143865.le]
    have h2 : (n : ℝ) ^ (4 : ℝ) ≤ (n : ℝ) ^ s.re := Real.rpow_le_rpow_of_exponent_le hn1 hs
    have h3 : (n : ℝ) ^ (4 : ℝ) = (n : ℝ) ^ (4 : ℕ) := by
      rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    calc ‖(a n : ℂ)‖ * (n : ℝ) ^ 3 ≤ 2 * n * n ^ 3 := by gcongr
      _ = 2 * (n : ℝ) ^ (4 : ℝ) := by rw [h3]; ring
      _ ≤ 2 * (n : ℝ) ^ s.re := by gcongr

private theorem w875434 : ∑' n : ℕ, 2 / (((n : ℝ) + 2) ^ 3) ≤ 1 / 2 := by
  have key : ∀ N : ℕ, ∑ i ∈ Finset.range N, 2 / (((i : ℝ) + 2) ^ 3) ≤
      1 / 2 - 1 / (((N : ℝ) + 1) * ((N : ℝ) + 2)) := by
    intro N
    induction N with
    | zero => norm_num
    | succ N ih =>
      rw [Finset.sum_range_succ]
      have hx : (0 : ℝ) ≤ N := Nat.cast_nonneg N
      have he : 1 / (((N : ℝ) + 1) * ((N : ℝ) + 2)) - 1 / (((N : ℝ) + 2) * ((N : ℝ) + 3)) =
          2 / (((N : ℝ) + 1) * ((N : ℝ) + 2) * ((N : ℝ) + 3)) := by
        field_simp; ring
      have hb : 2 / (((N : ℝ) + 2) ^ 3) ≤ 2 / (((N : ℝ) + 1) * ((N : ℝ) + 2) * ((N : ℝ) + 3)) := by
        apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
        nlinarith
      have hc : 1 / ((((N + 1 : ℕ) : ℝ) + 1) * (((N + 1 : ℕ) : ℝ) + 2)) =
          1 / (((N : ℝ) + 2) * ((N : ℝ) + 3)) := by
        push_cast; ring_nf
      rw [hc]
      linarith
  exact Real.tsum_le_of_sum_range_le (fun n => by positivity)
    fun N => (key N).trans (sub_le_self _ (by positivity))

private theorem w901859 (a : ℕ → ℤ) (G : ℂ → ℂ) (h1 : a 1 = 1) (ha : w041862 a)
    (hG : w682200 a G) (s : ℂ) (hs : 4 ≤ s.re) : ‖G s - 1‖ ≤ 1 / 2 := by
  obtain ⟨T, hT⟩ : ∃ T : ℕ → ℂ, T = LSeries.term (fun n => (a n : ℂ)) s := ⟨_, rfl⟩
  have hb : ∀ n : ℕ, ‖T (n + 2)‖ ≤ 2 / (((n : ℝ) + 2) ^ 3) := fun n => by
    have := w304696 a ha hs (n + 2)
    rw [hT]; push_cast at this; exact this
  have hsum : Summable fun n : ℕ => 2 / (((n : ℝ) + 2) ^ 3) := by
    have h := (summable_nat_add_iff 2).2 ((Real.summable_one_div_nat_pow (p := 3)).2 (by norm_num))
    refine (h.mul_left 2).congr fun n => ?_
    push_cast; ring
  have w941848 : Summable fun n => ‖T (n + 2)‖ :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hb hsum
  have hT' : Summable T := (summable_nat_add_iff 2).1 (Summable.of_norm w941848)
  have w391614 : G s = 1 + ∑' n, T (n + 2) := by
    rw [hG.2 s (by linarith), LSeries, ← hT, ← hT'.sum_add_tsum_nat_add 2]
    simp [Finset.sum_range_succ, hT, h1]
  rw [w391614, add_sub_cancel_left]
  calc ‖∑' n, T (n + 2)‖ ≤ ∑' n, ‖T (n + 2)‖ := norm_tsum_le_tsum_norm w941848
    _ ≤ ∑' n : ℕ, 2 / (((n : ℝ) + 2) ^ 3) := w941848.tsum_le_tsum hb hsum
    _ ≤ 1 / 2 := w875434

private theorem w195985 {G : ℂ → ℂ} (hG : Differentiable ℂ G) (r : ℕ) {ρ B : ℝ}
    (hρ : 0 < ρ) (hB : ∀ s : ℂ, ‖s - 1‖ ≤ ρ → ‖G s‖ ≤ B) :
    ‖iteratedDeriv r G 1‖ ≤ r.factorial * B / ρ ^ r :=
  Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le r hρ hG.diffContOnCl
    fun z hz => hB z (mem_sphere_iff_norm.1 hz).le

public theorem w792900 : w650237 := by
  intro A L V hA hL hV r n M f a G θ hM hf w350689 ha hG hθ
  have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have w646646 : (0 : ℝ) < M := by linarith
  have hc₁ : ((r.factorial * (L A n * (6 * (A + 1) * (n + 1)) ^ r) : ℕ) : ℝ) ≤
      w200174 A L V r n := by
    exact_mod_cast Nat.mul_le_mul_left _ (le_max_left _ _)
  have hc₂ : ((r.factorial * (V n * (n + 4) ^ r) : ℕ) : ℝ) ≤ w200174 A L V r n := by
    exact_mod_cast Nat.mul_le_mul_left _ (le_max_right _ _)
  push_cast at hc₁ hc₂
  rcases hθ with ⟨rfl, hz⟩ | ⟨rfl, hF⟩
  · have hρ : 0 < w997091 A n := by unfold w997091; positivity
    have hb : ∀ s : ℂ, ‖s - 1‖ ≤ w997091 A n →
        ‖G s‖ ≤ L A n * (M : ℝ) ^ (1 / ((n : ℝ) + 1)) := by
      intro s hs
      have := hL A n G (log M) (Real.log_nonneg hM1) hG.1 hz (w901859 a G w350689 ha hG)
        (fun s h0 h12 => hA M f a G hM hf ha hG s h0 h12) s hs
      rwa [Real.rpow_def_of_pos w646646, mul_one_div]
    calc ‖iteratedDeriv r G 1‖
        ≤ r.factorial * (L A n * (M : ℝ) ^ (1 / ((n : ℝ) + 1))) / w997091 A n ^ r :=
          w195985 hG.1 r hρ hb
      _ = r.factorial * (L A n * (6 * ((A : ℝ) + 1) * ((n : ℝ) + 1)) ^ r) *
          (M : ℝ) ^ (0 + 1 / ((n : ℝ) + 1)) := by
          rw [zero_add, w997091, one_div_pow, div_div_eq_mul_div, div_one]; ring
      _ ≤ _ := by gcongr
  · have hρ : (0 : ℝ) < 1 / ((n : ℝ) + 4) := by positivity
    have hb : ∀ s : ℂ, ‖s - 1‖ ≤ 1 / ((n : ℝ) + 4) →
        ‖G s‖ ≤ V n * (M : ℝ) ^ (1 / 4 + 1 / ((n : ℝ) + 1)) :=
      fun s hs => hV n M f a G hM hf ha hG hF s hs
    calc ‖iteratedDeriv r G 1‖
        ≤ r.factorial * (V n * (M : ℝ) ^ (1 / 4 + 1 / ((n : ℝ) + 1))) / (1 / ((n : ℝ) + 4)) ^ r :=
          w195985 hG.1 r hρ hb
      _ = r.factorial * (V n * ((n : ℝ) + 4) ^ r) * (M : ℝ) ^ (1 / 4 + 1 / ((n : ℝ) + 1)) := by
          rw [one_div_pow, div_div_eq_mul_div, div_one]; ring
      _ ≤ _ := by gcongr

end w387988
