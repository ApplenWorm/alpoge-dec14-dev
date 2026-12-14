module

public import P.M61491
public import P.M31838
public import Mathlib.Combinatorics.Nullstellensatz

@[expose] public section

noncomputable section

namespace w387988.w623502

open NumberField Module Real w351061 w387988.w113691 w387988.w295499

private lemma w541671 {K : Type} [Field K] {k n : ℕ}
    (G : MvPolynomial (Fin k) K) (hG : G ≠ 0) (w795580 : G.totalDegree ≤ n) (s : Finset K)
    (hs : n + 1 ≤ s.card) : ∃ x : Fin k → K, (∀ i, x i ∈ s) ∧ MvPolynomial.eval x G ≠ 0 := by
  by_contra! h
  refine hG (MvPolynomial.eq_zero_of_eval_zero_at_prod_finset G (fun _ ↦ s) (fun i ↦ ?_) h)
  exact Nat.lt_of_lt_of_le (Nat.lt_succ_of_le ((G.degreeOf_le_totalDegree i).trans w795580)) hs

private lemma w342727 {K : Type} {M n : ℕ} (e : Fin M → K) (T : Set K)
    (hT : ((n + M : ℕ) : ℕ∞) < T.encard) :
    ∃ s : Finset K, n + 1 ≤ s.card ∧ ∀ x ∈ s, x ∈ T ∧ ∀ a, x ≠ e a := by
  classical
  obtain ⟨U, hUT, hU⟩ := Set.exists_subset_encard_eq (Order.add_one_le_of_lt hT)
  obtain ⟨u, rfl⟩ := (Set.finite_of_encard_eq_coe (k := n + M + 1) hU).exists_finset_coe
  rw [Set.encard_coe_eq_coe_finsetCard] at hU
  have hu : u.card = n + M + 1 := by exact_mod_cast hU
  have hsub : (u.filter fun x ↦ ¬ ∀ a, x ≠ e a) ⊆ Finset.univ.image e := by
    intro x hx
    obtain ⟨-, hx⟩ := Finset.mem_filter.1 hx
    push Not at hx
    obtain ⟨a, rfl⟩ := hx
    exact Finset.mem_image_of_mem e (Finset.mem_univ a)
  have w713276 := (Finset.card_le_card hsub).trans (Finset.card_image_le.trans (Finset.card_fin M).le)
  refine ⟨u.filter fun x ↦ ∀ a, x ≠ e a, ?_, fun x hx ↦ ?_⟩
  · have := Finset.card_filter_add_card_filter_not (s := u) fun x ↦ ∀ a, x ≠ e a
    omega
  · obtain ⟨hxu, hxe⟩ := Finset.mem_filter.1 hx
    exact ⟨hUT hxu, hxe⟩

theorem w948120 : w784505 := by
  intro w274997 w739831 M d t n C hF K _ _ e e' T hd he w681963 hT
  obtain ⟨G, w736210, w944467, w148448⟩ := hF K hd e he
  obtain ⟨s, hs, w941848⟩ := w342727 e T hT
  obtain ⟨x, hxs, w860779⟩ := w541671 G w736210 w944467 s hs
  have hxe : ∀ i a, x i ≠ e a := fun i ↦ (w941848 _ (hxs i)).2
  obtain ⟨w725415, w290885⟩ := w274997 K M _ e e' x he w681963 hxe
  have w137697 := w148448 x hxe w860779
  have hb := w739831 K M e he
  have hb' := w739831 K M e' w681963
  rw [Finset.sum_sub_distrib] at w725415
  have w513829 : 0 ≤ w616154 e := Finset.sum_nonneg fun a _ ↦ w552000 (e a)
  have hJ' : 0 ≤ w616154 e' := Finset.sum_nonneg fun a _ ↦ w552000 (e' a)
  have hD : 0 ≤ log |(discr K : ℝ)| := by
    refine Real.log_nonneg ?_
    rw [← Int.cast_abs]
    exact_mod_cast Int.one_le_abs (discr_ne_zero K)
  have w110546 : (1 : ℝ) ≤ d := by
    rw [← hd]
    exact_mod_cast finrank_pos
  have w296089 : log |(discr K : ℝ)| / d ≤ log |(discr K : ℝ)| := div_le_self hD w110546
  set ε : ℝ := 1 / ((t : ℝ) + 1) with hε
  have w846707 : (0 : ℝ) < t + 1 := by positivity
  have hε0 : 0 ≤ ε := by positivity
  have w316566 : ε ≤ 1 := by
    rw [hε, div_le_one w846707]
    linarith [(Nat.cast_nonneg t : (0 : ℝ) ≤ t)]
  set X := w616154 e + w616154 e' + log |(discr K : ℝ)| with hX
  set B : ℝ := 4 * M ^ 2 + C with hB
  have hsum : ∑ i, (w481695 e e' (x i) - ε * ht (x i)) ≤ (4 * M + 3) * X + B := by
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
    have hεp := mul_le_mul_of_nonneg_left w290885 hε0
    have w443773 : ε * w616154 e ≤ w616154 e := mul_le_of_le_one_left w513829 w316566
    have w682920 : 0 ≤ (M : ℝ) * log |(discr K : ℝ)| := mul_nonneg (Nat.cast_nonneg M) hD
    linarith
  have hk : (1 : ℝ) ≤ ((4 * M + 3) * (t + 1) : ℕ) := by
    exact_mod_cast Nat.one_le_iff_ne_zero.2 (by positivity)
  have w532320 : (0 : ℝ) < ((4 * M + 3) * (t + 1) : ℕ) := zero_lt_one.trans_le hk
  have w850081 : ∑ _i : Fin ((4 * M + 3) * (t + 1)),
      ((4 * M + 3) * X + B) / ((4 * M + 3) * (t + 1) : ℕ) = (4 * M + 3) * X + B := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_div_cancel₀ _ w532320.ne']
  have w713276 : (Finset.univ : Finset (Fin ((4 * M + 3) * (t + 1)))).Nonempty :=
    Finset.univ_nonempty_iff.2 ⟨⟨0, by positivity⟩⟩
  obtain ⟨i, -, hi⟩ := Finset.exists_le_of_sum_le w713276 (hsum.trans_eq w850081.symm)
  refine ⟨x i, (w941848 _ (hxs i)).1, hxe i, ?_⟩
  have w951981 : ε * ((4 * M + 3) * (t + 1) : ℕ) = 4 * M + 3 := by
    rw [hε]
    push_cast
    field_simp
  have w421561 : B ≤ B * ((4 * M + 3) * (t + 1) : ℕ) := le_mul_of_one_le_right (by positivity) hk
  have hq : ((4 * M + 3) * X + B) / ((4 * M + 3) * (t + 1) : ℕ) ≤ ε * X + B := by
    rw [div_le_iff₀ w532320]
    have w354342 : (ε * X + B) * ((4 * M + 3) * (t + 1) : ℕ) =
        ε * ((4 * M + 3) * (t + 1) : ℕ) * X + B * ((4 * M + 3) * (t + 1) : ℕ) := by ring
    rw [w354342, w951981]
    linarith
  push_cast
  linarith

end w387988.w623502
