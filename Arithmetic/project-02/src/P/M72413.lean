import P.M96740

noncomputable section

open Set Filter Topology Metric Polynomial Equiv

namespace w439130.w705092.w823593.w008125

open w439130.w705092.Order w439130.w705092.v256363 Complex

private lemma w672219 {d : ℕ} {u v : Fin d → ℂ}
    (h : ∏ i, (X - C (u i)) = ∏ i, (X - C (v i))) (p : Fin d) : ∃ i, u p = v i := by
  have h1 : (∏ i, (X - C (v i))).eval (u p) = 0 := by
    rw [← h, eval_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ p) (by simp)
  rw [eval_prod, Finset.prod_eq_zero_iff] at h1
  obtain ⟨i, -, hi⟩ := h1
  exact ⟨i, by simpa [sub_eq_zero] using hi⟩

private lemma v338935 {d : ℕ} (R : v352400 d) (b : v114827 d) {p q : Fin d} (h : p ≤ q) :
    (R.y b p).re ≤ (R.y b q).re :=
  (Prod.Lex.toLex_le_toLex'.1 ((R.sorted b).monotone h)).1

private lemma w358178 {d : ℕ} : ∀ (L : List (Fin d)) (p : Fin d), L.Pairwise (· < ·) →
    p ∈ L → L.filter (fun q => decide (q ≤ p)) = L.filter (fun q => decide (q < p)) ++ [p]
  | [], p, _, hp => by simp at hp
  | a :: L, p, hL, hp => by
    rw [List.pairwise_cons] at hL
    rcases lt_trichotomy a p with h | h | h
    · have hp' : p ∈ L := by
        rcases List.mem_cons.1 hp with h' | h'
        · exact absurd h' (ne_of_gt h)
        · exact h'
      simp [h.le, h, w358178 L p hL.2 hp']
    · subst h
      have h1 : L.filter (fun q => decide (q ≤ a)) = [] :=
        List.filter_eq_nil_iff.2 fun q hq => by simpa using hL.1 q hq
      have h2 : L.filter (fun q => decide (q < a)) = [] :=
        List.filter_eq_nil_iff.2 fun q hq => by simpa using (hL.1 q hq).le
      simp [h1, h2]
    · exfalso
      rcases List.mem_cons.1 hp with h' | h'
      · exact (ne_of_gt h) h'.symm
      · exact lt_asymm (hL.1 p h') h

private lemma w459162 {d : ℕ} (p : Fin d) :
    v394181 (Finset.univ.filter (· ≤ p)) = v394181 (Finset.univ.filter (· < p)) * gen p := by
  unfold v394181 v333374
  have e1 : (List.finRange d).filter (fun q => decide (q ∈ Finset.univ.filter (· ≤ p))) =
      (List.finRange d).filter (fun q => decide (q ≤ p)) := by
    apply List.filter_congr; intro q _; simp
  have e2 : (List.finRange d).filter (fun q => decide (q ∈ Finset.univ.filter (· < p))) =
      (List.finRange d).filter (fun q => decide (q < p)) := by
    apply List.filter_congr; intro q _; simp
  rw [e1, e2, w358178 _ p (List.pairwise_lt_finRange d) (List.mem_finRange p)]
  simp

theorem w652757 (hC : w636955) {d : ℕ} (R : v352400 d) (x : ℝ → v114827 d)
    (Z : ℝ → Fin d → ℂ) (c : Fin d → ℂ) (ρ : Fin d → ℝ) (g : MulAut (Order.v895175 d)) (hx : Continuous x)
    (w512847 : ∀ θ, v730958 (x θ).1 = ∏ i, (X - C (Z θ i))) (hρ : ∀ θ i, ‖Z θ i - c i‖ ≤ ρ i)
    (hsep : ∀ i j, i ≠ j → (c i).re + ρ i < (c j).re - ρ j ∨ (c j).re + ρ j < (c i).re - ρ i)
    (hg : w750543 R.K x g) : g = 1 := by
  have w660186 : ∀ θ p, ∃ i, R.y (x θ) p = Z θ i := fun θ p =>
    w672219 ((R.prod (x θ)).symm.trans (w512847 θ)) p
  have w237077 : ∀ θ k, (c k).re - ρ k ≤ (Z θ k).re ∧ (Z θ k).re ≤ (c k).re + ρ k := by
    intro θ k
    have h1 := (abs_re_le_norm (Z θ k - c k)).trans (hρ θ k)
    rw [sub_re] at h1
    constructor <;> linarith [(abs_le.1 h1).1, (abs_le.1 h1).2]
  have w401770 : ∀ k, 0 ≤ ρ k := fun k => (norm_nonneg _).trans (hρ 0 k)
  choose τ hτ using w660186 0
  have w634432 : Function.Injective τ := fun p q h =>
    (R.sorted (x 0)).injective (by simp only [hτ, h])
  have w261397 := Finite.injective_iff_surjective.1 w634432
  have w619423 : ∃ a : ℝ, ∀ θ q, (R.y (x θ) q).re ≠ a := by
    refine ⟨1 + ∑ k, (|(c k).re| + |ρ k|), fun θ q hq => ?_⟩
    obtain ⟨k, hk⟩ := w660186 θ q
    have h1 := (w237077 θ k).2
    have h2 : |(c k).re| + |ρ k| ≤ ∑ k, (|(c k).re| + |ρ k|) :=
      Finset.single_le_sum (f := fun k => |(c k).re| + |ρ k|) (fun k _ => by positivity)
        (Finset.mem_univ k)
    rw [hk] at hq
    linarith [le_abs_self (c k).re, le_abs_self (ρ k)]
  have hfix : ∀ p : Fin d, g (v394181 (Finset.univ.filter (· ≤ p))) =
      v394181 (Finset.univ.filter (· ≤ p)) := by
    intro p
    by_cases hp : (p : ℕ) + 1 < d
    · set p' : Fin d := ⟨p + 1, hp⟩ with w603548
      have hpp' : p < p' := Fin.lt_def.2 (by simp [p'])
      have w713276 : τ p ≠ τ p' := w634432.ne (ne_of_lt hpp')
      have hle := v338935 R (x 0) hpp'.le
      have w780697 := w237077 0 (τ p)
      have w991243 := w237077 0 (τ p')
      rw [← hτ] at w780697 w991243
      have w875729 : (c (τ p)).re + ρ (τ p) < (c (τ p')).re - ρ (τ p') := by
        rcases hsep _ _ w713276 with h | h
        · exact h
        · exfalso; linarith
      set a := ((c (τ p)).re + ρ (τ p) + ((c (τ p')).re - ρ (τ p'))) / 2 with ha
      have w168253 : ∀ θ q, (R.y (x θ) q).re ≠ a := by
        intro θ q hq
        obtain ⟨k, hk⟩ := w660186 θ q
        rw [hk] at hq
        have w578897 := w237077 θ k
        obtain ⟨q', rfl⟩ := w261397 k
        have w706969 : τ q' ≠ τ p := by
          intro h; rw [h] at w578897 hq; linarith
        have w557483 : τ q' ≠ τ p' := by
          intro h; rw [h] at w578897 hq; linarith
        have h1 : (c (τ p)).re + ρ (τ p) < (c (τ q')).re - ρ (τ q') := by
          rcases hsep _ _ w706969 with h | h
          · exfalso; linarith [w401770 (τ p)]
          · exact h
        have h2 : (c (τ q')).re + ρ (τ q') < (c (τ p')).re - ρ (τ p') := by
          rcases hsep _ _ w557483 with h | h
          · exact h
          · exfalso; linarith [w401770 (τ p')]
        have u1 := w237077 0 (τ q')
        rw [← hτ] at u1
        have w094685 : p < q' := by
          by_contra hh; have := v338935 R (x 0) (not_lt.1 hh); linarith
        have w423175 : q' < p' := by
          by_contra hh; have := v338935 R (x 0) (not_lt.1 hh); linarith
        rw [Fin.lt_def] at w094685 w423175
        simp only [p'] at w423175
        omega
      have w181343 : (Finset.univ.filter fun i => (R.y (x 0) i).re < a) =
          Finset.univ.filter (· ≤ p) := by
        ext q
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · intro hq
          by_contra hh
          have h3 : p' ≤ q := Fin.le_def.2 (by have := Fin.lt_def.1 (not_le.1 hh); simp only [p']; omega)
          have := v338935 R (x 0) h3
          linarith
        · intro hq
          have := v338935 R (x 0) hq
          linarith
      have h := (hC d R x a g hx w168253 hg).2
      rw [w181343] at h
      exact h
    · have hu : Finset.univ.filter (· ≤ p) = Finset.univ := by
        ext q; simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
        rw [Fin.le_def]; omega
      obtain ⟨a, ha⟩ := w619423
      rw [hu]
      exact (hC d R x a g hx ha hg).1
  have hgen : ∀ p : Fin d, g (gen p) = gen p := by
    intro p
    have hlt : g (v394181 (Finset.univ.filter (· < p))) = v394181 (Finset.univ.filter (· < p)) := by
      by_cases h0 : (p : ℕ) = 0
      · have he : Finset.univ.filter (· < p) = (∅ : Finset (Fin d)) := by
          ext q; simp [Fin.lt_def, h0]
        have h1 : v394181 (∅ : Finset (Fin d)) = 1 := by simp [v394181, v333374]
        rw [he, h1, map_one]
      · have he : Finset.univ.filter (· < p) =
            Finset.univ.filter (· ≤ (⟨p - 1, by omega⟩ : Fin d)) := by
          ext q; simp only [Finset.mem_filter, Finset.mem_univ, true_and,
            Fin.lt_def, Fin.le_def]; omega
        rw [he]
        exact hfix _
    have h := hfix p
    rw [w459162, map_mul, hlt] at h
    exact mul_left_cancel h
  have hm : g.toMonoidHom = (1 : MulAut (Order.v895175 d)).toMonoidHom :=
    PresentedGroup.ext fun i => by simpa [gen] using hgen i
  ext z
  exact DFunLike.congr_fun hm z

end w439130.w705092.w823593.w008125
