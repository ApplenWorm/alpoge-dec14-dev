module
public import P.M88718

@[expose] public section

namespace w439130.v648205.w626428

open Polynomial Set

namespace w979697

theorem w127987 {h : ℝ[X]} {a b L : ℝ} (hd : ∀ t ∈ Icc a b, L ≤ h.derivative.eval t)
    {s t : ℝ} (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) (hst : s ≤ t) :
    L * (t - s) ≤ h.eval t - h.eval s :=
  (convex_Icc a b).mul_sub_le_image_sub_of_le_deriv h.continuous.continuousOn
    h.differentiable.differentiableOn
    (fun x hx => by rw [Polynomial.deriv]; exact hd x (interior_subset hx)) s hs t ht hst

theorem v484508 {p : ℝ[X]} {a b L : ℝ} (hL : 0 < L) (hp : ∀ t ∈ Icc a b, L ≤ |p.eval t|) :
    (∀ t ∈ Icc a b, L ≤ p.eval t) ∨ ∀ t ∈ Icc a b, p.eval t ≤ -L := by
  by_contra w713276
  push Not at w713276
  obtain ⟨⟨s, hs, hs'⟩, ⟨t, ht, ht'⟩⟩ := w713276
  have h1 : p.eval s ≤ -L := by rcases le_abs.1 (hp s hs) with h | h <;> linarith
  have h2 : L ≤ p.eval t := by rcases le_abs.1 (hp t ht) with h | h <;> linarith
  obtain ⟨ξ, hξ, w218222⟩ := intermediate_value_uIcc (f := fun x => p.eval x)
    p.continuous.continuousOn (mem_uIcc.2 (Or.inl ⟨by linarith, by linarith⟩) :
      (0 : ℝ) ∈ uIcc (p.eval s) (p.eval t))
  have := hp ξ (uIcc_subset_Icc hs ht hξ)
  simp only at w218222
  rw [w218222, abs_zero] at this
  linarith

theorem v394181 {h : ℝ[X]} {a b L M : ℝ} {T : Finset ℤ} (hL : 0 < L) (hM : 0 ≤ M)
    (hd : ∀ t ∈ Icc a b, L ≤ h.derivative.eval t)
    (hT : ∀ n ∈ T, (n : ℝ) ∈ Icc a b ∧ |h.eval (n : ℝ)| ≤ M) :
    (T.card : ℝ) ≤ 2 * M / L + 1 := by
  rcases T.eq_empty_or_nonempty with rfl | w713276
  · rw [Finset.card_empty, Nat.cast_zero]
    positivity
  have hm : 0 ≤ ⌊2 * M / L⌋ := Int.floor_nonneg.2 (by positivity)
  have hc := hT _ (T.min'_mem w713276)
  have hsub : T ⊆ Finset.Icc (T.min' w713276) (T.min' w713276 + ⌊2 * M / L⌋) := by
    intro n hn
    have w621878 : T.min' w713276 ≤ n := T.min'_le n hn
    have w517172 := hT n hn
    have hg := w127987 hd hc.1 w517172.1 (by exact_mod_cast w621878)
    have hle : ((n - T.min' w713276 : ℤ) : ℝ) ≤ 2 * M / L := by
      rw [le_div_iff₀ hL]
      push_cast
      have := abs_le.1 hc.2
      have := abs_le.1 w517172.2
      nlinarith
    have := Int.le_floor.2 hle
    rw [Finset.mem_Icc]
    omega
  have e : ((Finset.Icc (T.min' w713276) (T.min' w713276 + ⌊2 * M / L⌋)).card : ℤ) = ⌊2 * M / L⌋ + 1 := by
    rw [Int.card_Icc_of_le]
    · ring
    · omega
  have e' : ((Finset.Icc (T.min' w713276) (T.min' w713276 + ⌊2 * M / L⌋)).card : ℝ) =
      (⌊2 * M / L⌋ : ℝ) + 1 := by exact_mod_cast e
  have hfl : (⌊2 * M / L⌋ : ℝ) ≤ 2 * M / L := Int.floor_le _
  have hcard : (T.card : ℝ) ≤ (Finset.Icc (T.min' w713276) (T.min' w713276 + ⌊2 * M / L⌋)).card := by
    exact_mod_cast Finset.card_le_card hsub
  linarith

def v475981 (k : ℕ) (C : ℝ) : Prop := ∀ (g : ℝ[X]) (a b L N Y : ℝ) (T : Finset ℤ), 0 < L → 0 ≤ N →
  0 < Y → N ≤ L * Y ^ k → (∀ t ∈ Icc a b, L ≤ |(derivative^[k] g).eval t|) →
  (∀ n ∈ T, (n : ℝ) ∈ Icc a b ∧ |g.eval (n : ℝ)| ≤ N) → (T.card : ℝ) ≤ C * (1 + Y)

def w459539 (k : ℕ) (C : ℝ) : Prop := ∀ (g : ℝ[X]) (a b L N Y : ℝ) (T : Finset ℤ), 0 < L → 0 ≤ N →
  0 < Y → N ≤ L * Y ^ k → (∀ t ∈ Icc a b, L ≤ (derivative^[k] g).eval t) →
  (∀ n ∈ T, (n : ℝ) ∈ Icc a b ∧ |g.eval (n : ℝ)| ≤ N) → (T.card : ℝ) ≤ C * (1 + Y)

theorem w400383 {k : ℕ} {C : ℝ} (h : w459539 k C) : v475981 k C := by
  intro g a b L N Y T hL hN hY w381300 hd hT
  rcases v484508 hL hd with hp | hn
  · exact h g a b L N Y T hL hN hY w381300 hp hT
  · refine h (-g) a b L N Y T hL hN hY w381300 (fun t ht => ?_) (fun n hn' => ?_)
    · rw [iterate_derivative_neg, eval_neg]
      linarith [hn t ht]
    · rw [eval_neg, abs_neg]
      exact hT n hn'

theorem w556095 : v475981 1 2 := by
  refine w400383 fun g a b L N Y T hL hN hY w381300 hd hT => ?_
  have hc := v394181 (h := g) hL hN (by simpa using hd) hT
  rw [pow_one] at w381300
  have : 2 * N / L ≤ 2 * Y := by
    rw [div_le_iff₀ hL]
    nlinarith
  linarith

theorem w584764 {k : ℕ} {C : ℝ} (hC : 0 ≤ C) (ih : v475981 (k + 1) C) :
    v475981 (k + 2) (2 * C + 2) := by
  refine w400383 fun g a b L N Y T hL hN hY w381300 hd hT => ?_
  obtain ⟨h, hh⟩ : ∃ h, derivative^[k + 1] g = h := ⟨_, rfl⟩
  have hd' : ∀ t ∈ Icc a b, L ≤ h.derivative.eval t := by
    intro t ht
    rw [← hh, ← Function.iterate_succ_apply' derivative]
    exact hd t ht
  have w396579 : 0 < L * Y := mul_pos hL hY
  have w988195 : N ≤ L * Y * Y ^ (k + 1) := by
    linarith [show L * Y ^ (k + 2) = L * Y * Y ^ (k + 1) by ring]
  have hsplit : T ⊆ T.filter (fun n : ℤ => |h.eval (n : ℝ)| ≤ L * Y) ∪
      T.filter (fun n : ℤ => L * Y < h.eval (n : ℝ)) ∪
      T.filter (fun n : ℤ => h.eval (n : ℝ) < -(L * Y)) := by
    intro n hn
    simp only [Finset.mem_union, Finset.mem_filter]
    by_cases h1 : |h.eval (n : ℝ)| ≤ L * Y
    · exact Or.inl (Or.inl ⟨hn, h1⟩)
    · rw [abs_le, not_and_or] at h1
      push Not at h1
      rcases h1 with h1 | h1
      · exact Or.inr ⟨hn, h1⟩
      · exact Or.inl (Or.inr ⟨hn, h1⟩)
  have hmid : ((T.filter fun n : ℤ => |h.eval (n : ℝ)| ≤ L * Y).card : ℝ) ≤ 2 * Y + 1 := by
    have := v394181 (T := T.filter fun n : ℤ => |h.eval (n : ℝ)| ≤ L * Y) hL w396579.le hd'
      (fun n hn => by
        rw [Finset.mem_filter] at hn
        exact ⟨(hT n hn.1).1, hn.2⟩)
    have e : 2 * (L * Y) / L = 2 * Y := by field_simp
    linarith
  have w974735 : ((T.filter fun n : ℤ => L * Y < h.eval (n : ℝ)).card : ℝ) ≤ C * (1 + Y) := by
    rcases (T.filter fun n : ℤ => L * Y < h.eval (n : ℝ)).eq_empty_or_nonempty with hU | hU
    · rw [hU, Finset.card_empty, Nat.cast_zero]
      positivity
    have hc := Finset.mem_filter.1 (Finset.min'_mem _ hU)
    have hca := (hT _ hc.1).1
    refine ih g (((T.filter fun n : ℤ => L * Y < h.eval (n : ℝ)).min' hU : ℤ) : ℝ) b (L * Y) N Y
      (T.filter fun n : ℤ => L * Y < h.eval (n : ℝ)) w396579 hN hY w988195
      (fun t ht => ?_) (fun n hn => ?_)
    · have w434411 : t ∈ Icc a b := ⟨hca.1.trans ht.1, ht.2⟩
      have := w127987 hd' hca w434411 ht.1
      have := mul_nonneg hL.le (sub_nonneg.2 ht.1)
      rw [hh]
      exact le_abs.2 (Or.inl (by linarith [hc.2]))
    · have hn' := Finset.mem_filter.1 hn
      exact ⟨⟨by exact_mod_cast Finset.min'_le _ n hn, (hT n hn'.1).1.2⟩, (hT n hn'.1).2⟩
  have w127870 : ((T.filter fun n : ℤ => h.eval (n : ℝ) < -(L * Y)).card : ℝ) ≤ C * (1 + Y) := by
    rcases (T.filter fun n : ℤ => h.eval (n : ℝ) < -(L * Y)).eq_empty_or_nonempty with hU | hU
    · rw [hU, Finset.card_empty, Nat.cast_zero]
      positivity
    have hc := Finset.mem_filter.1 (Finset.max'_mem _ hU)
    have hca := (hT _ hc.1).1
    refine ih g a (((T.filter fun n : ℤ => h.eval (n : ℝ) < -(L * Y)).max' hU : ℤ) : ℝ) (L * Y) N Y
      (T.filter fun n : ℤ => h.eval (n : ℝ) < -(L * Y)) w396579 hN hY w988195
      (fun t ht => ?_) (fun n hn => ?_)
    · have w434411 : t ∈ Icc a b := ⟨ht.1, ht.2.trans hca.2⟩
      have := w127987 hd' w434411 hca ht.2
      have := mul_nonneg hL.le (sub_nonneg.2 ht.2)
      rw [hh]
      exact le_abs.2 (Or.inr (by linarith [hc.2]))
    · have hn' := Finset.mem_filter.1 hn
      exact ⟨⟨(hT n hn'.1).1.1, by exact_mod_cast Finset.le_max' _ n hn⟩, (hT n hn'.1).2⟩
  have hcard : (T.card : ℝ) ≤ (T.filter fun n : ℤ => |h.eval (n : ℝ)| ≤ L * Y).card +
      (T.filter fun n : ℤ => L * Y < h.eval (n : ℝ)).card +
      (T.filter fun n : ℤ => h.eval (n : ℝ) < -(L * Y)).card := by
    exact_mod_cast (Finset.card_le_card hsplit).trans ((Finset.card_union_le _ _).trans
      (Nat.add_le_add_right (Finset.card_union_le _ _) _))
  linarith [show (2 * C + 2) * (1 + Y) = 2 * (C * (1 + Y)) + 2 * Y + 2 by ring]

theorem v983619 (k : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ v475981 (k + 1) C := by
  induction k with
  | zero => exact ⟨2, by norm_num, w556095⟩
  | succ k ih =>
    obtain ⟨C, hC, h⟩ := ih
    exact ⟨2 * C + 2, by positivity, w584764 hC h⟩

end w979697

theorem w419272 : w355330 := by
  intro k hk
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  obtain ⟨C, hC, hB⟩ := w979697.v983619 j
  refine ⟨2 * C, fun g a b L N T hL hN hd hT => ?_⟩
  have w188591 : 0 ≤ N / L := div_nonneg hN hL.le
  have w966046 : 0 ≤ (N / L) ^ (1 / ((j + 1 : ℕ) : ℝ)) := Real.rpow_nonneg w188591 _
  have w123109 : ((N / L) ^ (1 / ((j + 1 : ℕ) : ℝ))) ^ (j + 1) = N / L := by
    rw [one_div]
    exact Real.rpow_inv_natCast_pow w188591 (by omega)
  have w462571 : ((N / L) ^ (1 / ((j + 1 : ℕ) : ℝ))) ^ (j + 1) ≤
      (1 + (N / L) ^ (1 / ((j + 1 : ℕ) : ℝ))) ^ (j + 1) := pow_le_pow_left₀ w966046 (by linarith) _
  have w381300 : N ≤ L * (1 + (N / L) ^ (1 / ((j + 1 : ℕ) : ℝ))) ^ (j + 1) := by
    calc N = L * (N / L) := by field_simp
      _ = L * ((N / L) ^ (1 / ((j + 1 : ℕ) : ℝ))) ^ (j + 1) := by rw [w123109]
      _ ≤ _ := mul_le_mul_of_nonneg_left w462571 hL.le
  have := hB g a b L N _ T hL hN (by linarith) w381300 hd hT
  nlinarith [mul_nonneg hC w966046]

end w439130.v648205.w626428
