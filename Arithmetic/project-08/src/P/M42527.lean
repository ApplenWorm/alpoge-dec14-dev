module

public import P.M10332

@[expose] public section

namespace w387988

open Real

private lemma w651275 {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    -log (max x y) = min (-log x) (-log y) := by
  rcases le_total x y with h | h
  · rw [max_eq_right h, min_eq_right (neg_le_neg (log_le_log hx h))]
  · rw [max_eq_left h, min_eq_left (neg_le_neg (log_le_log hy h))]

private lemma w949270 {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    -log (min x y) = max (-log x) (-log y) := by
  rcases le_total x y with h | h
  · rw [min_eq_left h, max_eq_left (neg_le_neg (log_le_log hx h))]
  · rw [min_eq_right h, max_eq_right (neg_le_neg (log_le_log hy h))]

private lemma w730289 {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    -log (min x y / max x y) = |-log x - -log y| := by
  rw [log_div (lt_min hx hy).ne' (lt_max_of_lt_left hx).ne', neg_sub, ← neg_neg (log (max x y)),
    w651275 hx hy, ← neg_neg (log (min x y)), w949270 hx hy, sub_neg_eq_add,
    neg_add_eq_sub, max_sub_min_eq_abs']

private lemma w736074 {x y β : ℝ} (hx : 0 < x) (hy : 0 < y) (hβ : 0 < β) :
    -log (max (x * y) (β / (x * y))) = min (-log x + -log y) (-log β - (-log x + -log y)) := by
  have hxy := mul_pos hx hy
  rw [w651275 hxy (div_pos hβ hxy), log_div hβ.ne' hxy.ne', log_mul hx.ne' hy.ne']
  congr 1 <;> ring

theorem w153687 : w971590 := by
  intro w645889 β p f hβ w195375 hp hp3 w029106 hfp w700477 w451795
  have w168988 : 0 < √β := sqrt_pos.mpr hβ
  have hf : ∀ k, 0 < f k := fun k => w168988.trans_le (w700477 k).1
  have w931515 : log √β = log β / 2 := log_sqrt hβ.le
  have hn : 0 < -log β := neg_pos.mpr (log_neg hβ w195375)
  have hi : ∀ k, ({-log (f (k + 2)), -log (f k)} : Multiset ℝ) =
      {|-log (f (k + 1)) - -log (f 1)|, min (-log (f (k + 1)) + -log (f 1))
        (-log β - (-log (f (k + 1)) + -log (f 1)))} := by
    intro k
    have h := congrArg (Multiset.map fun x => -log x) (w451795 k)
    simp only [Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton] at h
    rwa [w730289 (hf _) (hf _), w736074 (hf _) (hf _) hβ] at h
  have h1 : -log (f 1) ≤ -log β / 2 := by
    have := log_le_log w168988 (w700477 1).1
    linarith
  rcases w645889 (-log β) p (fun k => -log (f k)) hn hp hp3 (by simp [w029106]) (by simp [hfp])
      (neg_nonneg.mpr (log_nonpos (hf 1).le (w700477 1).2)) h1 hi with h | ⟨hpos, hsum⟩
  · left
    intro k
    rw [← exp_log (hf k), neg_eq_zero.mp (h k), exp_zero]
  · right
    refine ⟨fun k hk => ?_, ?_⟩
    · obtain ⟨w532320, w999132⟩ := hpos k hk
      refine ⟨(log_lt_log_iff w168988 (hf k)).mp (by linarith), ?_⟩
      exact (log_neg_iff (hf k)).mp (by linarith)
    · have w728137 : 0 < ∏ k ∈ Finset.Ico 1 p, f k := Finset.prod_pos fun k _ => hf k
      refine log_injOn_pos (Set.mem_Ioi.mpr (pow_pos w728137 _))
        (Set.mem_Ioi.mpr (pow_pos hβ _)) ?_
      have hp1 : 1 ≤ p ^ 2 := Nat.one_le_pow _ _ hp.pos
      rw [log_pow, log_pow, log_prod fun k _ => (hf k).ne', Nat.cast_sub hp1]
      rw [Finset.sum_neg_distrib] at hsum
      push_cast
      linear_combination -hsum

end w387988
