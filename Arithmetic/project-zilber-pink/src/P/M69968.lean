module

public import P.M27881

@[expose] public section

open scoped NNReal BigOperators

namespace w357961.w075803.w376541

theorem w860586 {E E' B : Type*} [AddCommMonoid E] [Module ℝ≥0 E] [AddCommMonoid E']
    [Module ℝ≥0 E'] [MetricSpace B] [v767560 B] {f : E → B} {f' : E' → B}
    (hf : ∀ a b, f ((1 / 2 : ℝ≥0) • (a + b)) = v767560.mid (f a) (f b))
    (hf' : ∀ a b, f' ((1 / 2 : ℝ≥0) • (a + b)) = v767560.mid (f' a) (f' b)) {e : ℝ} (j : ℕ)
    (w : ℕ → E) (w' : ℕ → E') (h : ∀ l < 2 ^ j, dist (f (w l)) (f' (w' l)) ≤ e) :
    dist (f ((1 / 2 : ℝ≥0) ^ j • ∑ l ∈ Finset.range (2 ^ j), w l))
      (f' ((1 / 2 : ℝ≥0) ^ j • ∑ l ∈ Finset.range (2 ^ j), w' l)) ≤ e := by
  induction j generalizing w w' with
  | zero => simpa using h 0 (by norm_num)
  | succ j ih =>
    rw [show 2 ^ (j + 1) = 2 ^ j + 2 ^ j by ring] at h ⊢
    rw [pow_succ', Finset.sum_range_add, Finset.sum_range_add, mul_smul, mul_smul, smul_add, hf,
      smul_add, hf']
    refine (v767560.w232291 _ _ _ _ ⟨by norm_num, by norm_num⟩).trans ?_
    linarith [ih w w' fun l _ => h l (by omega), ih (w <| 2 ^ j + ·) (w' <| 2 ^ j + ·) fun l _ =>
      h _ (by omega)]

theorem w402552 {E E' B : Type*} [AddCommMonoid E] [Module ℝ≥0 E] [AddCommMonoid E']
    [Module ℝ≥0 E'] [MetricSpace B] [v767560 B] {f : E → B} {f' : E' → B}
    (hf : ∀ a b, f ((1 / 2 : ℝ≥0) • (a + b)) = v767560.mid (f a) (f b))
    (hf' : ∀ a b, f' ((1 / 2 : ℝ≥0) • (a + b)) = v767560.mid (f' a) (f' b)) {e : ℝ} (j : ℕ)
    (w : Fin (2 ^ j) → E) (w' : Fin (2 ^ j) → E') (h : ∀ l, dist (f (w l)) (f' (w' l)) ≤ e) :
    dist (f ((1 / 2 : ℝ≥0) ^ j • ∑ l, w l)) (f' ((1 / 2 : ℝ≥0) ^ j • ∑ l, w' l)) ≤ e := by
  have := w860586 hf hf' j (fun l => if hl : l < 2 ^ j then w ⟨l, hl⟩ else 0)
    (fun l => if hl : l < 2 ^ j then w' ⟨l, hl⟩ else 0) fun l hl => by simpa [hl] using h ⟨l, hl⟩
  simpa [Finset.sum_range] using this

variable {X : Type*} [w593988 X] {ι : Type*} [Fintype ι] {Γ : ι → ι → ℝ} (c : w420173 X ι Γ)

theorem w021525 {κ : Type*} [Fintype κ] (b : κ → ι → ℝ≥0)
    (w775305 : Pairwise fun k l => w530770 (c.comb (b k)) (c.comb (b l)) = 0) :
    w225675 (c.comb (∑ k, b k)) ^ 2 = ∑ k, w225675 (c.comb (b k)) ^ 2 := by
  have hs : ∑ k, b k = ∑ k, (1 : ℝ≥0) • b k := by simp
  rw [w593988.w803044, hs, c.w207127]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [w593988.w044525, c.w207127, Fintype.sum_eq_single k fun l hl => by rw [w775305 hl, mul_zero],
    w593988.w803044]
  simp

theorem w880192 (j : ℕ) (a : ι → ℝ≥0) (b : Fin (2 ^ j) → ι → ℝ≥0) {N : ℝ}
    (hN : ∀ l, w225675 (c.comb (b l)) ≤ N)
    (w775305 : Pairwise fun k l => w530770 (c.comb (b k)) (c.comb (b l)) = 0) :
    dist (c.comb a) (c.comb ((1 / 2 : ℝ≥0) ^ j • ∑ l, (a + b l))) ≤ √((1 / 2) ^ j * N ^ 2) := by
  have hsum : (1 / 2 : ℝ≥0) ^ j • ∑ l, (a + b l) = a + (1 / 2 : ℝ≥0) ^ j • ∑ l, b l := by
    ext
    simp [Finset.sum_add_distrib, mul_add]
  rw [hsum, c.w952185]
  refine (w593988.w919409 _ _).trans ((le_abs_self _).trans (Real.abs_le_sqrt ?_))
  rw [c.w872667, w593988.w889675, mul_pow, w021525 c b w775305]
  refine (mul_le_mul_of_nonneg_left (Finset.sum_le_card_nsmul _ _ _ fun l _ =>
    pow_le_pow_left₀ dist_nonneg (hN l) 2) (by positivity)).trans_eq ?_
  simp
  field_simp

end w357961.w075803.w376541
