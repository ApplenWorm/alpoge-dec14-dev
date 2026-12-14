module

public import P.M79399
public import P.M88122

@[expose] public section

noncomputable section
open scoped NNReal BigOperators
namespace w920300.v349236.w443555
open w357961 w357961.v767560

variable {X : Type*} [MetricSpace X] [v767560 X] [Nonempty X] {ι : Type*}

omit [Nonempty X] in
theorem w238791 (x : X) {r : ℝ} (hr : 0 ≤ r) : w248633 (Metric.closedBall x r) where
  closed := Metric.isClosed_closedBall
  convex := by
    intro p hp q hq t ht
    have h := w773463 p q x ht
    rw [Metric.mem_closedBall, dist_comm] at hp hq ⊢
    have hp2 : dist x p ^ 2 ≤ r ^ 2 := pow_le_pow_left₀ dist_nonneg hp 2
    have w423175 : dist x q ^ 2 ≤ r ^ 2 := pow_le_pow_left₀ dist_nonneg hq 2
    have w846707 : 0 ≤ t := ht.1
    have w038255 : 0 ≤ 1 - t := by linarith [ht.2]
    have hpq : 0 ≤ t * (1 - t) * dist p q ^ 2 := by positivity
    have h2 : dist x (w281695 p q t) ^ 2 ≤ r ^ 2 := by nlinarith [mul_le_mul_of_nonneg_left hp2 w038255, mul_le_mul_of_nonneg_left w423175 w846707]
    exact (pow_le_pow_iff_left₀ dist_nonneg hr (by norm_num)).1 h2
  ne := ⟨x, Metric.mem_closedBall_self hr⟩

theorem w371931 {K : Set X} (hK : w248633 K) {s : Finset ι} (hs : s.Nonempty) {x : ι → X}
    (hx : ∀ k ∈ s, x k ∈ K) {β : ι → X → ℝ} {ρ δ ε A : ℝ} (hρ : 0 ≤ ρ) (hδ : 0 < δ) (hε : 0 ≤ ε) (hA : 0 ≤ A)
    (hlip : ∀ k ∈ s, ∀ p ∈ K, ∀ q ∈ K, |β k p - β k q| ≤ Real.sqrt (ρ + δ) * dist p q)
    (w850081 : ∑ k ∈ s, β k (v463997 s x) ≤ (s.card : ℝ) * ε) (hβ : ∀ k ∈ s, A * ρ - ε ≤ β k (x k))
    {x' : X} (hx' : x' ∈ K) (hD : ∀ k ∈ s, dist x' (x k) ≤ A * Real.sqrt (ρ + δ)) :
    dist (v463997 s x) x' ^ 2 ≤ 3 * A ^ 2 * δ + 4 * A * ε := by
  have hpos : 0 < ρ + δ := by linarith
  have hL : 0 < Real.sqrt (ρ + δ) := Real.sqrt_pos.2 hpos
  have w349100 : Real.sqrt (ρ + δ) ^ 2 = ρ + δ := Real.sq_sqrt hpos.le
  rcases le_or_gt (2 * ε) (A * ρ) with ha | ha
  · have h := w513491 hK hs hx hL hlip w850081 hβ ha hD
    refine h.trans ?_
    rw [mul_pow, w349100, div_pow, w349100]
    rw [sub_le_iff_le_add, ← sub_le_iff_le_add', le_div_iff₀ hpos]
    nlinarith [mul_nonneg (mul_nonneg hA hA) (mul_nonneg hδ.le hρ), mul_nonneg (mul_nonneg hA hA) (mul_nonneg hδ.le hδ.le),
      mul_nonneg (mul_nonneg hA hε) hδ.le, mul_nonneg hε hε]
  · have hr : 0 ≤ A * Real.sqrt (ρ + δ) := mul_nonneg hA hL.le
    have hB := w238791 x' hr
    have w733795 : w248633 (K ∩ Metric.closedBall x' (A * Real.sqrt (ρ + δ))) :=
      hK.v003453 hB ⟨x', hx', Metric.mem_closedBall_self hr⟩
    have hm := w872789 w733795 hs (fun k hk => ⟨hx k hk, by rw [Metric.mem_closedBall, dist_comm]; exact hD k hk⟩)
    have hd : dist (v463997 s x) x' ≤ A * Real.sqrt (ρ + δ) := hm.2
    have w469865 : dist (v463997 s x) x' ^ 2 ≤ (A * Real.sqrt (ρ + δ)) ^ 2 := pow_le_pow_left₀ dist_nonneg hd 2
    rw [mul_pow, w349100] at w469865
    have : A * (A * ρ) ≤ A * (2 * ε) := mul_le_mul_of_nonneg_left ha.le hA
    nlinarith [mul_nonneg (mul_nonneg hA hA) hδ.le]

theorem w307552 {𝔏 : Type} [w694147 𝔏] (v : w877358 𝔏) [Nonempty v.T.tow738040.X] {s : Finset ι}
    (hs : s.Nonempty) (c : ι → w560912 𝔏) (cm : w560912 𝔏) (x : ι → v.T.tow738040.X)
    (hx : ∀ k ∈ s, x k ∈ v.B ∧ v.w907786 (x k) = 0) {ρ δ ε A : ℝ} (hρ : 0 ≤ ρ) (hδ : 0 < δ) (hε : 0 ≤ ε)
    (hA : 0 ≤ A) (hc : ∀ k ∈ s, dist (c k) cm ≤ Real.sqrt (ρ + δ))
    (w850081 : ∑ k ∈ s, (v.b (c k) (v463997 s x) - v.b cm (v463997 s x)) ≤ (s.card : ℝ) * ε)
    (hβ : ∀ k ∈ s, A * ρ - ε ≤ v.b (c k) (x k) - v.b cm (x k))
    {x' : v.T.tow738040.X} (hx' : x' ∈ v.B ∧ v.w907786 x' = 0)
    (hD : ∀ k ∈ s, dist x' (x k) ≤ A * Real.sqrt (ρ + δ)) :
    dist (v463997 s x) x' ^ 2 ≤ 3 * A ^ 2 * δ + 4 * A * ε := by
  refine w371931 (K := {n ∈ v.B | v.w907786 n = 0}) (β := fun k n => v.b (c k) n - v.b cm n)
    v.w456682 hs hx hρ hδ hε hA ?_ w850081 hβ hx' hD
  intro k hk p hp q hq
  have h := (v.w453492 (c k) cm).2.2.2.2 p q hp.2 hq.2
  have h2 : dist (c k).w219048 cm.w219048 ≤ Real.sqrt (ρ + δ) := (w560912.w473092 v.w136977 _ _).trans (hc k hk)
  exact h.trans (mul_le_mul_of_nonneg_right h2 dist_nonneg)

end w920300.v349236.w443555

end
