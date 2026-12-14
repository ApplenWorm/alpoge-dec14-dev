module

public import P.M84332

@[expose] public section

open Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace w357961.w080701.w046331
open w903466 v767560

section Space
variable {X : Type} [MetricSpace X] [v767560 X]

theorem w460071 {D L : Set X} (hC : w248633 (closure D)) (hL : IsClosed L) (u : X)
    (h : ∀ y ∈ D, ∃ y' ∈ D, y' ∈ L ∧ dist u y' ≤ dist u y) : proj (closure D) u ∈ L := by
  obtain ⟨hp, angle⟩ := w158376 hC u
  set p := proj (closure D) u
  obtain ⟨y, hy, lim⟩ := mem_closure_iff_seq_limit.1 hp
  choose y' hD hL' w305471 using fun n => h (y n) (hy n)
  have small : Tendsto (fun n => √(dist u (y n) ^ 2 - dist u p ^ 2)) atTop (𝓝 0) := by
    have := (((tendsto_const_nhds (x := u)).dist lim).pow 2).sub_const (dist u p ^ 2) |>.sqrt
    simpa using this
  refine hL.mem_of_tendsto (tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg) ?_ small))
    (.of_forall hL')
  intro n
  refine Real.le_sqrt_of_sq_le ?_
  have h₁ := angle _ (subset_closure (hD n))
  have h₂ := pow_le_pow_left₀ dist_nonneg (w305471 n) 2
  rw [dist_comm (y' n)]
  linarith
end Space

variable {X : Type} [MetricSpace X] [w903466 X] [v767560 X]

theorem w728317 {K : Set X} (h : w248633 K) (hs : ∀ (a : ℝ≥0), ∀ x ∈ K, a • x ∈ K) (z : X) :
    dist z (proj K z) ^ 2 = w225675 z ^ 2 - w225675 (proj K z) ^ 2 := by
  rw [v758105, (w303733 h hs z).1]; ring

theorem w821314 {K : Set X} (h0 : (0 : X) ∈ K) (hb : ∀ x ∈ K, ∀ y ∈ K, x ⊞₂ y ∈ K) {l : List X}
    (hl : ∀ x ∈ l, x ∈ K) : l.foldr (· ⊞₂ ·) 0 ∈ K := by
  induction l with
  | nil => exact h0
  | cons a l ih => exact hb _ (hl a (by simp)) _ (ih fun x hx => hl x (by simp [hx]))

theorem w092999 {K : Set X} (h : w062227 K) {l l' : List X} (e : l.Perm l') (hl : ∀ x ∈ l, x ∈ K) :
    l.foldr (· ⊞₂ ·) 0 = l'.foldr (· ⊞₂ ·) 0 := by
  induction e with
  | nil => rfl
  | cons a _ ih => simp only [List.foldr_cons, ih fun x hx => hl x (by simp [hx])]
  | swap a b l =>
    have ha := hl a (by simp)
    have hb := hl b (by simp)
    have hr := w821314 h.zero h.box fun x (hx : x ∈ l) => hl x (by simp [hx])
    simp only [List.foldr_cons]
    rw [← h.v084743 hb ha hr, ← h.v084743 ha hb hr, w661912 a b]
  | trans e₁ _ ih₁ ih₂ => exact (ih₁ hl).trans (ih₂ fun x hx => hl x (e₁.mem_iff.2 hx))

def w355524 (x : ℕ → X) (p : X) : Prop := ∀ N i, ∃ K : Set X, w248633 K ∧ (∀ (a : ℝ≥0), ∀ y ∈ K, a • y ∈ K) ∧
  (∀ j ≤ N, j ≠ i → x j ∈ K) ∧ proj K (x i) = p

variable {x : ℕ → X} {p : X} {r : ℝ}

theorem w355524.v591684 (h : w355524 x p) (hr : ∀ i, w225675 (x i) ≤ r) (i : ℕ) : dist (x i) p ≤ r := by
  obtain ⟨K, hK, hs, -, e⟩ := h 0 i
  obtain ⟨y, hy⟩ := hK.ne
  exact e ▸ (w655158 hK (x i) (by simpa using hs 0 y hy)).trans (hr i)

theorem w355524.v463997 (h : w355524 x p) (hr : ∀ i, w225675 (x i) ≤ r) (n : ℕ) :
    dist (w901257 x n) p ^ 2 ≤ r ^ 2 / (n + 1) := by
  refine w474567 n (fun i _ => h.v591684 hr i) fun i _ => ?_
  obtain ⟨K, hK, -, hx, e⟩ := h i (i + 1)
  have := (w158376 hK (x (i + 1))).2 _ (w134811 hK.convex i fun j hj => hx j hj (by omega))
  rw [e] at this
  rw [dist_comm _ p, dist_comm p (x _), dist_comm _ (x _)]
  linarith

variable [Nonempty X]

private theorem v673867 (N : ℕ) : (∀ i ∈ Finset.range (N + 1), (0 : ℝ) ≤ 1 / (N + 1 : ℝ)) ∧
    ∑ _i ∈ Finset.range (N + 1), 1 / (N + 1 : ℝ) = 1 :=
  ⟨fun _ _ => by positivity, by simp; field_simp⟩

private theorem w355524.w528635 (h : w355524 x p) (hr : ∀ i, w225675 (x i) ≤ r) (N : ℕ) {i : ℕ} (hi : i ≤ N) :
    w530770 (x i) (w831868 (Finset.range (N + 1)) (fun _ => 1 / (N + 1 : ℝ)) x) ≤
      w530770 p (w831868 (Finset.range (N + 1)) (fun _ => 1 / (N + 1 : ℝ)) x) + 2 * r ^ 2 / (N + 1) := by
  obtain ⟨w₀, w₁⟩ := v673867 N
  obtain ⟨K, hK, hs, hx, e⟩ := h N i
  have hp : p ∈ K := e ▸ w441289 hK _
  set β := w831868 (Finset.range (N + 1)) (fun _ => 1 / (N + 1 : ℝ)) x
  set β' := w831868 (Finset.range (N + 1)) (fun _ => 1 / (N + 1 : ℝ)) (Function.update x i p)
  have mem : β' ∈ K := w273300 _ _ _ w₀ w₁ hK fun j hj => by
    by_cases hji : j = i
    · simpa [hji] using hp
    · simpa [hji] using hx j (by simpa [Nat.lt_succ_iff] using hj) hji
  have w305471 : dist β β' ≤ r / (N + 1) := by
    refine (w822073 _ _ _ w₀ w₁ _).trans ?_
    rw [Finset.sum_eq_single i (fun j _ hji => by simp [hji]) (by simp; omega), Function.update_self, mul_comm,
      mul_one_div]
    gcongr
    exact h.v591684 hr i
  have w951349 : w225675 p ≤ r := by
    have h₁ := w728317 hK hs (x i)
    rw [e] at h₁
    exact (le_of_sq_le_sq (by nlinarith [sq_nonneg (dist (x i) p)]) (w603083 _)).trans (hr i)
  have r₀ : 0 ≤ r := (w603083 _).trans w951349
  have h₁ := (w303733 hK hs (x i)).2 _ mem
  have h₂ := (w000746 (x i) β β').trans (mul_le_mul (hr i) w305471 dist_nonneg r₀)
  have h₃ := (w000746 p β' β).trans (mul_le_mul w951349 (dist_comm β β' ▸ w305471) dist_nonneg r₀)
  rw [e] at h₁
  have : 2 * r ^ 2 / (N + 1) = r * (r / (N + 1)) + r * (r / (N + 1)) := by ring
  linarith

theorem w355524.w014376 (h : w355524 x p) (hr : ∀ i, w225675 (x i) ≤ r) (N : ℕ) :
    dist (w831868 (Finset.range (N + 1)) (fun _ => 1 / (N + 1 : ℝ)) x) p ^ 2 ≤ 2 * r ^ 2 / (N + 1) := by
  obtain ⟨w₀, w₁⟩ := v673867 N
  obtain ⟨low, self⟩ := w142297 _ _ x w₀ w₁
  have const : ∀ c : ℝ, ∑ _i ∈ Finset.range (N + 1), 1 / (N + 1 : ℝ) * c = c := fun c => by
    rw [← Finset.sum_mul, w₁, one_mul]
  set β := w831868 (Finset.range (N + 1)) (fun _ => 1 / (N + 1 : ℝ)) x
  have h₁ : w225675 β ^ 2 ≤ w530770 p β + 2 * r ^ 2 / (N + 1) := by
    rw [← self, ← const (w530770 p β + _)]
    exact Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left
      (h.w528635 hr N (by simpa [Nat.lt_succ_iff] using hi)) (w₀ i hi)
  have h₂ : w225675 p ^ 2 ≤ w530770 β p := by
    refine le_trans (le_of_eq ?_) (low p)
    rw [← const (w225675 p ^ 2)]
    refine Finset.sum_congr rfl fun i _ => ?_
    obtain ⟨K, hK, hs, -, e⟩ := h N i
    rw [← e, (w303733 hK hs (x i)).1]
  rw [v758105, w044525 p β] at *
  linarith

theorem w355524.w009842 (h : w355524 x p) (hr : ∀ i, w225675 (x i) ≤ r) :
    Tendsto (fun N : ℕ => w831868 (Finset.range (N + 1)) (fun _ => 1 / (N + 1 : ℝ)) x) atTop (𝓝 p) := by
  have small : Tendsto (fun N : ℕ => √(2 * r ^ 2 / (N + 1))) atTop (𝓝 0) := by
    have := ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (2 * r ^ 2)).sqrt
    simpa [div_eq_mul_inv] using this
  exact tendsto_iff_dist_tendsto_zero.2
    (squeeze_zero (fun _ => dist_nonneg) (fun N => Real.le_sqrt_of_sq_le (h.w014376 hr N)) small)

end w357961.w080701.w046331
