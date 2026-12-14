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
  set q := proj (closure D) u
  have hq := w158376 hC u
  rw [← hL.closure_eq, Metric.mem_closure_iff]; intro ε hε
  have hn : {z | dist u z ^ 2 < dist u q ^ 2 + ε ^ 2} ∈ 𝓝 q :=
    (isOpen_lt ((continuous_const.dist continuous_id).pow 2) continuous_const).mem_nhds
      (lt_add_of_pos_right _ (pow_pos hε 2))
  obtain ⟨y, hy, w492350⟩ := mem_closure_iff_nhds.1 hq.1 _ hn
  obtain ⟨y', w733573, w842990, hle⟩ := h y w492350
  refine ⟨y', w842990, lt_of_pow_lt_pow_left₀ 2 hε.le ?_⟩
  have hy2 : dist u y ^ 2 < dist u q ^ 2 + ε ^ 2 := hy
  linarith [hq.2 y' (subset_closure w733573), pow_le_pow_left₀ dist_nonneg hle 2]
end Space
variable {X : Type} [MetricSpace X] [w903466 X] [v767560 X]
theorem w728317 {K : Set X} (h : w248633 K) (hs : ∀ (a : ℝ≥0), ∀ x ∈ K, a • x ∈ K) (z : X) :
    dist z (proj K z) ^ 2 = w225675 z ^ 2 - w225675 (proj K z) ^ 2 := by
  linarith [v758105 z (proj K z), (w303733 h hs z).1]
theorem w821314 {K : Set X} (h0 : (0 : X) ∈ K) (hb : ∀ x ∈ K, ∀ y ∈ K, x ⊞₂ y ∈ K) {l : List X}
    (hl : ∀ x ∈ l, x ∈ K) : l.foldr (· ⊞₂ ·) 0 ∈ K := by
  induction l with
  | nil => exact h0
  | cons a t ih => exact hb a (hl a (by simp)) _ (ih fun x hx => hl x (by simp [hx]))
private theorem w983550 {K : Set X} (h : w062227 K) {z : X} (hz : z ∈ K) :
    ∀ {l : List X}, (∀ x ∈ l, x ∈ K) → w530770 z (l.foldr (· ⊞₂ ·) 0) = (l.map (w530770 z)).sum
  | [], _ => by simp
  | a :: t, hl => by
    have ht : ∀ x ∈ t, x ∈ K := fun x hx => hl x (by simp [hx])
    rw [List.foldr_cons, h.add _ (hl a (by simp)) _ (w821314 h.zero h.box ht) _ hz,
      w983550 h hz ht, List.map_cons, List.sum_cons]
theorem w092999 {K : Set X} (h : w062227 K) {l l' : List X} (e : l.Perm l')
    (hl : ∀ x ∈ l, x ∈ K) : l.foldr (· ⊞₂ ·) 0 = l'.foldr (· ⊞₂ ·) 0 := by
  have hl' : ∀ x ∈ l', x ∈ K := fun x hx => hl x (e.mem_iff.2 hx)
  set a := l.foldr (· ⊞₂ ·) 0; set b := l'.foldr (· ⊞₂ ·) 0
  have hs : ∀ z ∈ K, w530770 z a = w530770 z b := fun z hz => by
    rw [w983550 h hz hl, w983550 h hz hl', (e.map _).sum_eq]
  have ha := hs a (w821314 h.zero h.box hl); have hb := hs b (w821314 h.zero h.box hl')
  simp only [w530770, dist_self, dist_comm b a] at ha hb
  exact dist_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (by linarith))
def w355524 (x : ℕ → X) (p : X) : Prop := ∀ N i, ∃ K : Set X, w248633 K ∧
  (∀ (a : ℝ≥0), ∀ y ∈ K, a • y ∈ K) ∧ (∀ j ≤ N, j ≠ i → x j ∈ K) ∧ proj K (x i) = p
variable {x : ℕ → X} {p : X} {r : ℝ}
theorem w355524.v591684 (h : w355524 x p) (hr : ∀ i, w225675 (x i) ≤ r) (i : ℕ) : dist (x i) p ≤ r := by
  obtain ⟨K, hK, hs, -, hp⟩ := h i i
  have h' := hp ▸ w728317 hK hs (x i)
  nlinarith [hr i, sq_nonneg (w225675 p), dist_nonneg (x := x i) (y := p), w603083 (x i)]
theorem w355524.v463997 (h : w355524 x p) (hr : ∀ i, w225675 (x i) ≤ r) (n : ℕ) :
    dist (w901257 x n) p ^ 2 ≤ r ^ 2 / (n + 1) := by
  refine w474567 n (fun i _ => h.v591684 hr i) fun i _ => ?_
  obtain ⟨K, hK, -, hmem, hp⟩ := h (i + 1) (i + 1)
  have h' := hp ▸ (w158376 hK (x (i + 1))).2 _
    (w134811 (n := i) hK.convex fun j hj => hmem j (by omega) (by omega))
  simp only [dist_comm] at h' ⊢
  linarith
variable [Nonempty X]
private abbrev w323816 (N : ℕ) (y : ℕ → X) : X :=
  w831868 (Finset.range (N + 1)) (fun _ => 1 / (N + 1 : ℝ)) y
private theorem w355524.w488959 (h : w355524 x p) (hr : ∀ i, w225675 (x i) ≤ r) (N : ℕ) {i : ℕ} (hi : i ≤ N)
    (w579066 : ∀ j ∈ Finset.range (N + 1), (0 : ℝ) ≤ 1 / (N + 1 : ℝ))
    (w247127 : ∑ _j ∈ Finset.range (N + 1), 1 / (N + 1 : ℝ) = 1) :
    w530770 (x i) (w323816 N x) ≤ w530770 p (w323816 N x) + r ^ 2 / (N + 1) := by
  obtain ⟨K, hK, hs, hmem, e⟩ := h N i
  have hy := w273300 _ _ (Function.update x i p) w579066 w247127 hK fun j hj => by
    by_cases hji : j = i
    · subst hji; simpa [← e] using w441289 hK (x j)
    · simpa [hji] using hmem j (by simp at hj; omega) hji
  have hd := w822073 _ _ x w579066 w247127 (Function.update x i p)
  rw [Finset.sum_eq_single i (fun j _ hj => by simp [hj]) (by simp; omega),
    Function.update_self] at hd
  have hpi := e ▸ (w303733 hK hs (x i)).2 _ hy
  have hm := mul_le_mul (h.v591684 hr i) (hd.trans (mul_le_mul_of_nonneg_left (h.v591684 hr i)
    (by positivity))) dist_nonneg ((w603083 _).trans (hr 0))
  have : r * (1 / (N + 1) * r) = r ^ 2 / (N + 1) := by ring
  linarith [w097848 (x i) p (w323816 N x) (w323816 N (Function.update x i p))]
theorem w355524.w014376 (h : w355524 x p) (hr : ∀ i, w225675 (x i) ≤ r) (N : ℕ) :
    dist (w831868 (Finset.range (N + 1)) (fun _ => 1 / (N + 1 : ℝ)) x) p ^ 2 ≤
      2 * r ^ 2 / (N + 1) := by
  have w579066 : ∀ j ∈ Finset.range (N + 1), (0 : ℝ) ≤ 1 / (N + 1 : ℝ) := fun _ _ => by positivity
  have w247127 : ∑ _j ∈ Finset.range (N + 1), 1 / (N + 1 : ℝ) = 1 := by simp; field_simp
  obtain ⟨lo, hb⟩ := w142297 _ _ x w579066 w247127
  set β := w831868 (Finset.range (N + 1)) (fun _ => 1 / (N + 1 : ℝ)) x
  have avg : ∀ c : ℝ, ∑ _i ∈ Finset.range (N + 1), 1 / (N + 1 : ℝ) * c = c := fun c => by
    rw [← Finset.sum_mul, w247127, one_mul]
  have up : w225675 β ^ 2 ≤ w530770 p β + r ^ 2 / (N + 1) := hb ▸ avg (w530770 p β + _) ▸ Finset.sum_le_sum
    fun i hi => mul_le_mul_of_nonneg_left (h.w488959 hr N (by simp at hi; omega) w579066 w247127) (w579066 i hi)
  have down : w225675 p ^ 2 ≤ w530770 β p := le_trans (le_of_eq (avg (w225675 p ^ 2) ▸ Finset.sum_congr rfl
    fun i _ => by obtain ⟨K, hK, hs, -, e⟩ := h N i; rw [← e, (w303733 hK hs (x i)).1])) (lo p)
  have w367731 : 0 ≤ r ^ 2 / (N + 1) := by positivity
  rw [v758105, w044525 p β] at *
  linarith [show 2 * r ^ 2 / (N + 1) = 2 * (r ^ 2 / (N + 1)) by ring]
theorem w355524.w009842 (h : w355524 x p) (hr : ∀ i, w225675 (x i) ≤ r) :
    Tendsto (fun N : ℕ => w831868 (Finset.range (N + 1)) (fun _ => 1 / (N + 1 : ℝ)) x) atTop
      (𝓝 p) := by
  refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg)
    (fun N => Real.le_sqrt_of_sq_le (h.w014376 hr N)) ?_)
  have := ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (2 * r ^ 2)).sqrt
  simpa [div_eq_mul_inv] using this
end w357961.w080701.w046331
