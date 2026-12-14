module

public import P.M53316

@[expose] public section

open Filter Topology
open scoped BigOperators
noncomputable section
namespace w357961.v767560.w449347
variable {X : Type*} [MetricSpace X] [v767560 X]

theorem w158376 {K : Set X} (h : w248633 K) (x : X) :
    proj K x ∈ K ∧ ∀ y ∈ K, dist x (proj K x) ^ 2 + dist (proj K x) y ^ 2 ≤ dist x y ^ 2 :=
  (w615601 K x).choose_spec h

theorem w441289 {K : Set X} (h : w248633 K) (x : X) : proj K x ∈ K := (w158376 h x).1

theorem w655158 {K : Set X} (h : w248633 K) (x : X) {y : X} (hy : y ∈ K) : dist x (proj K x) ≤ dist x y := by
  refine (pow_le_pow_iff_left₀ dist_nonneg dist_nonneg two_ne_zero).1 ?_
  linarith [(w158376 h x).2 y hy, sq_nonneg (dist (proj K x) y)]

omit [v767560 X] in
theorem w481718 {x y : X} (h : dist x y ^ 2 ≤ 0) : x = y :=
  eq_of_dist_eq_zero (pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm h (sq_nonneg _)))

theorem w024543 {K : Set X} (h : w248633 K) {x p : X} (hp : p ∈ K) (hd : dist x p ≤ dist x (proj K x)) :
    p = proj K x := by
  refine (w481718 ?_).symm
  linarith [(w158376 h x).2 p hp, pow_le_pow_left₀ dist_nonneg hd 2]

theorem w999090 {K : Set X} (h : w248633 K) {x : X} (hx : x ∈ K) : proj K x = x :=
  (w024543 h hx (by rw [dist_self]; exact dist_nonneg)).symm

theorem w260704 {K K' : Set X} (h : w248633 K) (h' : w248633 K') (hs : K ⊆ K') {x : X}
    (hx : proj K' x ∈ K) : proj K x = proj K' x :=
  (w024543 h hx (w655158 h' x (hs (w441289 h x)))).symm

theorem w956773 {Y : Type*} [MetricSpace Y] [v767560 Y] {f : X → Y} (hf : Isometry f) {K : Set X}
    (h : w248633 K) : w248633 (f '' K) := by
  refine ⟨hf.isClosedEmbedding.isClosedMap K h.closed, ?_, h.ne.image f⟩
  rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ t ht
  exact ⟨w281695 x y t, h.convex x hx y hy t ht, w318740 hf x y ht⟩

theorem w179507 {Y : Type*} [MetricSpace Y] [v767560 Y] {f : X → Y} (hf : Isometry f) {K : Set X}
    (h : w248633 K) (x : X) : f (proj K x) = proj (f '' K) (f x) := by
  have h' := w956773 hf h
  refine w024543 h' ⟨_, w441289 h x, rfl⟩ ?_
  obtain ⟨y, hy, hy'⟩ := w441289 h' (f x)
  rw [← hy', hf.dist_eq, hf.dist_eq]
  exact w655158 h x hy

theorem w878416 {d r : ℝ} (hr : 0 ≤ r) (h : 2 * d ^ 2 ≤ 2 * d * r) : d ≤ r := by
  by_contra hlt
  have hlt := not_le.1 hlt
  nlinarith

theorem w576907 {K : Set X} (h : w248633 K) : LipschitzWith 1 (proj K) := by
  refine LipschitzWith.mk_one fun x y => w878416 dist_nonneg ?_
  have h₁ := (w158376 h x).2 _ (w441289 h y)
  have h₂ := (w158376 h y).2 _ (w441289 h x)
  have h₃ := w098123 x y (proj K x) (proj K y)
  rw [dist_comm (proj K y) (proj K x)] at h₂
  linarith

section Limits
variable {ι : Type*} [SemilatticeSup ι] [Nonempty ι]

theorem w844384 {p : ι → X} {a : ι → ℝ} {l : ℝ} (ha : Tendsto a atTop (𝓝 l))
    (h : ∀ N n, N ≤ n → dist (p n) (p N) ^ 2 ≤ |a n - a N|) : ∃ q, Tendsto p atTop (𝓝 q) := by
  refine cauchySeq_tendsto_of_complete (Metric.cauchySeq_iff'.2 fun ε hε => ?_)
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff'.1 ha.cauchySeq (ε ^ 2) (by positivity)
  refine ⟨N, fun n hn => (pow_lt_pow_iff_left₀ dist_nonneg hε.le two_ne_zero).1 ?_⟩
  exact (h N n hn).trans_lt (by simpa [Real.dist_eq] using hN n hn)

theorem w080162 {K : ι → Set X} (h : ∀ n, w248633 (K n)) (hK : Antitone K) {x : X} {r : ℝ}
    (hr : ∀ n, dist x (proj (K n) x) ≤ r) :
    ∃ q ∈ ⋂ n, K n, dist x q ≤ r ∧ Tendsto (fun n => proj (K n) x) atTop (𝓝 q) := by
  have hspec : ∀ N n, N ≤ n → dist x (proj (K N) x) ^ 2 + dist (proj (K N) x) (proj (K n) x) ^ 2 ≤
      dist x (proj (K n) x) ^ 2 := fun N n hn => (w158376 (h N) x).2 _ (hK hn (w441289 (h n) x))
  have hmono : Monotone fun n => dist x (proj (K n) x) ^ 2 := fun N n hn =>
    le_trans (le_add_of_nonneg_right (sq_nonneg _)) (hspec N n hn)
  have hbdd : BddAbove (Set.range fun n => dist x (proj (K n) x) ^ 2) :=
    ⟨r ^ 2, by rintro _ ⟨n, rfl⟩; exact pow_le_pow_left₀ dist_nonneg (hr n) 2⟩
  obtain ⟨q, hq⟩ := w844384 (p := fun n => proj (K n) x) (tendsto_atTop_ciSup hmono hbdd)
    fun N n hn => le_trans (by rw [dist_comm]; linarith [hspec N n hn]) (le_abs_self _)
  refine ⟨q, Set.mem_iInter.2 fun N => ?_, le_of_tendsto' (tendsto_const_nhds.dist hq) hr, hq⟩
  exact (h N).closed.mem_of_tendsto hq (eventually_atTop.2 ⟨N, fun n hn => hK hn (w441289 (h n) x)⟩)

theorem w019087 {K : ι → Set X} (h : ∀ n, w248633 (K n)) (hK : Antitone K)
    (ne : (⋂ n, K n).Nonempty) (x : X) :
    Tendsto (fun n => proj (K n) x) atTop (𝓝 (proj (⋂ n, K n) x)) := by
  have hc := w248633.v189769 h ne
  obtain ⟨q, hq, hd, ht⟩ := w080162 h hK (x := x) (r := dist x (proj (⋂ n, K n) x))
    fun n => w655158 (h n) x (Set.mem_iInter.1 (w441289 hc x) n)
  rwa [← w024543 hc hq hd]

theorem w100737 {K : ι → Set X} (h : ∀ n, w248633 (K n)) (hK : Monotone K) :
    w248633 (closure (⋃ n, K n)) := by
  refine ⟨isClosed_closure, w258758.v911682 fun y hy z hz t ht => ?_, Set.Nonempty.closure ?_⟩
  · obtain ⟨n, hn⟩ := Set.mem_iUnion.1 hy
    obtain ⟨k, hk⟩ := Set.mem_iUnion.1 hz
    exact Set.mem_iUnion.2 ⟨n ⊔ k, (h _).convex y (hK le_sup_left hn) z (hK le_sup_right hk) t ht⟩
  · obtain ⟨n⟩ := ‹Nonempty ι›
    exact (h n).ne.mono (Set.subset_iUnion K n)

theorem w240175 {K : ι → Set X} (h : ∀ n, w248633 (K n)) (hK : Monotone K) (x : X) :
    Tendsto (fun n => proj (K n) x) atTop (𝓝 (proj (closure (⋃ n, K n)) x)) := by
  have hc := w100737 h hK
  have hspec : ∀ N n, N ≤ n → dist x (proj (K n) x) ^ 2 + dist (proj (K n) x) (proj (K N) x) ^ 2 ≤
      dist x (proj (K N) x) ^ 2 := fun N n hn => (w158376 (h n) x).2 _ (hK hn (w441289 (h N) x))
  have hanti : Antitone fun n => dist x (proj (K n) x) ^ 2 := fun N n hn =>
    le_trans (le_add_of_nonneg_right (sq_nonneg _)) (hspec N n hn)
  have hbdd : BddBelow (Set.range fun n => dist x (proj (K n) x) ^ 2) :=
    ⟨0, by rintro _ ⟨n, rfl⟩; exact sq_nonneg _⟩
  obtain ⟨q, hq⟩ := w844384 (p := fun n => proj (K n) x) (tendsto_atTop_ciInf hanti hbdd)
    fun N n hn => le_trans (by linarith [hspec N n hn]) (neg_le_abs _)
  have w469301 : q ∈ closure (⋃ n, K n) :=
    mem_closure_of_tendsto hq (.of_forall fun n => Set.mem_iUnion.2 ⟨n, w441289 (h n) x⟩)
  have w752278 : (⋃ n, K n) ⊆ {y | dist x q ≤ dist x y} := fun y hy => by
    obtain ⟨N, hN⟩ := Set.mem_iUnion.1 hy
    exact le_of_tendsto (tendsto_const_nhds.dist hq)
      (eventually_atTop.2 ⟨N, fun n hn => w655158 (h n) x (hK hn hN)⟩)
  have w005232 : IsClosed {y | dist x q ≤ dist x y} := isClosed_le continuous_const (by fun_prop)
  rwa [← w024543 hc w469301 (closure_minimal w752278 w005232 (w441289 hc x))]

end Limits

end w357961.v767560.w449347
