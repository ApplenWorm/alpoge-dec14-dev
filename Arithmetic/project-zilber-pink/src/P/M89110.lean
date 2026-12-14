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

theorem w655158 {K : Set X} (h : w248633 K) (x : X) {y : X} (hy : y ∈ K) :
    dist x (proj K x) ≤ dist x y := by
  have := (w158376 h x).2 y hy
  exact (pow_le_pow_iff_left₀ dist_nonneg dist_nonneg two_ne_zero).1
    (by nlinarith [sq_nonneg (dist (proj K x) y)])

omit [v767560 X] in
theorem w481718 {x y : X} (h : dist x y ^ 2 ≤ 0) : x = y :=
  dist_le_zero.1 (by nlinarith [dist_nonneg (x := x) (y := y)])

theorem w024543 {K : Set X} (h : w248633 K) {x p : X} (hp : p ∈ K)
    (hd : dist x p ≤ dist x (proj K x)) :
    p = proj K x := by
  have h1 := (w158376 h x).2 p hp
  have h2 := pow_le_pow_left₀ dist_nonneg hd 2
  exact (w481718 (by linarith)).symm

theorem w999090 {K : Set X} (h : w248633 K) {x : X} (hx : x ∈ K) : proj K x = x :=
  (w024543 h hx (by rw [dist_self]; exact dist_nonneg)).symm

theorem w260704 {K K' : Set X} (h : w248633 K) (h' : w248633 K') (hs : K ⊆ K') {x : X}
    (hx : proj K' x ∈ K) : proj K x = proj K' x :=
  (w024543 h hx (w655158 h' x (hs (w441289 h x)))).symm

theorem w956773 {Y : Type*} [MetricSpace Y] [v767560 Y] {f : X → Y} (hf : Isometry f)
    {K : Set X} (h : w248633 K) : w248633 (f '' K) := by
  refine ⟨hf.isClosedEmbedding.isClosedMap K h.closed, ?_, h.ne.image f⟩
  rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ t ht
  rw [← w318740 hf a b ht]
  exact ⟨_, h.convex a ha b hb t ht, rfl⟩

theorem w179507 {Y : Type*} [MetricSpace Y] [v767560 Y] {f : X → Y} (hf : Isometry f)
    {K : Set X} (h : w248633 K) (x : X) : f (proj K x) = proj (f '' K) (f x) := by
  obtain ⟨z, hz, hfz⟩ := w441289 (w956773 hf h) (f x)
  refine w024543 (w956773 hf h) (Set.mem_image_of_mem f (w441289 h x)) ?_
  rw [← hfz, hf.dist_eq, hf.dist_eq]
  exact w655158 h x hz

theorem w878416 {d r : ℝ} (hr : 0 ≤ r) (h : 2 * d ^ 2 ≤ 2 * d * r) : d ≤ r := by
  nlinarith

theorem w576907 {K : Set X} (h : w248633 K) : LipschitzWith 1 (proj K) := by
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  have h1 := (w158376 h x).2 _ (w441289 h y)
  have h2 := (w158376 h y).2 _ (w441289 h x)
  have h3 := w098123 x y (proj K x) (proj K y)
  rw [dist_comm (proj K y) (proj K x)] at h2
  rw [NNReal.coe_one, one_mul]
  exact w878416 dist_nonneg (by linarith)

section Limits
variable {ι : Type*} [SemilatticeSup ι] [Nonempty ι]

theorem w844384 {p : ι → X} {a : ι → ℝ} {l : ℝ} (ha : Tendsto a atTop (𝓝 l))
    (h : ∀ N n, N ≤ n → dist (p n) (p N) ^ 2 ≤ |a n - a N|) :
    ∃ q, Tendsto p atTop (𝓝 q) := by
  refine cauchySeq_tendsto_of_complete (Metric.cauchySeq_iff'.2 fun ε hε => ?_)
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff'.1 ha.cauchySeq (ε ^ 2) (by positivity)
  refine ⟨N, fun n hn => lt_of_pow_lt_pow_left₀ 2 hε.le ?_⟩
  calc dist (p n) (p N) ^ 2 ≤ |a n - a N| := h N n hn
    _ < ε ^ 2 := by simpa [Real.dist_eq] using hN n hn

theorem w080162 {K : ι → Set X} (h : ∀ n, w248633 (K n)) (hK : Antitone K)
    {x : X} {r : ℝ} (hr : ∀ n, dist x (proj (K n) x) ≤ r) :
    ∃ q ∈ ⋂ n, K n, dist x q ≤ r ∧ Tendsto (fun n => proj (K n) x) atTop (𝓝 q) := by
  have hmem : ∀ N n, N ≤ n → proj (K n) x ∈ K N := fun N n hn => hK hn (w441289 (h n) x)
  have hmono : Monotone fun n => dist x (proj (K n) x) ^ 2 := fun N n hn =>
    pow_le_pow_left₀ dist_nonneg (w655158 (h N) x (hmem N n hn)) 2
  have hbdd : BddAbove (Set.range fun n => dist x (proj (K n) x) ^ 2) :=
    ⟨r ^ 2, by rintro _ ⟨n, rfl⟩; exact pow_le_pow_left₀ dist_nonneg (hr n) 2⟩
  obtain ⟨q, hq⟩ := w844384 (tendsto_atTop_ciSup hmono hbdd) fun N n hn => by
    have := (w158376 (h N) x).2 _ (hmem N n hn)
    show dist (proj (K n) x) (proj (K N) x) ^ 2 ≤
      |dist x (proj (K n) x) ^ 2 - dist x (proj (K N) x) ^ 2|
    rw [dist_comm (proj (K n) x)]
    exact le_trans (by linarith) (le_abs_self _)
  refine ⟨q, Set.mem_iInter.2 fun N => (h N).closed.mem_of_tendsto hq
    (eventually_atTop.2 ⟨N, fun n hn => hmem N n hn⟩), ?_, hq⟩
  exact le_of_tendsto (tendsto_const_nhds.dist hq) (Eventually.of_forall hr)

theorem w019087 {K : ι → Set X} (h : ∀ n, w248633 (K n)) (hK : Antitone K)
    (ne : (⋂ n, K n).Nonempty) (x : X) :
    Tendsto (fun n => proj (K n) x) atTop (𝓝 (proj (⋂ n, K n) x)) := by
  have hc := w248633.v189769 h ne
  obtain ⟨q, hq, hd, hlim⟩ := w080162 h hK (x := x)
    fun n => w655158 (h n) x (Set.mem_iInter.1 (w441289 hc x) n)
  rwa [← w024543 hc hq hd]

theorem w100737 {K : ι → Set X} (h : ∀ n, w248633 (K n)) (hK : Monotone K) :
    w248633 (closure (⋃ n, K n)) := by
  refine ⟨isClosed_closure, w258758.v911682 ?_, ?_⟩
  · rintro a ha b hb t ht
    obtain ⟨i, hi⟩ := Set.mem_iUnion.1 ha
    obtain ⟨j, hj⟩ := Set.mem_iUnion.1 hb
    exact Set.mem_iUnion.2
      ⟨i ⊔ j, (h _).convex a (hK le_sup_left hi) b (hK le_sup_right hj) t ht⟩
  · obtain ⟨i⟩ := ‹Nonempty ι›
    exact ((h i).ne.mono (Set.subset_iUnion K i)).mono subset_closure

theorem w240175 {K : ι → Set X} (h : ∀ n, w248633 (K n)) (hK : Monotone K) (x : X) :
    Tendsto (fun n => proj (K n) x) atTop (𝓝 (proj (closure (⋃ n, K n)) x)) := by
  have hc := w100737 h hK
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hU : IsOpen {z : X | dist x z ^ 2 <
      dist x (proj (closure (⋃ n, K n)) x) ^ 2 + ε ^ 2} :=
    isOpen_lt ((continuous_const.dist continuous_id).pow 2) continuous_const
  obtain ⟨z, w453528, hz⟩ := mem_closure_iff.1 (w441289 hc x) _ hU
    (lt_add_of_pos_right _ (pow_pos hε 2))
  obtain ⟨m, hm⟩ := Set.mem_iUnion.1 hz
  refine ⟨m, fun n hn => ?_⟩
  have h1 := pow_le_pow_left₀ dist_nonneg (w655158 (h n) x (hK hn hm)) 2
  have h2 := (w158376 hc x).2 _ (subset_closure (Set.mem_iUnion.2 ⟨n, w441289 (h n) x⟩))
  have h3 : dist x z ^ 2 < dist x (proj (closure (⋃ n, K n)) x) ^ 2 + ε ^ 2 := w453528
  rw [dist_comm]
  exact lt_of_pow_lt_pow_left₀ 2 hε.le (by linarith)

end Limits

end w357961.v767560.w449347
