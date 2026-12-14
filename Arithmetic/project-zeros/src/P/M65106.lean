module

public import P.M90368

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace w357961.w080701
open w903466 v767560

section Cone
variable {X Y : Type*} [MetricSpace X] [w903466 X] [v767560 X] [MetricSpace Y] [w903466 Y]
  [v767560 Y]
def w055719 (x : ℕ → X) : Prop :=
  ∀ i j, ∃ f : X → X, Isometry f ∧ (∀ (c : ℝ≥0) y, f (c • y) = c • f y) ∧
    ∀ n, f (x n) = x (Equiv.swap i j n)
def v042171 (x : ℕ → X) : X := haveI : Nonempty X := ⟨0⟩; limUnder atTop (w901257 x)
def w169990 (x : ℕ → X) : ℕ → X
  | 0 => 0
  | n + 1 => w169990 x n ⊞₂ x n
theorem w889522 (x : ℕ → X) (n : ℕ) : w169990 x n = w502595 x n := by
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg (· ⊞₂ x n) ih
theorem w188964 (x : ℕ → X) (n : ℕ) :
    w169990 x (n + 1) = ((n : ℝ≥0) + 1) • w901257 x n := by
  rw [w889522, w629692, smul_smul, mul_inv_cancel₀ (by positivity), one_smul]
theorem w778921 (x : ℕ → X) (n : ℕ) (ξ : X) :
    ∑ i ∈ Finset.range n, w530770 (x i) ξ ≤ w530770 (w169990 x n) ξ := by
  simpa only [w044525 ξ, w889522] using w172238 ξ x n
variable {x : ℕ → X}

private structure w308118 (x : ℕ → X) (p : X) : Prop where
  dist_eq : ∀ i, dist p (x i) = dist p (x 0)
  var : ∀ y r, (∀ᶠ i in atTop, dist y (x i) ≤ r) → dist y p ^ 2 + dist p (x 0) ^ 2 ≤ r ^ 2

omit [v767560 X] in
private theorem w663361 {f : X → X} (hs : ∀ (c : ℝ≥0) y, f (c • y) = c • f y) :
    f 0 = 0 := by
  simpa using hs 0 0
omit [v767560 X] in
theorem w055719.w362796 (h : w055719 x) (i : ℕ) : w225675 (x i) = w225675 (x 0) := by
  obtain ⟨f, hf, hs, hx⟩ := h 0 i
  simpa [w225675, hx, w663361 hs] using hf.dist_eq (x 0) 0
omit [w903466 X] [v767560 X] in
private theorem w315562 {f : X → X} (hf : Isometry f) {i j : ℕ}
    (hx : ∀ n, f (x n) = x (Equiv.swap i j n))
    {y : X} (hy : f y = y) : dist y (x i) = dist y (x j) := by
  simpa [hy, hx] using (hf.dist_eq y (x i)).symm
private def w199037 (x : ℕ → X) (n : ℕ) : X :=
  haveI : Nonempty X := ⟨0⟩; w831868 (Finset.range (n + 1)) (fun _ => 1 / ((n : ℝ) + 1)) x

private theorem w723024 (n : ℕ) : ∑ _i ∈ Finset.range (n + 1), 1 / ((n : ℝ) + 1) = 1 := by
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; field_simp
private theorem w055719.w463186 (h : w055719 x) {n i : ℕ} (hi : i ≤ n) :
    dist (w199037 x n) (x i) = dist (w199037 x n) (x 0) := by
  obtain ⟨f, hf, hs, hx⟩ := h i 0
  refine w315562 hf hx ?_
  haveI : Nonempty X := ⟨0⟩
  have w : ∀ k ∈ Finset.range (n + 1), (0 : ℝ) ≤ 1 / ((n : ℝ) + 1) := fun _ _ => by positivity
  rw [w199037, w864220 _ _ _ w (w723024 n) hf]
  simp only [hx]
  exact w847686 _ _ x w (w723024 n) _ (Equiv.swap i 0) fun k => by
    simp only [Finset.mem_range, Equiv.swap_apply_def]; split_ifs <;> omega
private theorem w055719.w820402 (h : w055719 x) (n : ℕ) (y : X) :
    dist y (w199037 x n) ^ 2 + dist (w199037 x n) (x 0) ^ 2 ≤
    1 / ((n : ℝ) + 1) * ∑ i ∈ Finset.range (n + 1), dist y (x i) ^ 2 := by
  haveI : Nonempty X := ⟨0⟩
  have hs : dist y (w199037 x n) ^ 2 +
      ∑ i ∈ Finset.range (n + 1), 1 / ((n : ℝ) + 1) * dist (w199037 x n) (x i) ^ 2 ≤ _ :=
    w783880 _ _ x (fun _ _ => by positivity) (w723024 n) y
  rw [Finset.sum_congr rfl fun i hi => congrArg (fun d => 1 / ((n : ℝ) + 1) * d ^ 2)
    (h.w463186 (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi))), ← Finset.sum_mul, w723024,
    one_mul] at hs
  rwa [Finset.mul_sum]
private theorem w055719.w589202 (h : w055719 x) (n : ℕ) {y : X} {r : ℝ}
    (hy : ∀ i ≤ n, dist y (x i) = r) :
    dist y (w199037 x n) ^ 2 + dist (w199037 x n) (x 0) ^ 2 ≤ r ^ 2 := by
  have := h.w820402 n y
  rw [Finset.sum_congr rfl fun i hi =>
    congrArg (· ^ 2) (hy i (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi))), Finset.sum_const,
    Finset.card_range, nsmul_eq_mul] at this
  convert this using 1; push_cast; field_simp
private theorem w055719.w459668 (h : w055719 x) : CauchySeq (w199037 x) := by
  have key : ∀ n m, n ≤ m →
      dist (w199037 x m) (w199037 x n) ^ 2 + dist (w199037 x n) (x 0) ^ 2 ≤ dist (w199037 x m) (x 0) ^ 2 :=
    fun n m hnm => h.w589202 n fun i hi => h.w463186 (hi.trans hnm)
  have hbdd : BddAbove (Set.range fun n => dist (w199037 x n) (x 0) ^ 2) :=
    ⟨w225675 (x 0) ^ 2, by
      rintro _ ⟨n, rfl⟩
      have := h.w589202 n (y := 0) fun i _ => (dist_comm _ _).trans (h.w362796 i)
      nlinarith [sq_nonneg (dist 0 (w199037 x n))]⟩
  have ht := tendsto_atTop_ciSup (monotone_nat_of_le_succ fun n => by
    nlinarith [key n (n + 1) n.le_succ]) hbdd
  refine Metric.cauchySeq_iff'.2 fun ε hε => ?_
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 ht (ε ^ 2) (by positivity)
  refine ⟨N, fun n hn => ?_⟩
  have := key N n hn
  have := le_ciSup hbdd n
  have h2 := hN N le_rfl
  rw [Real.dist_eq, abs_lt] at h2
  exact lt_of_pow_lt_pow_left₀ 2 hε.le (by linarith)
private theorem w055719.w898610 (h : w055719 x) : ∃ p, w308118 x p := by
  obtain ⟨p, hp⟩ := cauchySeq_tendsto_of_complete h.w459668
  refine ⟨p, fun i => tendsto_nhds_unique (hp.dist tendsto_const_nhds)
    ((hp.dist tendsto_const_nhds).congr' ?_), fun y r hy => ?_⟩
  · filter_upwards [eventually_ge_atTop i] with n hn using (h.w463186 hn).symm
  obtain ⟨N, hN⟩ := eventually_atTop.1 hy
  have hu : Tendsto (fun i => if i < N then dist y (x i) ^ 2 else r ^ 2) atTop (𝓝 (r ^ 2)) :=
    tendsto_const_nhds.congr' (eventually_atTop.2 ⟨N, fun i hi => by simp [not_lt.2 hi]⟩)
  refine le_of_tendsto_of_tendsto
    (((tendsto_const_nhds.dist hp).pow 2).add ((hp.dist tendsto_const_nhds).pow 2))
    (hu.cesaro.comp (tendsto_add_atTop_nat 1)) (.of_forall fun n => (h.w820402 n y).trans ?_)
  simp only [Function.comp_apply, Nat.cast_succ, one_div]
  gcongr with i
  split_ifs with hi
  · rfl
  · exact pow_le_pow_left₀ dist_nonneg (hN i (not_lt.1 hi)) 2
omit [w903466 X] [v767560 X] in
private theorem w308118.w350682 {p y : X} (hp : w308118 x p)
    (hy : ∀ᶠ i in atTop, dist y (x i) ≤ dist p (x 0)) : y = p := by
  have := hp.var y _ hy
  exact dist_le_zero.1 (by nlinarith [@dist_nonneg _ _ y p])
omit [w903466 X] [v767560 X] in
private theorem w308118.v144756 {p : X} (hp : w308118 x p) {f : X → X} (hf : Isometry f)
    (hx : ∀ᶠ i in atTop, f (x i) = x i) : f p = p :=
  hp.w350682 (hx.mono fun i hi => by rw [← hi, hf.dist_eq, hp.dist_eq])
private theorem w308118.w793226 {p : X} (hp : w308118 x p) (h : w055719 x) (n : ℕ) :
    dist (w901257 x n) p ^ 2 ≤ dist p (x 0) ^ 2 / (n + 1) := by
  refine w474567 n (fun i _ => by rw [dist_comm, hp.dist_eq]) fun i _ => ?_
  rw [hp.dist_eq]
  refine hp.var _ _ ((eventually_gt_atTop (i + 1)).mono fun j hj => ?_)
  obtain ⟨f, hf, hs, hx⟩ := h j (i + 1)
  refine (w315562 hf hx ?_).le
  rw [w724632 hf]
  exact dist_le_zero.1 (w042361 (r := 0) i fun k hk => by
    simp [hx, Equiv.swap_apply_of_ne_of_ne (show k ≠ j by omega) (show k ≠ i + 1 by omega)])
private theorem w308118.v840176 {p : X} (hp : w308118 x p) (h : w055719 x) :
    Tendsto (w901257 x) atTop (𝓝 p) := by
  have := (squeeze_zero (fun n => sq_nonneg _) (fun n => (hp.w793226 h n).trans_eq
    (div_eq_mul_one_div _ _)) (by
      simpa using tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (dist p (x 0) ^ 2))).sqrt
  exact tendsto_iff_dist_tendsto_zero.2 (by simpa [Real.sqrt_sq dist_nonneg] using this)
private theorem w055719.w233403 (h : w055719 x) : w308118 x (v042171 x) := by
  obtain ⟨p, hp⟩ := h.w898610
  rwa [show v042171 x = p from (hp.v840176 h).limUnder_eq]
theorem w055719.w793226 (h : w055719 x) (n : ℕ) :
    dist (w901257 x n) (v042171 x) ^ 2 ≤ dist (x 0) (v042171 x) ^ 2 / (n + 1) := by
  rw [dist_comm (x 0)]; exact h.w233403.w793226 h n
theorem w055719.v840176 (h : w055719 x) : Tendsto (w901257 x) atTop (𝓝 (v042171 x)) :=
  h.w233403.v840176 h
theorem w055719.w010471 (h : w055719 x) {f : X → X} (hf : Isometry f)
    (hx : ∀ᶠ i in atTop, f (x i) = x i) :
    f (v042171 x) = v042171 x :=
  h.w233403.v144756 hf hx
theorem w055719.w150923 (h : w055719 x) {f : X → X} (hf : Isometry f) {i j : ℕ}
    (hx : ∀ n, f (x n) = x (Equiv.swap i j n)) : f (v042171 x) = v042171 x :=
  h.w010471 hf ((eventually_gt_atTop (i + j)).mono fun n hn => by
    rw [hx, Equiv.swap_apply_of_ne_of_ne (by omega) (by omega)])
theorem w055719.w434175 (h : w055719 x) (i : ℕ) : w530770 (x i) (v042171 x) = w225675 (v042171 x) ^ 2 := by
  have key : ∀ a : ℝ≥0, dist (a • v042171 x) (v042171 x) ^ 2 + dist (v042171 x) (x 0) ^ 2 ≤
      dist (a • v042171 x) (x 0) ^ 2 := fun a =>
    h.w233403.var _ _ (.of_forall fun k => by
      obtain ⟨f, hf, hs, hx⟩ := h 0 k
      exact (w315562 hf hx (by rw [hs, h.w150923 hf hx])).ge)
  have e : w530770 (x i) (v042171 x) = w530770 (x 0) (v042171 x) := by
    simp only [w530770, h.w362796 i, dist_comm (x i), h.w233403.dist_eq i, dist_comm (x 0)]
  have w450000 := key 0
  have w475049 := key 2
  simp only [v758105, w889675, w126598, w206583, w903466.v720974, w986523,
    w468558] at w450000 w475049
  rw [e, w044525]
  push_cast at w450000 w475049
  ring_nf at w450000 w475049 ⊢
  linarith
theorem w055719.w367057 (h : w055719 x) (i : ℕ) :
    dist (x i) (v042171 x) ^ 2 = w225675 (x 0) ^ 2 - w225675 (v042171 x) ^ 2 := by
  rw [v758105, h.w434175 i, h.w362796 i]; ring
theorem w055719.w437044 (h : w055719 x) : w225675 (v042171 x) ≤ w225675 (x 0) := by
  nlinarith [h.w367057 0, sq_nonneg (dist (x 0) (v042171 x)), w603083 (v042171 x), w603083 (x 0)]
theorem w055719.w672785 (h : w055719 x) {C : Set X} (hC : w248633 C) (hx : ∀ᶠ i in atTop, x i ∈ C) :
    v042171 x ∈ C := by
  have hq := w158376 hC (v042171 x)
  rw [← h.w233403.w350682 (y := proj C (v042171 x)) (hx.mono fun i hi => by
    rw [← h.w233403.dist_eq i]
    nlinarith [hq.2 _ hi, sq_nonneg (dist (v042171 x) (proj C (v042171 x))),
      @dist_nonneg _ _ (proj C (v042171 x)) (x i), @dist_nonneg _ _ (v042171 x) (x i)])]
  exact hq.1
theorem w517804 {ξ : X} {t : ℝ} (ne : ∃ z, t ≤ w530770 z ξ) : w248633 {z | t ≤ w530770 z ξ} := by
  refine ⟨isClosed_le continuous_const (by unfold w530770 w225675; fun_prop), fun u hu v w573381 s hs => ?_, ne⟩
  have := w135531 ξ u v s hs
  simp only [Set.mem_setOf_eq, w044525 _ ξ] at hu w573381 ⊢
  nlinarith [mul_nonneg (sub_nonneg.2 hs.2) (sub_nonneg.2 hu), mul_nonneg hs.1 (sub_nonneg.2 w573381)]
theorem w055719.w609809 (h : w055719 x) {ξ : X} {t : ℝ} (ht : ∀ᶠ i in atTop, t ≤ w530770 (x i) ξ) :
    t ≤ w530770 (v042171 x) ξ :=
  h.w672785 (w517804 (let ⟨i, hi⟩ := ht.exists; ⟨x i, hi⟩)) ht
theorem w055719.w732221 (h : w055719 x) (ι : ℕ ↪ ℕ) : w055719 (x ∘ ι) ∧ v042171 (x ∘ ι) = v042171 x := by
  have h' : w055719 (x ∘ ι) := fun i j => (h (ι i) (ι j)).imp fun f ⟨hf, hs, hx⟩ =>
    ⟨hf, hs, fun n => by simp [hx, ι.injective.map_swap]⟩
  refine ⟨h', ?_⟩
  have hι := ι.injective.nat_tendsto_atTop
  have v1 := h'.w233403.var (v042171 x) _ (.of_forall fun i => (h.w233403.dist_eq (ι i)).le)
  have v2 := h.w233403.var (v042171 (x ∘ ι)) _ (.of_forall fun j => by
    obtain ⟨f, hf, hs, hx⟩ := h j (ι 0)
    refine (w315562 hf hx (h'.w233403.v144756 hf ?_)).le
    filter_upwards [hι.eventually_gt_atTop j, hι.eventually_gt_atTop (ι 0)] with n h1 h2
    simp only [Function.comp_apply, hx, Equiv.swap_apply_of_ne_of_ne h1.ne' h2.ne'])
  simp only [Function.comp_apply, dist_comm (v042171 x)] at v1 v2
  exact dist_le_zero.1 (by nlinarith [@dist_nonneg _ _ (v042171 (x ∘ ι)) (v042171 x)])
theorem w055719.w342096 (h : w055719 x) {f : X → Y} (hf : Isometry f) : f (v042171 x) = v042171 (f ∘ x) :=
  (((hf.continuous.tendsto _).comp h.v840176).congr fun n => w724632 hf x n).limUnder_eq.symm
theorem w616788 {ξ : X} {C t : ℝ} (h : ∀ n, w225675 (w169990 x n) ^ 2 ≤ C * n)
    (ht : ∀ i, t ≤ w530770 (x i) ξ) :
    t ≤ 0 := by
  by_contra! hpos
  obtain ⟨n, hn⟩ := exists_nat_gt (C * w225675 ξ ^ 2 / t ^ 2)
  have h2 : ∑ i ∈ Finset.range (n + 1), t ≤ _ := Finset.sum_le_sum fun i _ => ht i
  have h3 := abs_le.1 (w248048 (w169990 x (n + 1)) ξ)
  have h4 := h (n + 1)
  rw [div_lt_iff₀ (by positivity)] at hn
  simp at h2 h4
  nlinarith [mul_self_le_mul_self (by positivity) (h2.trans (w778921 x (n + 1) ξ)),
    sq_le_sq' h3.1 h3.2, mul_le_mul_of_nonneg_right h4 (sq_nonneg (w225675 ξ)),
    mul_lt_mul_of_pos_left hn (by positivity : (0 : ℝ) < n + 1)]

private theorem w055719.w303535 (h : w055719 x) (r : ℝ≥0) {y : ℕ → X}
    (hyi : ∀ i, y i = r • v042171 x ⊞₂ x i) : w055719 y ∧ v042171 y = (r + 1) • v042171 x := by
  have hy : w055719 y := fun i j => (h i j).imp fun f ⟨hf, hs, hx⟩ => ⟨hf, hs, fun n => by
    rw [hyi, hyi, w191633 hf.lipschitz hs (hf.dist_eq _ _), hs, h.w150923 hf hx, hx]⟩
  refine ⟨hy, ?_⟩
  have two : ∀ z : X, (r + 1) • z = r • z ⊞₂ z := fun z => by rw [← w224828, one_smul]
  have ne : (r + 1 : ℝ≥0) ≠ 0 := by positivity
  have v := hy.w233403.var ((r + 1) • v042171 x) (dist (v042171 x) (x 0)) (.of_forall fun k => by
    rw [two, hyi]
    exact (w933315 _ _ _ _).trans_eq (by rw [dist_self, zero_add, h.w233403.dist_eq]))
  have n0 : dist (v042171 y) (y 0) ≤ dist (v042171 x) (x 0) := by
    nlinarith [sq_nonneg (dist ((r + 1) • v042171 x) (v042171 y)), @dist_nonneg _ _ (v042171 y) (y 0),
      @dist_nonneg _ _ (v042171 x) (x 0)]
  have back : (r + 1)⁻¹ • v042171 y = v042171 x := h.w233403.w350682 (.of_forall fun i => by
    refine le_of_mul_le_mul_left ?_ (by positivity : (0 : ℝ) < (r + 1 : ℝ≥0))
    rw [← w903466.v039638, smul_inv_smul₀ ne]
    have e2 := w933315 (r • v042171 x) (x i) (r • x i) (x i)
    rw [← two, dist_self, add_zero, w903466.v039638, h.w233403.dist_eq, ← hyi] at e2
    push_cast
    linarith [dist_triangle (v042171 y) (y i) ((r + 1) • x i), hy.w233403.dist_eq i])
  rw [← back, smul_inv_smul₀ ne]
private theorem w834096 (b y : X) (r : ℝ≥0) : w530770 b (r • b ⊞₂ y) = r * w225675 b ^ 2 + w530770 b y := by
  have l := w828581 b (r • b) y
  have u1 := w828581 (r • b ⊞₂ y) (r • b) y
  have w780697 := w828581 y (r • b) y
  rw [w206583, w909958, w889675, w126598, w659468, w044525 (r • b ⊞₂ y) b,
    w044525 (r • b ⊞₂ y) y] at u1
  rw [w659468, w206583, w044525 y b] at w780697
  rw [w659468, w206583] at l
  rcases eq_zero_or_pos r with h0 | hpos
  · subst h0; simp
  · nlinarith [NNReal.coe_pos.2 hpos]
private theorem w910818 (b u : X) (r : ℝ≥0) :
    dist (r • b ⊞₂ u) ((r + 1) • b) ^ 2 = w225675 u ^ 2 + w225675 b ^ 2 - 2 * w530770 b u := by
  rw [v758105, w909958, w889675, w889675, w126598, w659468,
    w044525 (r • b ⊞₂ u), w834096]
  push_cast; ring
private theorem w055719.w173205 (h : w055719 x) {n : ℕ} {y : X}
    (hy : ∀ᶠ j in atTop, ∀ f : X → X, Isometry f → (∀ (c : ℝ≥0) y, f (c • y) = c • f y) →
      (∀ k, f (x k) = x (Equiv.swap j n k)) → f y = y) (r : ℝ≥0) :
    w225675 (x n) ^ 2 + w225675 y ^ 2 - 2 * w530770 y (v042171 x) ≤
      dist (r • v042171 x ⊞₂ x n) (r • v042171 x ⊞₂ y) ^ 2 := by
  obtain ⟨hY, hq⟩ := h.w303535 r (y := fun i => r • v042171 x ⊞₂ x i) fun _ => rfl
  have v := (hq ▸ hY.w233403).var (r • v042171 x ⊞₂ y) _ (hy.mono fun j hj => by
    obtain ⟨f, hf, hs, hx⟩ := h j n
    simpa [w191633 hf.lipschitz hs (hf.dist_eq _ _), hs, h.w150923 hf hx, hj f hf hs hx, hx] using
      (hf.dist_eq (r • v042171 x ⊞₂ y) (r • v042171 x ⊞₂ x n)).le)
  beta_reduce at v
  rw [dist_comm ((r + 1) • v042171 x), w910818, w910818] at v
  rw [dist_comm (r • v042171 x ⊞₂ x n), h.w362796 n, w044525 y]
  linarith [w044525 (x 0) (v042171 x), h.w434175 0]
omit [w903466 X] [w903466 Y] in
private theorem w745464 {c : X → Y} (hc : LipschitzWith 1 c) (u v : X) :
    dist (c (mid u v)) (mid (c u) (c v)) ^ 2 ≤ (dist u v ^ 2 - dist (c u) (c v) ^ 2) / 4 := by
  have ht : (1 / 2 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by norm_num
  have hm : dist u (mid u v) = 1 / 2 * dist u v := w525881 u v ht
  have hm' : dist (mid u v) v = (1 - 1 / 2) * dist u v := w038080 u v ht
  have hu := hc.dist_le_mul (mid u v) u
  have w573381 := hc.dist_le_mul (mid u v) v
  rw [dist_comm (mid u v) u, NNReal.coe_one, one_mul, hm] at hu
  rw [NNReal.coe_one, one_mul, hm'] at w573381
  nlinarith [w283495 (c u) (c v) (c (mid u v)), @dist_nonneg _ _ (c (mid u v)) (c u),
    @dist_nonneg _ _ (c (mid u v)) (c v), @dist_nonneg _ _ u v]
section w478944
variable {n n' y z : X} (o : n ⊞₂ n' = 0) (hy : w478944 n n' y) (hz : w478944 n n' z)
include o hy
private theorem w319194 (a : ℝ≥0) : w478944 n n' (y ⊞₂ a • n) :=
  w478944.box o hy ((w216329 o).smul a)
private theorem w904300 (a t : ℝ≥0) : y ⊞₂ a • n ⊞₂ (a + t) • n' = y ⊞₂ t • n' := by
  rw [← (w478944.w920465 ((w661912 _ _).trans o) (w319194 o hy a).symm a t).1,
    w478944.v193183 (w586972 o a) (hy.v391426 a)]
include hz
private theorem w433364 (a t : ℝ≥0) :
    (y ⊞₂ a • n) ⊞₂ (z ⊞₂ t • n) = (y ⊞₂ z) ⊞₂ (a + t) • n := by
  rw [← w478944.v084743 (w586972 o t) ((w319194 o hy a).v391426 t) (hz.v391426 t),
    w661912 (y ⊞₂ a • n) z, ← w478944.v084743 (w586972 o a) (hz.v391426 a) (hy.v391426 a),
    w661912 z y, (w478944.w920465 o (w478944.box o hy hz) a t).1]
end w478944

private structure v864413 (c : X → Y) (b : X) (b' : Y) : Prop where
  w994276 : LipschitzWith 1 c
  smul : ∀ (a : ℝ≥0) y, c (a • y) = a • c y
  w362796 : ∀ y, w225675 (c y) = w225675 y
  w224517 : c b ⊞₂ b' = 0
  par : ∀ y, w478944 (c b) b' (c y)
  w360990 : ∀ y, w530770 (c y) (c b) = w530770 y b
  dist_eq : ∀ y z, Tendsto (fun r : ℝ≥0 => dist (r • b ⊞₂ y) (r • b ⊞₂ z)) atTop
    (𝓝 (dist (c y) (c z)))

namespace v864413
variable {c : X → Y} {b : X} {b' : Y}
private theorem w066619 (hc : v864413 c b b') : b' ⊞₂ c b = 0 :=
  (w661912 _ _).trans hc.w224517
private theorem w219460 (hc : v864413 c b b') (y : X) (r : ℝ≥0) :
    c (y ⊞₂ r • b) = c y ⊞₂ r • c b := by
  rw [w191633 hc.w994276 hc.smul ((sq_eq_sq₀ dist_nonneg dist_nonneg).1 (by
    rw [v758105, v758105, hc.w362796, hc.w362796, hc.smul, w659468, w659468,
      hc.w360990])), hc.smul]
private theorem w369078 (hc : v864413 c b b') (y z : X) : Tendsto (fun r : ℝ≥0 =>
    dist (c ((y ⊞₂ r • b) ⊞₂ (z ⊞₂ r • b))) ((c y ⊞₂ c z) ⊞₂ (r + r) • c b)) atTop (𝓝 0) := by
  have lim := ((hc.dist_eq y z).pow 2).sub_const (dist (c y) (c z) ^ 2)
  rw [sub_self] at lim
  refine squeeze_zero (fun _ => dist_nonneg) (fun r => (le_abs_self _).trans (Real.abs_le_sqrt
    (y := dist (r • b ⊞₂ y) (r • b ⊞₂ z) ^ 2 - dist (c y) (c z) ^ 2) ?_))
    (by simpa using lim.sqrt)
  have m := w745464 hc.w994276 (y ⊞₂ r • b) (z ⊞₂ r • b)
  rw [hc.w219460, hc.w219460, w478944.w933315 (w586972 hc.w224517 r) ((hc.par y).v391426 r)
    ((hc.par z).v391426 r), ← hc.w219460, ← hc.w219460] at m
  rw [← w433364 hc.w224517 (hc.par y) (hc.par z), ← hc.w219460, ← hc.w219460,
    w661912 (r • b) y, w661912 (r • b) z]
  show dist (c ((2 : ℝ≥0) • mid _ _)) ((2 : ℝ≥0) • mid _ _) ^ 2 ≤ _
  rw [hc.smul, w903466.v039638]
  push_cast
  nlinarith [m]
private theorem w642558 (hc : v864413 c b b') {𝒦 : Set X} (hb : ∀ r : ℝ≥0, r • b ∈ 𝒦)
    (box : ∀ y ∈ 𝒦, ∀ z ∈ 𝒦, y ⊞₂ z ∈ 𝒦) {u v : Y}
    (hu : u ∈ closure {w | ∃ y ∈ 𝒦, ∃ t : ℝ≥0, w = c y ⊞₂ t • b'})
    (w573381 : v ∈ closure {w | ∃ y ∈ 𝒦, ∃ t : ℝ≥0, w = c y ⊞₂ t • b'}) :
    u ⊞₂ v ∈ closure {w | ∃ y ∈ 𝒦, ∃ t : ℝ≥0, w = c y ⊞₂ t • b'} := by
  rw [← isClosed_closure.closure_eq]
  refine map_mem_closure₂ w327532 hu w573381 ?_
  rintro _ ⟨y, hy, t, rfl⟩ _ ⟨z, hz, s, rfl⟩
  rw [w433364 hc.w066619 (hc.par y).symm (hc.par z).symm]
  refine mem_closure_of_tendsto
    (f := fun r : ℝ≥0 => c ((y ⊞₂ r • b) ⊞₂ (z ⊞₂ r • b)) ⊞₂ (r + r + (t + s)) • b')
    (b := atTop) (tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg) (fun r => ?_)
      (hc.w369078 y z)))
    (.of_forall fun r => ⟨_, box _ (box _ hy _ (hb r)) _ (box _ hz _ (hb r)), _, rfl⟩)
  rw [← w904300 hc.w224517 (w478944.box hc.w224517 (hc.par y) (hc.par z)) (r + r) (t + s)]
  exact (w933315 _ _ _ _).trans_eq (by rw [dist_self, add_zero])
end v864413

private theorem w055719.w548557 (h : w055719 x) {c : X → Y} {b' : Y}
    (hc : v864413 c (v042171 x) b') (n : ℕ) :
    w530770 (w169990 (fun i => c (x i) ⊞₂ b') n) (c (x n) ⊞₂ b') ≤ 0 := by
  obtain ⟨𝒦, mem⟩ : ∃ 𝒦 : Set X, ∀ y, y ∈ 𝒦 ↔ ∀ᶠ j in atTop, ∀ f : X → X, Isometry f →
      (∀ (a : ℝ≥0) y, f (a • y) = a • f y) → (∀ k, f (x k) = x (Equiv.swap j n k)) → f y = y :=
    ⟨setOf _, fun _ => Iff.rfl⟩
  have w046396 : ∀ y ∈ 𝒦, ∀ z ∈ 𝒦, y ⊞₂ z ∈ 𝒦 := fun y hy z hz =>
    (mem _).2 ((((mem y).1 hy).and ((mem z).1 hz)).mono fun j hj f hf hs hx => by
      rw [w191633 hf.lipschitz hs (hf.dist_eq _ _), hj.1 f hf hs hx, hj.2 f hf hs hx])
  refine closure_minimal (t := {w | w530770 w (c (x n) ⊞₂ b') ≤ 0}) ?_
    (isClosed_le (by unfold w530770 w225675; fun_prop) continuous_const)
    ((fun m hm => ?_ : ∀ m ≤ n, w169990 (fun i => c (x i) ⊞₂ b') m ∈
      closure {w | ∃ y ∈ 𝒦, ∃ t : ℝ≥0, w = c y ⊞₂ t • b'}) n le_rfl)
  · rintro _ ⟨y, hy, t, rfl⟩
    have lim := ge_of_tendsto' ((hc.dist_eq (x n) y).pow 2) (h.w173205 ((mem y).1 hy))
    rw [v758105, hc.w362796, hc.w362796] at lim
    show w530770 _ _ ≤ 0
    rw [w478944.w828581 hc.w066619 (hc.par (x n)).symm (w319194 hc.w066619 (hc.par y).symm t),
      w044525 _ (c (x n)), w478944.w828581 (w586972 hc.w066619 t) ((hc.par y).symm.v391426 t)
        ((hc.par (x n)).symm.v391426 t),
      w044525 _ b', w478944.w828581 (w586972 hc.w066619 t) ((hc.par y).symm.v391426 t)
        ((w216329 hc.w066619).v391426 t)]
    simp only [w659468, w206583, (w098175 hc.w224517).1, hc.w362796, w044525 b' (c y),
      eq_neg_of_add_eq_zero_right (hc.par y), eq_neg_of_add_eq_zero_right (hc.par (x n)), hc.w360990,
      h.w434175]
    linarith
  induction m with
  | zero => exact subset_closure ⟨0, (mem _).2 (.of_forall fun j f _ hs _ => w663361 hs),
      0, by simpa [w169990] using (hc.smul 0 0).symm⟩
  | succ m ih =>
    refine hc.w642558 (fun r => (mem _).2 (.of_forall fun j f hf hs hx => by
      rw [hs, h.w150923 hf hx])) w046396 (ih (by omega)) (subset_closure ⟨x m, (mem _).2 ?_, 1, by
        rw [one_smul]⟩)
    filter_upwards [eventually_gt_atTop n] with j hj f hf hs hx
    rw [hx, Equiv.swap_apply_of_ne_of_ne (by omega) (by omega)]
private theorem w055719.w873367 (h : w055719 x) {c : X → Y} {b' : Y}
    (hc : v864413 c (v042171 x) b') (n : ℕ) :
    w225675 (w169990 (fun i => c (x i) ⊞₂ b') n) ^ 2 ≤ n * dist (x 0) (v042171 x) ^ 2 := by
  induction n with
  | zero => simp [w169990]
  | succ n ih =>
    have pu := hc.par (x n)
    unfold w478944 at pu
    rw [hc.w360990, h.w434175] at pu
    show w225675 (w169990 (fun i => c (x i) ⊞₂ b') n ⊞₂ (c (x n) ⊞₂ b')) ^ 2 ≤ _
    rw [w909958, w909958, hc.w362796, (w098175 hc.w224517).1, hc.w362796, h.w367057 0,
      h.w362796 n]
    push_cast
    rw [h.w367057 0] at ih
    linarith [h.w548557 hc n]
end Cone
variable {K : Type} [Field K] {M N : w322504.{0} K}
theorem w651856 {n n' : M.F} (h : w560912.w880964 n n') : w248633 {z | w560912.w746031 n n' z} :=
  h.w651856
theorem w400106 (u : M.F) : w248633 {z | 0 ≤ w530770 z u} :=
  w517804 ⟨0, by simp⟩
theorem w055719.w542206 {H : ℕ → M.F} (h : w055719 H) {c : w322504.w976979 M N} {b' : N.F}
    (hc : w322504.w344565 c (v042171 H) b')
    (n : ℕ) : w225675 (w169990 (fun i => c.w392085 (H i) ⊞₂ b') n) ^ 2 ≤ n * dist (H 0) (v042171 H) ^ 2 :=
  h.w873367 ⟨c.w178083, c.w547964, c.w785356, hc.w224517,
    fun y => hc.w224517.w083920.1 (hc.w990904 y), hc.w360990, hc.dist_eq⟩ n
end w357961.w080701
