module

public import P.M90368

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace w357961.w080701
open w903466 v767560

section Cone
variable {X Y : Type*} [MetricSpace X] [w903466 X] [v767560 X] [MetricSpace Y] [w903466 Y] [v767560 Y]
def w055719 (x : ℕ → X) : Prop :=
  ∀ i j, ∃ f : X → X, Isometry f ∧ (∀ (c : ℝ≥0) y, f (c • y) = c • f y) ∧ ∀ n, f (x n) = x (Equiv.swap i j n)
def v042171 (x : ℕ → X) : X := haveI : Nonempty X := ⟨0⟩; limUnder atTop (w901257 x)
def w169990 (x : ℕ → X) : ℕ → X
  | 0 => 0
  | n + 1 => w169990 x n ⊞₂ x n
theorem w889522 (x : ℕ → X) (n : ℕ) : w169990 x n = w502595 x n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [w169990, w502595, ih]
theorem w188964 (x : ℕ → X) (n : ℕ) : w169990 x (n + 1) = ((n : ℝ≥0) + 1) • w901257 x n := by
  rw [w629692, w889522, smul_smul, mul_inv_cancel₀ (by positivity), one_smul]
theorem w778921 (x : ℕ → X) (n : ℕ) (ξ : X) : ∑ i ∈ Finset.range n, w530770 (x i) ξ ≤ w530770 (w169990 x n) ξ := by
  simpa only [w889522, w044525 ξ] using w172238 ξ x n
variable {x : ℕ → X}

private structure w308118 (x : ℕ → X) (p : X) : Prop where
  dist_eq : ∀ i, dist p (x i) = dist p (x 0)
  var : ∀ y r, (∀ᶠ i in atTop, dist y (x i) ≤ r) → dist y p ^ 2 + dist p (x 0) ^ 2 ≤ r ^ 2

omit [v767560 X] in
private theorem w663361 {f : X → X} (hs : ∀ (c : ℝ≥0) y, f (c • y) = c • f y) : f 0 = 0 := by
  simpa using hs 0 0

omit [v767560 X] in
theorem w055719.w362796 (h : w055719 x) (i : ℕ) : w225675 (x i) = w225675 (x 0) := by
  obtain ⟨f, hf, hs, hx⟩ := h 0 i
  rw [w225675, w225675, ← hf.dist_eq (x 0), hx, w663361 hs, Equiv.swap_apply_left]

omit [w903466 X] [v767560 X] in
private theorem w315562 {f : X → X} (hf : Isometry f) {i j : ℕ} (hx : ∀ n, f (x n) = x (Equiv.swap i j n))
    {y : X} (hy : f y = y) : dist y (x i) = dist y (x j) := by
  rw [← hf.dist_eq y, hy, hx, Equiv.swap_apply_left]

private def w199037 (x : ℕ → X) (n : ℕ) : X :=
  haveI : Nonempty X := ⟨0⟩; w831868 (Finset.range (n + 1)) (fun _ => 1 / ((n : ℝ) + 1)) x

private theorem w723024 (n : ℕ) : ∑ _i ∈ Finset.range (n + 1), 1 / ((n : ℝ) + 1) = 1 := by
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_succ, mul_one_div_cancel (by positivity)]

private theorem w055719.w463186 (h : w055719 x) {n i : ℕ} (hi : i ≤ n) :
    dist (w199037 x n) (x i) = dist (w199037 x n) (x 0) := by
  have : Nonempty X := ⟨0⟩
  obtain ⟨f, hf, -, hx⟩ := h i 0
  refine w315562 hf hx ?_
  have pos : ∀ k ∈ Finset.range (n + 1), 0 ≤ 1 / ((n : ℝ) + 1) := fun _ _ => by positivity
  rw [w199037, w864220 _ _ _ pos (w723024 n) hf]
  simp only [hx]
  refine w847686 _ _ _ pos (w723024 n) _ (Equiv.swap i 0) fun k => ?_
  rw [Equiv.swap_apply_def]
  split_ifs <;> simp only [Finset.mem_range] <;> omega

private theorem w055719.w820402 (h : w055719 x) (n : ℕ) (y : X) : dist y (w199037 x n) ^ 2 + dist (w199037 x n) (x 0) ^ 2 ≤
    1 / ((n : ℝ) + 1) * ∑ i ∈ Finset.range (n + 1), dist y (x i) ^ 2 := by
  have : Nonempty X := ⟨0⟩
  have var : dist y (w199037 x n) ^ 2 + ∑ i ∈ Finset.range (n + 1), 1 / ((n : ℝ) + 1) * dist (w199037 x n) (x i) ^ 2 ≤ _ :=
    w783880 _ _ x (fun _ _ => by positivity) (w723024 n) y
  rw [Finset.sum_congr rfl fun i hi => by rw [h.w463186 (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi))],
    ← Finset.sum_mul, w723024, one_mul, ← Finset.mul_sum] at var
  exact var

private theorem w055719.w589202 (h : w055719 x) (n : ℕ) {y : X} {r : ℝ} (hy : ∀ i ≤ n, dist y (x i) = r) :
    dist y (w199037 x n) ^ 2 + dist (w199037 x n) (x 0) ^ 2 ≤ r ^ 2 := by
  have var := h.w820402 n y
  rwa [Finset.sum_congr rfl fun i hi => by rw [hy i (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi))], Finset.mul_sum,
    ← Finset.sum_mul, w723024, one_mul] at var

private theorem w055719.w459668 (h : w055719 x) : CauchySeq (w199037 x) := by
  have step : ∀ {n m}, n ≤ m →
      dist (w199037 x m) (w199037 x n) ^ 2 + dist (w199037 x n) (x 0) ^ 2 ≤ dist (w199037 x m) (x 0) ^ 2 :=
    fun hnm => h.w589202 _ fun i hi => h.w463186 (hi.trans hnm)
  have mono : Monotone fun n => dist (w199037 x n) (x 0) ^ 2 := fun n m hnm => by
    linarith [step hnm, sq_nonneg (dist (w199037 x m) (w199037 x n))]
  have bdd : BddAbove (Set.range fun n => dist (w199037 x n) (x 0) ^ 2) := by
    refine ⟨w225675 (x 0) ^ 2, Set.forall_mem_range.2 fun n => ?_⟩
    have := h.w589202 n (y := 0) fun i _ => (dist_comm _ _).trans (h.w362796 i)
    linarith [sq_nonneg (dist 0 (w199037 x n))]
  have w257306 := (tendsto_atTop_ciSup mono bdd).cauchySeq
  rw [Metric.cauchySeq_iff'] at w257306 ⊢
  intro ε hε
  obtain ⟨N, hN⟩ := w257306 (ε ^ 2) (by positivity)
  refine ⟨N, fun n hn => lt_of_pow_lt_pow_left₀ 2 hε.le ?_⟩
  linarith [step hn, (abs_lt.1 (hN n hn)).2]

private theorem w055719.w898610 (h : w055719 x) : ∃ p, w308118 x p := by
  obtain ⟨p, hp⟩ := cauchySeq_tendsto_of_complete h.w459668
  refine ⟨p, fun i => ?_, fun y r hy => ?_⟩
  · refine tendsto_nhds_unique_of_eventuallyEq (hp.dist tendsto_const_nhds) (hp.dist tendsto_const_nhds) ?_
    filter_upwards [eventually_ge_atTop i] with n hn using h.w463186 hn
  · have w481695 : Tendsto (fun i => max (dist y (x i) ^ 2) (r ^ 2)) atTop (𝓝 (r ^ 2)) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [hy] with i hi using (max_eq_right (pow_le_pow_left₀ dist_nonneg hi 2)).symm
    refine le_of_tendsto_of_tendsto' (((tendsto_const_nhds.dist hp).pow 2).add ((hp.dist tendsto_const_nhds).pow 2))
      (w481695.cesaro.comp (tendsto_add_atTop_nat 1)) fun n => (h.w820402 n y).trans ?_
    rw [Function.comp_apply, Nat.cast_succ, one_div]
    exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => le_max_left _ _) (by positivity)

omit [w903466 X] [v767560 X] in
private theorem w308118.w350682 {p y : X} (hp : w308118 x p)
    (hy : ∀ᶠ i in atTop, dist y (x i) ≤ dist p (x 0)) : y = p := by
  have := hp.var y _ hy
  exact dist_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm (by linarith) (sq_nonneg _)))

omit [w903466 X] [v767560 X] in
private theorem w308118.v144756 {p : X} (hp : w308118 x p) {f : X → X} (hf : Isometry f)
    (hx : ∀ᶠ i in atTop, f (x i) = x i) : f p = p := by
  refine hp.w350682 ?_
  filter_upwards [hx] with i hi
  rw [← hi, hf.dist_eq, hp.dist_eq]

private theorem w775280 (i j : ℕ) : ∀ᶠ n in atTop, Equiv.swap i j n = n := by
  filter_upwards [eventually_gt_atTop i, eventually_gt_atTop j] with n hi hj
  exact Equiv.swap_apply_of_ne_of_ne hi.ne' hj.ne'

omit [v767560 X] in
private theorem w308118.w334904 {p y : X} (hp : w308118 x p) (h : w055719 x) {i : ℕ}
    (hy : ∀ᶠ j in atTop, ∀ f : X → X, Isometry f → (∀ (c : ℝ≥0) y, f (c • y) = c • f y) →
      (∀ n, f (x n) = x (Equiv.swap j i n)) → f y = y) :
    dist y p ^ 2 + dist p (x i) ^ 2 ≤ dist y (x i) ^ 2 := by
  rw [hp.dist_eq i]
  refine hp.var y _ (hy.mono fun j hj => ?_)
  obtain ⟨f, hf, hs, hx⟩ := h j i
  exact (w315562 hf hx (hj f hf hs hx)).le

private theorem w308118.w793226 {p : X} (hp : w308118 x p) (h : w055719 x) (n : ℕ) :
    dist (w901257 x n) p ^ 2 ≤ dist p (x 0) ^ 2 / (n + 1) := by
  refine w474567 n (fun i _ => ((dist_comm _ _).trans (hp.dist_eq i)).le) fun i _ => hp.w334904 h ?_
  filter_upwards [eventually_gt_atTop i] with j hj f hf _ hx
  refine eq_of_dist_eq_zero (le_antisymm ?_ dist_nonneg)
  rw [w724632 hf]
  refine w042361 i fun k hk => ?_
  rw [hx, Equiv.swap_apply_of_ne_of_ne (by omega) (by omega), dist_self]

private theorem w308118.v840176 {p : X} (hp : w308118 x p) (h : w055719 x) : Tendsto (w901257 x) atTop (𝓝 p) := by
  have w919816 : Tendsto (fun n : ℕ => √(dist p (x 0) ^ 2 / (n + 1))) atTop (𝓝 0) := by
    simpa only [mul_one_div, mul_zero, Real.sqrt_zero] using
      (tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (dist p (x 0) ^ 2)).sqrt
  exact tendsto_iff_dist_tendsto_zero.2
    (squeeze_zero (fun _ => dist_nonneg) (fun n => Real.le_sqrt_of_sq_le (hp.w793226 h n)) w919816)

private theorem w055719.w233403 (h : w055719 x) : w308118 x (v042171 x) := by
  obtain ⟨p, hp⟩ := h.w898610
  rwa [v042171, (hp.v840176 h).limUnder_eq]

theorem w055719.w793226 (h : w055719 x) (n : ℕ) :
    dist (w901257 x n) (v042171 x) ^ 2 ≤ dist (x 0) (v042171 x) ^ 2 / (n + 1) := by
  rw [dist_comm (x 0)]
  exact h.w233403.w793226 h n
theorem w055719.v840176 (h : w055719 x) : Tendsto (w901257 x) atTop (𝓝 (v042171 x)) := h.w233403.v840176 h
theorem w055719.w010471 (h : w055719 x) {f : X → X} (hf : Isometry f) (hx : ∀ᶠ i in atTop, f (x i) = x i) :
    f (v042171 x) = v042171 x := h.w233403.v144756 hf hx
theorem w055719.w150923 (h : w055719 x) {f : X → X} (hf : Isometry f) {i j : ℕ}
    (hx : ∀ n, f (x n) = x (Equiv.swap i j n)) : f (v042171 x) = v042171 x :=
  h.w010471 hf ((w775280 i j).mono fun n hn => by rw [hx, hn])
theorem w055719.w434175 (h : w055719 x) (i : ℕ) : w530770 (x i) (v042171 x) = w225675 (v042171 x) ^ 2 := by
  have w617739 : ∀ t : ℝ≥0, dist (t • v042171 x) (v042171 x) ^ 2 + dist (v042171 x) (x i) ^ 2 ≤ dist (t • v042171 x) (x i) ^ 2 := fun t =>
    h.w233403.w334904 h (.of_forall fun j f hf hs hx => by rw [hs, h.w150923 hf hx])
  have h₀ := w617739 0
  have h₂ := w617739 2
  simp only [v758105, w889675, w126598, w206583, w044525 (v042171 x), NNReal.coe_zero, NNReal.coe_ofNat] at h₀ h₂
  linarith
theorem w055719.w367057 (h : w055719 x) (i : ℕ) : dist (x i) (v042171 x) ^ 2 = w225675 (x 0) ^ 2 - w225675 (v042171 x) ^ 2 := by
  rw [v758105, h.w434175, h.w362796]; ring
theorem w055719.w437044 (h : w055719 x) : w225675 (v042171 x) ≤ w225675 (x 0) :=
  le_of_sq_le_sq (by linarith [h.w367057 0, sq_nonneg (dist (x 0) (v042171 x))]) (w603083 _)
theorem w055719.w672785 (h : w055719 x) {C : Set X} (hC : w248633 C) (hx : ∀ᶠ i in atTop, x i ∈ C) : v042171 x ∈ C := by
  have : proj C (v042171 x) = v042171 x := by
    refine h.w233403.w350682 (hx.mono fun i hi => ?_)
    have := (w576907 hC).dist_le_mul (v042171 x) (x i)
    rwa [w999090 hC hi, NNReal.coe_one, one_mul, h.w233403.dist_eq] at this
  exact this ▸ w441289 hC _
theorem w517804 {ξ : X} {t : ℝ} (ne : ∃ z, t ≤ w530770 z ξ) : w248633 {z | t ≤ w530770 z ξ} := by
  refine ⟨isClosed_le continuous_const (w491093.comp (Continuous.prodMk_left ξ)), fun y hy z hz s hs => ?_, ne⟩
  have := w135531 ξ y z s hs
  simp only [Set.mem_ofPred_eq, w044525 _ ξ] at hy hz ⊢
  nlinarith [hs.1, hs.2]
theorem w055719.w609809 (h : w055719 x) {ξ : X} {t : ℝ} (ht : ∀ᶠ i in atTop, t ≤ w530770 (x i) ξ) : t ≤ w530770 (v042171 x) ξ :=
  h.w672785 (w517804 (ht.exists.elim fun i hi => ⟨x i, hi⟩)) ht
theorem w055719.w732221 (h : w055719 x) (ι : ℕ ↪ ℕ) : w055719 (x ∘ ι) ∧ v042171 (x ∘ ι) = v042171 x := by
  have h' : w055719 (x ∘ ι) := fun i j => (h (ι i) (ι j)).imp fun f ⟨hf, hs, hx⟩ =>
    ⟨hf, hs, fun n => by rw [Function.comp_apply, hx, ι.injective.swap_apply, Function.comp_apply]⟩
  have const : ∀ i, dist (v042171 (x ∘ ι)) (x i) = dist (v042171 (x ∘ ι)) (x (ι 0)) := fun i => by
    obtain ⟨f, hf, -, hx⟩ := h i (ι 0)
    refine w315562 hf hx (h'.w010471 hf ?_)
    filter_upwards [ι.injective.nat_tendsto_atTop.eventually (w775280 i (ι 0))] with n hn
    rw [Function.comp_apply, hx, hn]
  refine ⟨h', h.w233403.w350682 (.of_forall fun i => ?_)⟩
  have := h'.w233403.var (v042171 x) _ (.of_forall fun k => (h.w233403.dist_eq (ι k)).le)
  rw [const]
  exact le_of_sq_le_sq (le_trans (le_add_of_nonneg_left (sq_nonneg _)) this) dist_nonneg
theorem w055719.w342096 (h : w055719 x) {f : X → Y} (hf : Isometry f) : f (v042171 x) = v042171 (f ∘ x) := by
  have lim : Tendsto (w901257 (f ∘ x)) atTop (𝓝 (f (v042171 x))) :=
    ((hf.continuous.tendsto _).comp h.v840176).congr fun n => w724632 hf x n
  exact lim.limUnder_eq.symm
theorem w616788 {ξ : X} {C t : ℝ} (h : ∀ n, w225675 (w169990 x n) ^ 2 ≤ C * n) (ht : ∀ i, t ≤ w530770 (x i) ξ) :
    t ≤ 0 := by
  refine le_of_not_gt fun pos => ?_
  obtain ⟨n, hn⟩ := exists_nat_gt (max (C * w225675 ξ ^ 2 / t ^ 2) 0)
  have n0 : (0 : ℝ) < n := (le_max_right _ _).trans_lt hn
  have w641148 : C * w225675 ξ ^ 2 < n * t ^ 2 := (div_lt_iff₀ (by positivity)).1 ((le_max_left _ _).trans_lt hn)
  have low : n * t ≤ w225675 (w169990 x n) * w225675 ξ := by
    have := Finset.card_nsmul_le_sum (Finset.range n) _ t fun i _ => ht i
    rw [Finset.card_range, nsmul_eq_mul] at this
    exact this.trans ((w778921 x n ξ).trans ((le_abs_self _).trans (w248048 _ _)))
  have sq := pow_le_pow_left₀ (by positivity) low 2
  have := mul_le_mul_of_nonneg_right (h n) (sq_nonneg (w225675 ξ))
  nlinarith [mul_lt_mul_of_pos_left w641148 n0]

private theorem w055719.w303535 (h : w055719 x) (r : ℝ≥0) :
    w055719 (fun i => r • v042171 x ⊞₂ x i) ∧ v042171 (fun i => r • v042171 x ⊞₂ x i) = (r + 1) • v042171 x := by
  have h' : w055719 fun i => r • v042171 x ⊞₂ x i := fun i j => (h i j).imp fun f ⟨hf, hs, hx⟩ =>
    ⟨hf, hs, fun n => by rw [w191633 hf.lipschitzWith hs (hf.dist_eq _ _), hs, h.w150923 hf hx, hx]⟩
  refine ⟨h', ?_⟩
  obtain ⟨q, hq⟩ : ∃ q, q = v042171 fun i => r • v042171 x ⊞₂ x i := ⟨_, rfl⟩
  have split : ∀ y : X, (r + 1) • y = r • y ⊞₂ y := fun y => by rw [← w224828, one_smul]
  have w305471 : ∀ i, dist q (r • v042171 x ⊞₂ x i) ≤ dist (v042171 x) (x 0) := fun i => by
    have := h'.w233403.var ((r + 1) • v042171 x) (dist (v042171 x) (x 0)) (.of_forall fun k => by
      simpa only [split, dist_self, zero_add, h.w233403.dist_eq k] using w933315 (r • v042171 x) (v042171 x) (r • v042171 x) (x k))
    rw [← h'.w233403.dist_eq i, ← hq] at this
    exact le_of_sq_le_sq (le_trans (le_add_of_nonneg_left (sq_nonneg _)) this) dist_nonneg
  have ne : r + 1 ≠ 0 := by positivity
  have back : (r + 1)⁻¹ • q = v042171 x := by
    refine h.w233403.w350682 (.of_forall fun i => ?_)
    refine le_of_mul_le_mul_left (a := ((r + 1 : ℝ≥0) : ℝ)) ?_ (by positivity)
    have h₁ := w933315 (r • v042171 x) (x i) (r • x i) (x i)
    rw [dist_self, w903466.v039638, h.w233403.dist_eq i, ← split] at h₁
    have h₂ := dist_triangle q (r • v042171 x ⊞₂ x i) ((r + 1) • x i)
    rw [← w903466.v039638, smul_inv_smul₀ ne]
    push_cast
    linarith [w305471 i]
  rw [← hq, ← back, smul_inv_smul₀ ne]

private theorem w834096 (b y : X) (r : ℝ≥0) : w530770 b (r • b ⊞₂ y) = r * w225675 b ^ 2 + w530770 b y := by
  obtain rfl | ne := eq_or_ne r 0
  · simp
  have e : w530770 (r • b) (r • b ⊞₂ y) = w225675 (r • b) ^ 2 + w530770 (r • b) y := by
    rw [w530770, w909958, w809199]; ring
  rw [w126598, w126598, w889675] at e
  exact mul_left_cancel₀ (NNReal.coe_ne_zero.2 ne) (by linarith)

private theorem w055719.w173205 (h : w055719 x) {n : ℕ} {y : X}
    (hy : ∀ᶠ j in atTop, ∀ f : X → X, Isometry f → (∀ (c : ℝ≥0) y, f (c • y) = c • f y) →
      (∀ k, f (x k) = x (Equiv.swap j n k)) → f y = y) (r : ℝ≥0) :
    w225675 (x n) ^ 2 + w225675 y ^ 2 - 2 * w530770 y (v042171 x) ≤ dist (r • v042171 x ⊞₂ x n) (r • v042171 x ⊞₂ y) ^ 2 := by
  obtain ⟨h', e⟩ := h.w303535 r
  have le : w530770 (r • v042171 x ⊞₂ x n) (r • v042171 x ⊞₂ y) ≤ w530770 ((r + 1) • v042171 x) (r • v042171 x ⊞₂ y) := by
    refine e ▸ h'.w609809 (hy.mono fun j hj => ?_)
    obtain ⟨f, hf, hs, hx⟩ := h j n
    have box : ∀ z, f (r • v042171 x ⊞₂ z) = r • v042171 x ⊞₂ f z := fun z => by
      rw [w191633 hf.lipschitzWith hs (hf.dist_eq _ _), hs, h.w150923 hf hx]
    rw [← w723331 hf (w663361 hs) (r • v042171 x ⊞₂ x j), box, box, hj f hf hs hx, hx, Equiv.swap_apply_left]
  rw [w126598, w834096] at le
  rw [v758105, w909958, w909958, w126598, w126598, w889675, w044525 _ (x n), h.w434175, w044525 y]
  push_cast at le
  linarith

omit [w903466 X] [w903466 Y] in
private theorem w745464 {c : X → Y} (hc : LipschitzWith 1 c) (u v : X) :
    dist (c (mid u v)) (mid (c u) (c v)) ^ 2 ≤ (dist u v ^ 2 - dist (c u) (c v) ^ 2) / 4 := by
  have w755921 : (1 / 2 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by norm_num
  have h₁ := hc.dist_le_mul (mid u v) u
  have h₂ := hc.dist_le_mul (mid u v) v
  rw [NNReal.coe_one, one_mul, dist_comm (mid u v), mid, w525881 u v w755921] at h₁
  rw [NNReal.coe_one, one_mul, mid, w038080 u v w755921] at h₂
  have h₃ := pow_le_pow_left₀ dist_nonneg h₁ 2
  have h₄ := pow_le_pow_left₀ dist_nonneg h₂ 2
  have := w283495 (c u) (c v) (c (w281695 u v (1 / 2)))
  rw [mid] at ⊢
  linarith

section w478944
variable {n n' y z : X} (o : n ⊞₂ n' = 0) (hy : w478944 n n' y) (hz : w478944 n n' z)
include o hy
private theorem w319194 (a : ℝ≥0) : w478944 n n' (y ⊞₂ a • n) := hy.box o ((w216329 o).smul a)
private theorem w904300 (a t : ℝ≥0) : y ⊞₂ a • n ⊞₂ (a + t) • n' = y ⊞₂ t • n' := by
  have o' : n' ⊞₂ n = 0 := (w661912 _ _).trans o
  rw [← (w478944.w920465 o' (w319194 o hy a).symm a t).1, w478944.v193183 (w586972 o a) (hy.v391426 a)]
include hz
private theorem w433364 (a t : ℝ≥0) : (y ⊞₂ a • n) ⊞₂ (z ⊞₂ t • n) = (y ⊞₂ z) ⊞₂ (a + t) • n := by
  rw [← w478944.v084743 (w586972 o t) ((w319194 o hy a).v391426 t) (hz.v391426 t), w661912 _ z,
    ← w478944.v084743 (w586972 o a) (hz.v391426 a) (hy.v391426 a), w661912 z, (w478944.w920465 o (hy.box o hz) a t).1]
end w478944

private structure v864413 (c : X → Y) (b : X) (b' : Y) : Prop where
  w994276 : LipschitzWith 1 c
  smul : ∀ (a : ℝ≥0) y, c (a • y) = a • c y
  w362796 : ∀ y, w225675 (c y) = w225675 y
  w224517 : c b ⊞₂ b' = 0
  par : ∀ y, w478944 (c b) b' (c y)
  w360990 : ∀ y, w530770 (c y) (c b) = w530770 y b
  dist_eq : ∀ y z, Tendsto (fun r : ℝ≥0 => dist (r • b ⊞₂ y) (r • b ⊞₂ z)) atTop (𝓝 (dist (c y) (c z)))

namespace v864413
variable {c : X → Y} {b : X} {b' : Y}
private theorem w066619 (hc : v864413 c b b') : b' ⊞₂ c b = 0 := (w661912 _ _).trans hc.w224517
private theorem w219460 (hc : v864413 c b b') (y : X) (r : ℝ≥0) : c (y ⊞₂ r • b) = c y ⊞₂ r • c b := by
  rw [w191633 hc.w994276 hc.smul, hc.smul]
  rw [← sq_eq_sq₀ dist_nonneg dist_nonneg, v758105, v758105, hc.w362796, hc.w362796, hc.smul, w659468,
    w659468, hc.w360990]
private theorem w369078 (hc : v864413 c b b') (y z : X) : Tendsto (fun r : ℝ≥0 =>
    dist (c ((y ⊞₂ r • b) ⊞₂ (z ⊞₂ r • b))) ((c y ⊞₂ c z) ⊞₂ (r + r) • c b)) atTop (𝓝 0) := by
  have lim : Tendsto (fun r : ℝ≥0 => √(dist (r • b ⊞₂ y) (r • b ⊞₂ z) ^ 2 - dist (c y) (c z) ^ 2)) atTop (𝓝 0) := by
    have := (((hc.dist_eq y z).pow 2).sub_const (dist (c y) (c z) ^ 2)).sqrt
    rwa [_root_.sub_self, Real.sqrt_zero] at this
  refine squeeze_zero (fun _ => dist_nonneg) (fun r => Real.le_sqrt_of_sq_le ?_) lim
  have := w745464 hc.w994276 (y ⊞₂ r • b) (z ⊞₂ r • b)
  rw [hc.w219460, hc.w219460, w478944.w933315 (w586972 hc.w224517 r) ((hc.par y).v391426 r) ((hc.par z).v391426 r)]
    at this
  rw [← w433364 hc.w224517 (hc.par y) (hc.par z), w661912 _ y, w661912 _ z]
  change dist (c ((2 : ℝ≥0) • mid _ _)) ((2 : ℝ≥0) • mid _ _) ^ 2 ≤ _
  rw [hc.smul, w903466.v039638, mul_pow, NNReal.coe_ofNat]
  linarith
private theorem w642558 (hc : v864413 c b b') {𝒦 : Set X} (hb : ∀ r : ℝ≥0, r • b ∈ 𝒦)
    (box : ∀ y ∈ 𝒦, ∀ z ∈ 𝒦, y ⊞₂ z ∈ 𝒦) {u v : Y}
    (hu : u ∈ closure {w | ∃ y ∈ 𝒦, ∃ t : ℝ≥0, w = c y ⊞₂ t • b'})
    (w573381 : v ∈ closure {w | ∃ y ∈ 𝒦, ∃ t : ℝ≥0, w = c y ⊞₂ t • b'}) :
    u ⊞₂ v ∈ closure {w | ∃ y ∈ 𝒦, ∃ t : ℝ≥0, w = c y ⊞₂ t • b'} := by
  rw [← closure_closure]
  refine map_mem_closure₂ (f := w903466.box) w327532 hu w573381 ?_
  rintro _ ⟨y, hy, s, rfl⟩ _ ⟨z, hz, t, rfl⟩
  have lim : Tendsto (fun r : ℝ≥0 => c ((y ⊞₂ r • b) ⊞₂ (z ⊞₂ r • b)) ⊞₂ (r + r + (s + t)) • b') atTop
      (𝓝 ((c y ⊞₂ s • b') ⊞₂ (c z ⊞₂ t • b'))) := by
    refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg) (fun r => ?_) (hc.w369078 y z))
    rw [w433364 hc.w066619 (hc.par y).symm (hc.par z).symm,
      ← w904300 hc.w224517 ((hc.par y).box hc.w224517 (hc.par z)) (r + r)]
    exact (w933315 _ _ _ _).trans_eq (by rw [dist_self, add_zero])
  exact mem_closure_of_tendsto lim
    (.of_forall fun r => ⟨_, box _ (box _ hy _ (hb r)) _ (box _ hz _ (hb r)), _, rfl⟩)
end v864413

private theorem w055719.w548557 (h : w055719 x) {c : X → Y} {b' : Y} (hc : v864413 c (v042171 x) b') (n : ℕ) :
    w530770 (w169990 (fun i => c (x i) ⊞₂ b') n) (c (x n) ⊞₂ b') ≤ 0 := by
  let 𝒦 : Set X := {y | ∀ f : X → X, Isometry f → (∀ (c : ℝ≥0) y, f (c • y) = c • f y) → f (v042171 x) = v042171 x →
    (∀ i < n, f (x i) = x i) → f y = y}
  have w617739 : ∀ r : ℝ≥0, r • v042171 x ∈ 𝒦 := fun r f _ hs hb _ => by rw [hs, hb]
  have box : ∀ y ∈ 𝒦, ∀ z ∈ 𝒦, y ⊞₂ z ∈ 𝒦 := fun y hy z hz f hf hs hb hx => by
    rw [w191633 hf.lipschitzWith hs (hf.dist_eq _ _), hy f hf hs hb hx, hz f hf hs hb hx]
  have mem : ∀ m ≤ n, w169990 (fun i => c (x i) ⊞₂ b') m ∈ closure {w | ∃ y ∈ 𝒦, ∃ t : ℝ≥0, w = c y ⊞₂ t • b'} := by
    intro m hm
    induction m with
    | zero => exact subset_closure ⟨_, w617739 0, 0, by rw [hc.smul]; simp [w169990]⟩
    | succ m ih =>
      exact hc.w642558 w617739 box (ih (by omega))
        (subset_closure ⟨x m, fun f _ _ _ hx => hx m hm, 1, by rw [one_smul]⟩)
  refine closure_minimal (t := {w | w530770 w (c (x n) ⊞₂ b') ≤ 0}) ?_
    (isClosed_le (w491093.comp (Continuous.prodMk_left _)) continuous_const) (mem n le_rfl)
  rintro _ ⟨y, hy, t, rfl⟩
  have var : w225675 (x n) ^ 2 + w225675 y ^ 2 - 2 * w530770 y (v042171 x) ≤ dist (c (x n)) (c y) ^ 2 := by
    refine ge_of_tendsto' ((hc.dist_eq (x n) y).pow 2) (h.w173205 ?_)
    filter_upwards [eventually_ge_atTop n] with j hj f hf hs hx
    refine hy f hf hs (h.w150923 hf hx) fun i hi => ?_
    rw [hx, Equiv.swap_apply_of_ne_of_ne (by omega) (by omega)]
  have next : w478944 b' (c (v042171 x)) (c (x n) ⊞₂ b') := (hc.par _).symm.box hc.w066619 (w216329 hc.w066619)
  have level : w530770 (c (x n) ⊞₂ b') b' = 0 := by
    have h₁ := hc.par (x n)
    rw [w478944, hc.w360990, h.w434175] at h₁
    rw [w044525, w478944.w772878 hc.w066619 (hc.par _).symm (w216329 hc.w066619), w206583, (w098175 hc.w224517).1, hc.w362796,
      w044525]
    linarith
  have h₂ := hc.par y
  rw [w478944, hc.w360990] at h₂
  rw [v758105, hc.w362796, hc.w362796, w044525 (c _)] at var
  rw [Set.mem_ofPred_eq, w044525, w478944.w828581 (w586972 hc.w066619 t) ((hc.par y).symm.v391426 t) (next.v391426 t),
    w659468, level, w044525, w478944.w828581 hc.w066619 (hc.par _).symm (hc.par y).symm]
  linarith

private theorem w055719.w873367 (h : w055719 x) {c : X → Y} {b' : Y} (hc : v864413 c (v042171 x) b') (n : ℕ) :
    w225675 (w169990 (fun i => c (x i) ⊞₂ b') n) ^ 2 ≤ n * dist (x 0) (v042171 x) ^ 2 := by
  induction n with
  | zero => simp [w169990]
  | succ n ih =>
    have one : w225675 (c (x n) ⊞₂ b') ^ 2 = dist (x 0) (v042171 x) ^ 2 := by
      have h₁ := hc.par (x n)
      rw [w478944, hc.w360990, h.w434175] at h₁
      rw [w909958, (w098175 hc.w224517).1, hc.w362796, hc.w362796, h.w362796, h.w367057]
      linarith
    rw [w169990, w909958, one]
    push_cast
    linarith [h.w548557 hc n]
end Cone
variable {K : Type} [Field K] {M N : w322504.{0} K}
theorem w651856 {n n' : M.F} (h : w560912.w880964 n n') : w248633 {z | w560912.w746031 n n' z} := by
  simpa only [h.w584887, w478944] using w076971 h
theorem w400106 (u : M.F) : w248633 {z | 0 ≤ w530770 z u} := w517804 ⟨0, (w468558 u).ge⟩
theorem w055719.w542206 {H : ℕ → M.F} (h : w055719 H) {c : w322504.w976979 M N} {b' : N.F} (hc : w322504.w344565 c (v042171 H) b')
    (n : ℕ) : w225675 (w169990 (fun i => c.w392085 (H i) ⊞₂ b') n) ^ 2 ≤ n * dist (H 0) (v042171 H) ^ 2 :=
  h.w873367 ⟨w704508 c, w823820 c, w305770 c, hc.w224517, fun y => (hc.w224517.w584887 _).1 (hc.w990904 y),
    hc.w360990, hc.dist_eq⟩ n

end w357961.w080701
