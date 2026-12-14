module

public import P.M85574
import P.M11882
import P.M11041
import P.M81629

@[expose] public section

open Filter Topology Asymptotics
open scoped NNReal
noncomputable section

namespace w357961.w075803.w829237
open w352097
variable {R : w913560} {S : v232698 R} {x x' : S.w769829} {y y' : ℕ → S.A.M.F}

theorem w448551 (h : S.v208099 y x) (fin : ∀ i, S.A.w152852 (y' i)) {ρ : ℕ → ℕ} (w501155 : ∀ i, w904492.w327685 (y' i) (ρ i))
    (hρ : (fun i => (ρ i : ℝ)) =O[(R.U : Filter ℕ)] fun i => R.J i ^ (1 / 10 : ℝ))
    (w305471 : Tendsto (fun i => dist (y i) (y' i) / S.lam i) (R.U : Filter ℕ) (𝓝 0)) {c : ℝ}
    (height : ∀ ε > 0, ∀ᶠ i in (R.U : Filter ℕ), S.d.D (y' i) / ((S.lam i : ℝ) ^ 2 * R.J i) ≤ c + ε) :
    S.v208099 y' x ∧ S.ht y' ≤ c := by
  have diff : (fun i => (y i).v463997 - (y' i).v463997) =O[(R.U : Filter ℕ)] fun i => dist (y i) (y' i) :=
    .of_bound' (.of_forall fun i => (w560912.w869930 (w136977 S.A) _ _).trans (le_abs_self _))
  have mean : (fun i => (y' i).v463997) =o[(R.U : Filter ℕ)] fun i => (S.lam i : ℝ) := by
    simpa using h.1.mean.sub (diff.trans_isLittleO (w118561 S w305471))
  have bound : (fun i => S.d.D (y' i)) =O[(R.U : Filter ℕ)] fun i => (S.lam i : ℝ) ^ 2 * R.J i := by
    refine .of_bound (c + 1) ?_
    filter_upwards [height 1 one_pos, w627796 S] with i hi pos
    rwa [Real.norm_of_nonneg (S.d.w285291 (fin i)), Real.norm_of_nonneg pos.le, ← div_le_iff₀ pos]
  have adm : S.w668408 y' := ⟨fin, ⟨ρ, w501155, hρ⟩, mean, bound⟩
  exact ⟨h.v886026 adm w305471,
    le_of_forall_pos_le_add fun ε hε => le_of_tendsto (v232698.w668408.w809363 adm).1 (height ε hε)⟩

theorem w582311 (h : S.v208099 y x) (h' : S.v208099 y x') : x = x' :=
  eq_of_dist_eq_zero (tendsto_nhds_unique (h.w844922 h') (by simpa only [dist_self, zero_div] using
    tendsto_const_nhds))

theorem w124407 (h : S.v208099 y x) {n : ℕ → ℕ}
    (approx : ∀ ε > 0, ∃ a, ∃ x' ∈ S.w083006 a, dist x x' < ε ∧
      ∀ᶠ i in (R.U : Filter ℕ), ⌈(a : ℝ) * S.lam i⌉₊ ≤ n i) :
    Tendsto (fun i => dist (y i) ((y i).v311397 (n i)) / S.lam i) (R.U : Filter ℕ) (𝓝 0) := by
  refine tendsto_order.2 ⟨fun ε hε => .of_forall fun i => hε.trans_le (by positivity), fun ε hε => ?_⟩
  obtain ⟨a, x', ⟨b, rep, w501155⟩, close, range⟩ := approx (ε / 2) (half_pos hε)
  filter_upwards [w501155, range, (h.w844922 rep).eventually_lt_const close] with i hb hn hi
  have tail := w560912.w813828 (x := y i) (R := n i) (hb.v558824 hn).w694196
  have := div_le_div_of_nonneg_right tail (Nat.cast_nonneg (S.lam i))
  rw [mul_div_assoc] at this
  linarith

theorem w154547 (h : S.v208099 y x) {n : ℕ → ℕ}
    (hn : (fun i => (n i : ℝ)) =O[(R.U : Filter ℕ)] fun i => R.J i ^ (1 / 10 : ℝ))
    (approx : ∀ ε > 0, ∃ a, ∃ x' ∈ S.w083006 a, dist x x' < ε ∧
      ∀ᶠ i in (R.U : Filter ℕ), ⌈(a : ℝ) * S.lam i⌉₊ ≤ n i) :
    ∃ y', S.v208099 y' x ∧ S.ht y' ≤ S.ht y ∧ ∀ i, w904492.w327685 (y' i) (n i) := by
  obtain ⟨ρ, w501155, -⟩ := h.1.range
  have w980239 := fun i => w755830 (w501155 i) (n i)
  have main := w448551 h (fun i => (h.1.fin i).v311397 (n i)) w980239 hn (w124407 h approx) (c := S.ht y)
    fun ε hε => by
      filter_upwards [(v232698.w668408.w809363 h.1).1.eventually_le_const (lt_add_of_pos_right _ hε), w627796 S]
        with i hi pos
      exact (div_le_div_of_nonneg_right (S.d.w969329 (h.1.fin i) _) pos.le).trans hi
  exact ⟨_, main.1, main.2, w980239⟩

variable (S) in
theorem w772591 :
    (fun i => ((S.lam i ^ 2 : ℕ) : ℝ)) =O[(R.U : Filter ℕ)] fun i => R.J i ^ (1 / 10 : ℝ) := by
  refine .of_bound' ?_
  filter_upwards [R.hU S.w084376, w388164 R] with i hi w513829
  have square : R.J i ^ (1 / 10 : ℝ) = (R.J i ^ (1 / 20 : ℝ)) ^ 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]
    norm_num
  rw [Real.norm_natCast, square, Nat.cast_pow]
  exact (pow_le_pow_left₀ (Nat.cast_nonneg _) hi 2).trans (le_abs_self _)

theorem w808460 (hx : x ∈ S.w733139) (h : S.v208099 y x) :
    ∃ y', S.v208099 y' x ∧ S.ht y' ≤ S.ht y ∧ ∀ i, w904492.w327685 (y' i) (S.lam i ^ 2) := by
  refine w154547 h (w772591 S) fun ε hε => ?_
  obtain ⟨x', hx', close⟩ := Metric.mem_closure_iff.1 hx.2 ε hε
  obtain ⟨a, ha⟩ := Set.mem_iUnion.1 hx'
  refine ⟨a, x', ha, close, ((w838450 S).eventually_ge_atTop a).mono fun i hi => Nat.ceil_le.2 ?_⟩
  rw [Nat.cast_pow, sq]
  exact mul_le_mul_of_nonneg_right hi (Nat.cast_nonneg _)

theorem w650739 (h : S.v208099 y x) {c : ℝ}
    (approx : ∀ ε > 0, ∃ x' ∈ S.w733139, ∃ y', S.v208099 y' x' ∧ dist x x' < ε ∧ S.ht y' < c + ε) :
    ∃ y', S.v208099 y' x ∧ S.ht y' ≤ c := by
  have step : ∀ k : ℕ, ∃ w : ℕ → S.A.M.F, (∀ i, S.A.w152852 (w i) ∧ w904492.w327685 (w i) (S.lam i ^ 2)) ∧
      ∀ᶠ i in (R.U : Filter ℕ), dist (y i) (w i) / S.lam i < 1 / ((k : ℝ) + 1) ∧
        S.d.D (w i) / ((S.lam i : ℝ) ^ 2 * R.J i) < c + 1 / ((k : ℝ) + 1) := fun k => by
    obtain ⟨x', w050328, y', rep, close, low⟩ := approx _ (Nat.one_div_pos_of_nat (n := k))
    obtain ⟨w, w177215, le, w501155⟩ := w808460 w050328 rep
    exact ⟨w, fun i => ⟨w177215.1.fin i, w501155 i⟩, ((h.w844922 w177215).eventually_lt_const close).and
      ((v232698.w668408.w809363 w177215.1).1.eventually_lt_const (le.trans_lt low))⟩
  choose w good small using step
  obtain ⟨m, hm, diag⟩ := w859952 R.U R.hU _ small
  have w018069 : Tendsto (fun i => 1 / ((m i : ℝ) + 1)) (R.U : Filter ℕ) (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat.comp hm
  refine ⟨fun i => w (m i) i, w448551 h (fun i => (good _ i).1) (fun i => (good _ i).2) (w772591 S)
    (squeeze_zero' (.of_forall fun i => by positivity) (diag.mono fun i hi => (hi _ le_rfl).1.le) w018069)
    fun ε hε => ?_⟩
  filter_upwards [diag, w018069.eventually_le_const hε] with i hi small
  linarith [(hi _ le_rfl).2]

variable (S) in
theorem w216309 (a : ℝ≥0) : LipschitzWith 1 (S.w179099 a) :=
  (w758492.w364122 _ 1 (S.w743507 a) (S.w291664 a)).choose_spec.1

theorem w346638 {a : ℝ≥0} (h : S.v208099 y x)
    (keep : ∀ᶠ i in (R.U : Filter ℕ), (y i).v311397 (a * S.lam i) = y i) : S.w179099 a x = x := by
  obtain ⟨y', rep, -, close, -⟩ := h.v311397 a
  refine w582311 rep (h.v886026 rep.1 ?_)
  have bound := h.w795797.2.2.add (w815415 S (f := fun _ => 3) (.of_forall fun _ => le_rfl))
  rw [add_zero] at bound
  refine squeeze_zero' (.of_forall fun i => by positivity) (keep.mono fun i hi => ?_) bound
  have := close i
  rw [hi] at this
  rw [← add_div]
  exact div_le_div_of_nonneg_right ((dist_triangle_right _ _ (y i).w219048).trans (by linarith)) (Nat.cast_nonneg _)

theorem w875469 {a a' : ℝ≥0} (h : x ∈ S.w083006 a) (ha : a + 1 ≤ a') : S.w179099 a' x = x := by
  obtain ⟨y, rep, w501155⟩ := h
  refine w346638 rep ?_
  filter_upwards [w501155, w582702 S] with i hi h₁
  refine w560912.v804745.w630759 (hi.w694196.mono ?_)
  have h₂ := Nat.ceil_lt_add_one (show 0 ≤ (a : ℝ) * S.lam i by positivity)
  have h₃ := mul_le_mul_of_nonneg_right (NNReal.coe_le_coe.2 ha) (Nat.cast_nonneg (S.lam i))
  push_cast at h₃ ⊢
  linarith

end w357961.w075803.w829237
