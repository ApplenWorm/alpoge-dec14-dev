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
  have mean : (fun i => (y' i).v463997) =o[(R.U : Filter ℕ)] fun i => (S.lam i : ℝ) := by
    refine IsBigO.trans_isLittleO (.of_bound' (.of_forall fun i => ?_))
      (h.1.mean.abs_left.add (w118561 S w305471))
    have h₁ := abs_sub_abs_le_abs_sub (y' i).v463997 (y i).v463997
    have h₂ := w560912.w869930 (w136977 S.A) (y i) (y' i)
    rw [abs_sub_comm] at h₁
    rw [Real.norm_eq_abs, Real.norm_eq_abs]
    exact le_trans (by linarith) (le_abs_self _)
  have w641148 : (fun i => S.d.D (y' i)) =O[(R.U : Filter ℕ)] fun i => (S.lam i : ℝ) ^ 2 * R.J i := by
    refine .of_bound (c + 1) ?_
    filter_upwards [height 1 one_pos, w627796 S] with i hi hs
    rw [Real.norm_of_nonneg (S.d.w285291 (fin i)), Real.norm_of_nonneg hs.le]
    exact (div_le_iff₀ hs).1 hi
  have adm : S.w668408 y' := ⟨fin, ⟨ρ, w501155, hρ⟩, mean, w641148⟩
  exact ⟨h.v886026 adm w305471, le_of_forall_pos_le_add fun ε hε =>
    le_of_tendsto (v232698.w668408.w809363 adm).1 (height ε hε)⟩

theorem w582311 (h : S.v208099 y x) (h' : S.v208099 y x') : x = x' := by
  obtain ⟨-, b, rfl⟩ := h
  obtain ⟨-, b', rfl⟩ := h'
  rfl

theorem w124407 (h : S.v208099 y x) {n : ℕ → ℕ}
    (approx : ∀ ε > 0, ∃ a, ∃ x' ∈ S.w083006 a, dist x x' < ε ∧
      ∀ᶠ i in (R.U : Filter ℕ), ⌈(a : ℝ) * S.lam i⌉₊ ≤ n i) :
    Tendsto (fun i => dist (y i) ((y i).v311397 (n i)) / S.lam i) (R.U : Filter ℕ) (𝓝 0) := by
  refine tendsto_order.2 ⟨fun a ha => .of_forall fun i => ha.trans_le
    (div_nonneg dist_nonneg (Nat.cast_nonneg _)), fun ε hε => ?_⟩
  obtain ⟨a, x', ⟨z, w744206, hz⟩, close, hn⟩ := approx (ε / 3) (by positivity)
  filter_upwards [(h.w844922 w744206).eventually (gt_mem_nhds close), hz, hn] with i h₁ h₂ h₃
  have w : (z i).v804745 ((n i : ℝ≥0) : ℝ) :=
    h₂.w694196.mono (by rw [NNReal.coe_natCast]; exact_mod_cast h₃)
  have two := w560912.w813828 (x := y i) w
  calc _ ≤ 2 * (dist (y i) (z i) / S.lam i) := by
        rw [mul_div_assoc']
        exact div_le_div_of_nonneg_right two (Nat.cast_nonneg _)
    _ < ε := by linarith

theorem w154547 (h : S.v208099 y x) {n : ℕ → ℕ}
    (hn : (fun i => (n i : ℝ)) =O[(R.U : Filter ℕ)] fun i => R.J i ^ (1 / 10 : ℝ))
    (approx : ∀ ε > 0, ∃ a, ∃ x' ∈ S.w083006 a, dist x x' < ε ∧
      ∀ᶠ i in (R.U : Filter ℕ), ⌈(a : ℝ) * S.lam i⌉₊ ≤ n i) :
    ∃ y', S.v208099 y' x ∧ S.ht y' ≤ S.ht y ∧ ∀ i, w904492.w327685 (y' i) (n i) := by
  obtain ⟨ρ, w501155, -⟩ := h.1.range
  have fin := fun i => (h.1.fin i).v311397 (n i : ℝ≥0)
  have w980239 := fun i => w755830 (w501155 i) (n i)
  have low : ∀ ε > 0, ∀ᶠ i in (R.U : Filter ℕ),
      S.d.D ((y i).v311397 (n i)) / ((S.lam i : ℝ) ^ 2 * R.J i) ≤ S.ht y + ε := fun ε hε => by
    filter_upwards [(v232698.w668408.w809363 (S := S) h.1).1.eventually
      (ge_mem_nhds (lt_add_of_pos_right _ hε)), w627796 S] with i hi hs
    exact (div_le_div_of_nonneg_right (S.d.w969329 (h.1.fin i) _) hs.le).trans hi
  obtain ⟨rep, le⟩ := w448551 h fin w980239 hn (w124407 h approx) low
  exact ⟨_, rep, le, w980239⟩

variable (S) in
theorem w772591 :
    (fun i => ((S.lam i ^ 2 : ℕ) : ℝ)) =O[(R.U : Filter ℕ)] fun i => R.J i ^ (1 / 10 : ℝ) := by
  refine .of_bound' ?_
  filter_upwards [R.hU S.w084376, w388164 R] with i hi w513829
  have e : (R.J i ^ (1 / 20 : ℝ)) ^ 2 = R.J i ^ (1 / 10 : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]
    norm_num
  rw [Real.norm_natCast, Nat.cast_pow, Real.norm_of_nonneg (Real.rpow_nonneg (by linarith) _), ← e]
  gcongr

theorem w808460 (hx : x ∈ S.w733139) (h : S.v208099 y x) :
    ∃ y', S.v208099 y' x ∧ S.ht y' ≤ S.ht y ∧ ∀ i, w904492.w327685 (y' i) (S.lam i ^ 2) := by
  obtain ⟨-, w005232⟩ := hx
  refine w154547 h (n := fun i => S.lam i ^ 2) (w772591 S) fun ε hε => ?_
  obtain ⟨z, hz, close⟩ := Metric.mem_closure_iff.1 w005232 ε hε
  obtain ⟨a, ha⟩ := Set.mem_iUnion.1 hz
  refine ⟨a, z, ha, close, ?_⟩
  filter_upwards [(w838450 S).eventually_ge_atTop (a : ℝ)] with i hi
  refine Nat.ceil_le.2 ?_
  push_cast
  nlinarith [mul_le_mul_of_nonneg_right hi (Nat.cast_nonneg (α := ℝ) (S.lam i))]

private theorem w859952 {U : Ultrafilter ℕ} (hU : (U : Filter ℕ) ≤ atTop) {P : ℕ → ℕ → Prop}
    (hP : ∀ k, ∀ᶠ i in (U : Filter ℕ), P k i) :
    ∃ κ : ℕ → ℕ, ∀ K, ∀ᶠ i in (U : Filter ℕ), K ≤ κ i ∧ P (κ i) i := by
  classical
  refine ⟨fun i => Nat.findGreatest (fun K => ∀ j ≤ K, P j i) i, fun K => ?_⟩
  have all : ∀ᶠ i in (U : Filter ℕ), ∀ j ∈ {j | j ≤ K}, P j i :=
    (Set.finite_le_nat K).eventually_all.2 fun j _ => hP j
  filter_upwards [all, hU (eventually_ge_atTop K)] with i hi w285144
  exact ⟨Nat.le_findGreatest w285144 hi, Nat.findGreatest_spec (P := fun K => ∀ j ≤ K, P j i) w285144 hi _ le_rfl⟩

theorem w650739 (h : S.v208099 y x) {c : ℝ}
    (approx : ∀ ε > 0, ∃ x' ∈ S.w733139, ∃ y', S.v208099 y' x' ∧ dist x x' < ε ∧ S.ht y' < c + ε) :
    ∃ y', S.v208099 y' x ∧ S.ht y' ≤ c := by
  have ε_pos : ∀ k : ℕ, (0 : ℝ) < 1 / ((k : ℝ) + 1) := fun k => by positivity
  choose x' w050328 y'' rep close low using fun k => approx _ (ε_pos k)
  choose z w744206 hz w501155 using fun k => w808460 (w050328 k) (rep k)
  have good : ∀ k : ℕ, ∀ᶠ i in (R.U : Filter ℕ), dist (y i) (z k i) / S.lam i < 1 / ((k : ℝ) + 1) ∧
      S.d.D (z k i) / ((S.lam i : ℝ) ^ 2 * R.J i) < c + 1 / ((k : ℝ) + 1) := fun k =>
    ((h.w844922 (w744206 k)).eventually (gt_mem_nhds (close k))).and
      ((v232698.w668408.w809363 (S := S) (w744206 k).1).1.eventually (gt_mem_nhds ((hz k).trans_lt (low k))))
  obtain ⟨κ, hκ⟩ := w859952 R.hU good
  have small : ∀ ε > 0, ∀ᶠ i in (R.U : Filter ℕ), dist (y i) (z (κ i) i) / S.lam i < ε ∧
      S.d.D (z (κ i) i) / ((S.lam i : ℝ) ^ 2 * R.J i) < c + ε := fun ε hε => by
    obtain ⟨K, hK⟩ := exists_nat_one_div_lt hε
    filter_upwards [hκ K] with i ⟨hi, h₁, h₂⟩
    have : 1 / ((κ i : ℝ) + 1) < ε := (Nat.one_div_le_one_div hi).trans_lt hK
    exact ⟨h₁.trans this, h₂.trans (by linarith)⟩
  exact ⟨_, w448551 h (fun i => (w744206 (κ i)).1.fin i) (fun i => w501155 (κ i) i) (w772591 S)
    (tendsto_order.2 ⟨fun a ha => .of_forall fun i => ha.trans_le (div_nonneg dist_nonneg (Nat.cast_nonneg _)),
      fun a ha => (small a ha).mono fun i hi => hi.1⟩) fun ε hε => (small ε hε).mono fun i hi => hi.2.le⟩

variable (S) in
theorem w216309 (a : ℝ≥0) : LipschitzWith 1 (S.w179099 a) :=
  (w758492.w364122 _ 1 (S.w743507 a) (S.w291664 a)).choose_spec.1

theorem w346638 {a : ℝ≥0} (h : S.v208099 y x)
    (keep : ∀ᶠ i in (R.U : Filter ℕ), (y i).v311397 (a * S.lam i) = y i) : S.w179099 a x = x := by
  have centre := h.w795797.2.2
  obtain ⟨-, ⟨C, hC⟩, rfl⟩ := h
  have bdd : ∃ C, ∀ᶠ i in (R.U : Filter ℕ),
      |1 / (S.lam i : ℝ)| * dist ((y i).v311397 (a * S.lam i)).w219048 0 ≤ C := by
    refine ⟨C, hC.mono fun i hi => le_trans (mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)) hi⟩
    simpa [w352097.w291664, w560912.w598705] using (S.w743507 a i).dist_le_mul (y i) 0
  have e : S.w179099 a (w758492.mk ⟨y, ⟨C, hC⟩⟩) = w758492.mk ⟨_, bdd⟩ :=
    (w758492.w364122 _ 1 (S.w743507 a) (S.w291664 a)).choose_spec.2 _ _ fun _ => rfl
  refine e.trans (w758492.v116813.2 (centre.congr' ?_))
  filter_upwards [keep] with i hi
  show dist (y i) (y i).w219048 / S.lam i = |1 / (S.lam i : ℝ)| * dist ((y i).v311397 (a * S.lam i)).w219048 (y i)
  rw [hi, w226807, dist_comm]

theorem w875469 {a a' : ℝ≥0} (h : x ∈ S.w083006 a) (ha : a + 1 ≤ a') : S.w179099 a' x = x := by
  obtain ⟨y, rep, hy⟩ := h
  refine w346638 rep ?_
  filter_upwards [hy, w582702 S] with i hi hl
  refine (hi.w694196.mono ?_).w630759
  have h₁ := Nat.ceil_lt_add_one (show 0 ≤ (a : ℝ) * S.lam i by positivity)
  have h₂ : (a : ℝ) + 1 ≤ a' := by exact_mod_cast ha
  have h₃ := mul_le_mul_of_nonneg_right h₂ (Nat.cast_nonneg (α := ℝ) (S.lam i))
  push_cast
  nlinarith

end w357961.w075803.w829237
