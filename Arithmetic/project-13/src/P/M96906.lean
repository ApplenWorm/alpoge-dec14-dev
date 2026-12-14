module

public import P.M81763

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators

namespace w357961.w075803.w261963
open w255221
variable {R : w913560} {σ : Type} [Fintype σ]

theorem w669690 (W : w678855 R) {Z : σ → w453644} (h : w678855.w889322 R Z) :
    ∃ C : ℝ, ∀ a a' : σ × Fin R.n → ℝ≥0, (∀ p, |(a p : ℝ) - a' p| ≤ 1) → dist (W.K Z a) (W.K Z a') ≤ C := by
  refine ⟨√(∑ _α : σ, ∑ j : Fin R.n, ∑ j' : Fin R.n, (min (j : ℕ) j' + 1) * W.κ), fun a a' ha => ?_⟩
  refine Real.le_sqrt_of_sq_le ?_
  rw [W.w526279 h]
  refine Finset.sum_le_sum fun α _ => Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun j' _ => ?_
  refine mul_le_of_le_one_left (mul_nonneg (by positivity) W.w664480.le) ((le_abs_self _).trans ?_)
  rw [abs_mul]
  exact (mul_le_of_le_one_left (abs_nonneg _) (ha _)).trans (ha _)

omit [Fintype σ] in
theorem w855721 (o : σ → Fin R.n) (t : σ → ℝ≥0) (r : ℕ) (p : σ × Fin R.n) :
    |(w308083 o (fun α => (⌊(r : ℝ) * t α⌋₊ : ℝ≥0)) p : ℝ) - ((r : ℝ≥0) • w308083 o t) p| ≤ 1 := by
  simp only [w308083, w939442, Pi.smul_apply, smul_eq_mul]
  split_ifs
  · push_cast
    have h₁ := Nat.floor_le (show (0 : ℝ) ≤ r * t p.1 by positivity)
    have h₂ := Nat.lt_floor_add_one ((r : ℝ) * t p.1)
    exact abs_le.2 ⟨by linarith, by linarith⟩
  · simp

theorem w468971 (W : w678855 R) {Z : σ → w453644} {z} (h : R.v490046 Z z) (o : σ → Fin R.n) {t : σ → ℝ≥0}
    (ht : ∀ α, 0 < t α) {e : ℝ} (he : 0 < e) :
    ∃ (r : ℕ) (k : σ → ℕ), 0 < r ∧ (∀ α, 0 < k α ∧ (k α : ℝ) ≤ r * t α) ∧
      v240138 W Z z k (w308083 o fun α => k α) (e * r) ∧
      dist (W.K Z (w308083 o fun α => k α)) ((r : ℝ≥0) • W.K Z (w308083 o t)) ≤ e * r := by
  have w002935 := w678855.w889322.w845256 h
  obtain ⟨C, hC⟩ := w669690 W w002935
  have w641148 : ∀ {s : ℝ}, 0 < s → ∀ c : ℝ, ∀ᶠ r : ℕ in atTop, c ≤ r * s := fun hs c =>
    (tendsto_natCast_atTop_atTop.atTop_mul_const hs).eventually_ge_atTop c
  obtain ⟨r, hr, one, w278090, step⟩ := ((eventually_gt_atTop 0).and ((eventually_all.2 fun α =>
    w641148 (NNReal.coe_pos.2 (ht α)) 1).and ((w641148 he C).and (W.w027821 (σ := σ) (∑ α, t α) he)))).exists
  have hk : ∀ α, (⌊(r : ℝ) * t α⌋₊ : ℝ) ≤ r * t α := fun α => Nat.floor_le (by positivity)
  refine ⟨r, fun α => ⌊(r : ℝ) * t α⌋₊, hr, fun α => ⟨Nat.floor_pos.2 (one α), hk α⟩,
    fun P Z₂ hP hg h₂ hc => step o _ (fun α => (hk α).trans ?_) hP hg (w108209 z) h h₂ hc, ?_⟩
  · exact mul_le_mul_of_nonneg_left
      (Finset.single_le_sum (f := fun α => (t α : ℝ)) (fun α _ => (t α).coe_nonneg) (Finset.mem_univ α))
      r.cast_nonneg
  · rw [← W.w340089 w002935, mul_comm e]
    exact (hC _ _ (w855721 o t r)).trans w278090

theorem w755088 {a b c : ℕ → ℕ} (W : w370565 R a b c) {Z : σ → w453644} {z} (h : R.v490046 Z z)
    (o : σ → Fin R.n) {t : σ → ℝ≥0} (ht : ∀ α, 0 < t α ∧ t α ≤ R.v115716 (z α)) {e v : ℝ} (he : 0 < e) (w573381 : 0 < v) :
    ∃ τ : W.tow678855.v001272, τ.m * v ≤ 1 ∧ τ.𝔞 = v * (w225675 (W.K Z (w308083 o t)) + 2 * e) ∧
      ∀ x, w530770 x (W.K Z (w308083 o t)) - (v * w225675 (W.K Z (w308083 o t)) + 2 * e) * w225675 x ≤ τ.w464261 x := by
  set ω := W.K Z (w308083 o t)
  obtain ⟨r, k, hr, hk, st, close⟩ := w468971 W.tow678855 h o (fun α => (ht α).1) he
  obtain ⟨m, hm, hm'⟩ := w241017 one_pos w573381
  have hr' : (0 : ℝ) < r := Nat.cast_pos.2 hr
  have w919816 : ∀ α, m * (k α * (v / r)) < R.v115716 (z α) := fun α => by
    have hα : (0 : ℝ) < t α := (ht α).1
    calc m * (k α * (v / r)) ≤ m * (r * t α * (v / r)) := by gcongr; exact (hk α).2
      _ = m * v * t α := by field_simp
      _ < 1 * t α := by gcongr
      _ ≤ R.v115716 (z α) := (one_mul _).trans_le (ht α).2
  obtain ⟨u, pt, ok, w073250, w495215, fixed, w305471⟩ := w455671 W h st (fun α => (hk α).1) m (div_pos w573381 hr') w919816
  have w040689 : ∀ β, dist (pt β) (W.ν _ ((r : ℝ≥0) • ω)) ≤ r * (2 * e) := fun β => by
    have := (dist_triangle _ _ _).trans (add_le_add (w305471 β) ((W.w623901 _ _ _ (ok β).1).trans close))
    linarith
  have w197232 : ∀ β, (v921748.fin (u β)).depth R * dist (pt β) (W.ν _ 0) ≤ v * (w225675 ω + 2 * e) := fun β => by
    have h₁ := w514248 W.tow678855 (ok β).1 _ _ (w040689 β)
    rw [(ok β).2, div_mul_eq_mul_div, div_le_iff₀ hr', mul_assoc]
    refine mul_le_mul_of_nonneg_left (h₁.trans_eq ?_) w573381.le
    rw [NNReal.coe_natCast, ← mul_add, mul_comm]
  refine ⟨⟨m, u, pt, fun β => (ok β).1, fun β β' h => Eventually.of_forall fun i => w073250 i h, w495215, fixed, _, w197232⟩,
    hm.le, rfl, fun x => ?_⟩
  have one : ∀ β, v * (w530770 x ω - 2 * e * w225675 x) ≤ (v921748.fin (u β)).depth R * W.w427330 _ x (pt β) := fun β => by
    rw [(ok β).2]
    refine le_trans (le_of_eq ?_)
      (mul_le_mul_of_nonneg_left (w916868 W.tow678855 (ok β).1 x _ _ (w040689 β)) (div_pos w573381 hr').le)
    rw [NNReal.coe_natCast]
    field_simp
  have total := Finset.sum_le_sum fun β (_ : β ∈ Finset.univ) => one β
  rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, ← mul_assoc, mul_sub] at total
  refine le_trans ?_ total
  have round : (1 - m * v) * w530770 x ω ≤ v * (w225675 x * w225675 ω) := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    exact mul_le_mul (abs_le.2 ⟨by linarith, by linarith⟩) (w593988.w248048 x ω) (abs_nonneg _) w573381.le
  have tail : m * v * (2 * e * w225675 x) ≤ 2 * e * w225675 x :=
    mul_le_of_le_one_left (mul_nonneg (by positivity) dist_nonneg) hm.le
  linarith

theorem w481041 (M A : ℝ) {ε : ℝ} (hε : 0 < ε) : ∃ v : ℝ, 0 < v ∧ v * M ≤ ε ∧ A * v ^ (1 / 4 : ℝ) ≤ ε := by
  have h₁ : Tendsto (fun v : ℝ => v * M) (𝓝 0) (𝓝 0) :=
    (by fun_prop : Continuous fun v : ℝ => v * M).tendsto' 0 0 (by simp)
  have h₂ : Tendsto (fun v : ℝ => A * v ^ (1 / 4 : ℝ)) (𝓝 0) (𝓝 0) :=
    (by fun_prop (disch := norm_num) : Continuous fun v : ℝ => A * v ^ (1 / 4 : ℝ)).tendsto' 0 0 (by simp)
  have h := ((h₁.eventually_le_const hε).and (h₂.eventually_le_const hε)).filter_mono
    (nhdsWithin_le_nhds (s := Set.Ioi 0))
  exact (eventually_mem_nhdsWithin.and h).exists

theorem w401384 {m v : ℝ} (hm : 0 ≤ m) (w573381 : 0 < v) (h : m * v ≤ 1) : m ^ (3 / 4 : ℝ) * v ≤ v ^ (1 / 4 : ℝ) := by
  have split : v = v ^ (3 / 4 : ℝ) * v ^ (1 / 4 : ℝ) := by
    rw [← Real.rpow_add w573381]
    norm_num
  conv_lhs => rw [split, ← mul_assoc, ← Real.mul_rpow hm w573381.le]
  exact mul_le_of_le_one_left (by positivity) (Real.rpow_le_one (by positivity) h (by norm_num))

end w357961.w075803.w261963
