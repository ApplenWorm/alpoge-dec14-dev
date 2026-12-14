module

public import P.M81763

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators

namespace w357961.w075803.w261963
open w255221
variable {R : w913560} {σ : Type} [Fintype σ]

theorem w669690 (W : w678855 R) {Z : σ → w453644} (h : w678855.w889322 R Z) :
    ∃ C : ℝ, ∀ a a' : σ × Fin R.n → ℝ≥0, (∀ p, |(a p : ℝ) - a' p| ≤ 1) →
      dist (W.K Z a) (W.K Z a') ≤ C := by
  refine ⟨1 + ∑ α : σ, ∑ j : Fin R.n, ∑ j' : Fin R.n, ((min (j : ℕ) j' + 1) * W.κ : ℝ),
    fun a a' ha => ?_⟩
  nlinarith [sq_nonneg (dist (W.K Z a) (W.K Z a') - 1), (W.w526279 h a a').trans_le
    (Finset.sum_le_sum fun α _ => Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun j' _ =>
      mul_le_of_le_one_left (mul_nonneg (by positivity) W.w664480.le)
        (by nlinarith [abs_le.1 (ha (α, j)), abs_le.1 (ha (α, j'))]))]

omit [Fintype σ] in
theorem w855721 (o : σ → Fin R.n) (t : σ → ℝ≥0) (r : ℕ) (p : σ × Fin R.n) :
    |(w308083 o (fun α => (⌊(r : ℝ) * t α⌋₊ : ℝ≥0)) p : ℝ) - ((r : ℝ≥0) • w308083 o t) p| ≤ 1 := by
  simp only [w308083, w939442, Pi.smul_apply, smul_eq_mul]
  split_ifs
  · push_cast
    have := Nat.lt_floor_add_one ((r : ℝ) * t p.1)
    have := Nat.floor_le (by positivity : (0 : ℝ) ≤ r * t p.1)
    rw [abs_le]; constructor <;> linarith
  · simp

theorem w468971 (W : w678855 R) {Z : σ → w453644} {z} (h : R.v490046 Z z) (o : σ → Fin R.n)
    {t : σ → ℝ≥0} (ht : ∀ α, 0 < t α) {e : ℝ} (he : 0 < e) :
    ∃ (r : ℕ) (k : σ → ℕ), 0 < r ∧ (∀ α, 0 < k α ∧ (k α : ℝ) ≤ r * t α) ∧
      v240138 W Z z k (w308083 o fun α => k α) (e * r) ∧
      dist (W.K Z (w308083 o fun α => k α)) ((r : ℝ≥0) • W.K Z (w308083 o t)) ≤ e * r := by
  have hF := w678855.w889322.w845256 h
  obtain ⟨C, hC⟩ := w669690 W hF
  have hN := tendsto_natCast_atTop_atTop (R := ℝ)
  have ev : ∀ᶠ r : ℕ in atTop, (∀ α, 1 ≤ (r : ℝ) * t α) ∧ C ≤ e * r ∧ 0 < r := by
    refine (eventually_all.2 fun α => (hN.eventually_ge_atTop (1 / t α)).mono fun r hr => ?_).and
      (((hN.eventually_ge_atTop (C / e)).mono fun r hr => ?_).and (eventually_gt_atTop 0))
    · rwa [div_le_iff₀ (NNReal.coe_pos.2 (ht α))] at hr
    · rw [div_le_iff₀ he] at hr; linarith
  obtain ⟨r, hr, hr1, w367731, hr0⟩ := ((W.w027821 (σ := σ) _ he).and ev).exists
  have hk : ∀ α, (⌊(r : ℝ) * t α⌋₊ : ℝ) ≤ r * t α := fun α => Nat.floor_le (by positivity)
  refine ⟨r, fun α => ⌊(r : ℝ) * t α⌋₊, hr0, fun α => ⟨Nat.floor_pos.2 (hr1 α), hk α⟩,
    fun P Z₂ hP hG hc => hr o _ (fun α => (hk α).trans (by
      gcongr; exact Finset.single_le_sum (fun β _ => (t β).2) (Finset.mem_univ α))) hP hG
      (w108209 z) h hc, ?_⟩
  rw [← W.w340089 hF]
  exact (hC _ _ (w855721 o t r)).trans w367731

theorem w755088 {a b c : ℕ → ℕ} (W : w370565 R a b c) {Z : σ → w453644} {z} (h : R.v490046 Z z)
    (o : σ → Fin R.n) {t : σ → ℝ≥0} (ht : ∀ α, 0 < t α ∧ t α ≤ R.v115716 (z α)) {e v : ℝ} (he : 0 < e)
    (w573381 : 0 < v) :
    ∃ τ : W.tow678855.v001272, τ.m * v ≤ 1 ∧ τ.𝔞 = v * (w225675 (W.K Z (w308083 o t)) + 2 * e) ∧
      ∀ x, w530770 x (W.K Z (w308083 o t)) - (v * w225675 (W.K Z (w308083 o t)) + 2 * e) * w225675 x ≤ τ.w464261 x := by
  set ω := W.K Z (w308083 o t)
  obtain ⟨r, k, hr0, hk, st, hd⟩ := w468971 W.tow678855 h o (fun α => (ht α).1) he
  set m := ⌈1 / v - 1⌉₊
  have h1 : 1 - v ≤ m * v := by
    have := Nat.le_ceil (1 / v - 1); rw [sub_le_iff_le_add, div_le_iff₀ w573381] at this; nlinarith
  have h2 : (m : ℝ) * v < 1 := by
    rcases le_or_gt (1 / v - 1) 0 with h0 | h0
    · simp [m, Nat.ceil_eq_zero.2 h0]
    · have := Nat.ceil_lt_add_one h0.le; rwa [sub_add_cancel, lt_div_iff₀ w573381] at this
  have hr : (0 : ℝ) < r := Nat.cast_pos.2 hr0
  set w := v / r
  have hw : 0 < w := div_pos w573381 hr
  have hwr : w * r = v := div_mul_cancel₀ _ hr.ne'
  obtain ⟨u, pt, w618899, hcop, hsq, hfix, w752278⟩ :=
    w455671 W h st (fun α => (hk α).1) m hw fun α =>
    calc (m : ℝ) * (k α * w) ≤ m * (r * t α * w) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hk α).2 hw.le) m.cast_nonneg
      _ = t α * (m * v) := by linear_combination (m * t α : ℝ) * hwr
      _ < t α * 1 := mul_lt_mul_of_pos_left h2 (NNReal.coe_pos.2 (ht α).1)
      _ ≤ _ := by rw [mul_one]; exact (ht α).2
  have w305471 : ∀ β, dist (pt β) (W.ν _ ((r : ℝ≥0) • ω)) ≤ e * r + e * r := fun β =>
    (dist_triangle _ _ _).trans (add_le_add (w752278 β) ((W.w623901 _ _ _ (w618899 β).1).trans hd))
  refine ⟨⟨m, u, pt, fun β => (w618899 β).1, fun β β' w713276 => ?_, hsq, hfix, v * (w225675 ω + 2 * e),
    fun β => ?_⟩, h2.le, rfl, fun x => ?_⟩
  · simp only [v921748.w712102]; exact Eventually.of_forall fun i => hcop i w713276
  · rw [(w618899 β).2]
    have hb := w514248 W.tow678855 (w618899 β).1 ω (r : ℝ≥0) (w305471 β)
    push_cast at hb
    linear_combination mul_le_mul_of_nonneg_left hb hw.le + (w225675 ω + 2 * e) * hwr
  have hb : ∀ β, w * (r * w530770 x ω - w225675 x * (e * r + e * r)) ≤
      (v921748.fin (u β)).depth R * W.w427330 _ x (pt β) := fun β => by
    rw [(w618899 β).2]
    have := w916868 W.tow678855 (w618899 β).1 x ω (r : ℝ≥0) (w305471 β)
    push_cast at this
    exact mul_le_mul_of_nonneg_left this hw.le
  refine le_trans ?_ (Finset.sum_le_sum fun β _ => hb β)
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hI := (le_abs_self _).trans (w593988.w248048 x ω)
  have h0 : 0 ≤ w225675 x := dist_nonneg
  have h3 : (0 : ℝ) ≤ 1 - m * v := by linarith
  linear_combination mul_le_mul_of_nonneg_left hI h3 + mul_le_mul_of_nonneg_right
    (by linarith : 1 - m * v ≤ v) (mul_nonneg h0 (dist_nonneg : 0 ≤ w225675 ω)) +
    mul_nonneg h3 (mul_nonneg (mul_nonneg zero_le_two he.le) h0) -
    (m * (w530770 x ω - 2 * e * w225675 x)) * hwr

theorem w481041 (M A : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ v : ℝ, 0 < v ∧ v * M ≤ ε ∧ A * v ^ (1 / 4 : ℝ) ≤ ε := by
  have h := (((continuous_id.mul continuous_const : Continuous fun v : ℝ => v * M).tendsto' 0 0
    (zero_mul M)).eventually (ge_mem_nhds hε)).and
    (((continuous_const.mul (Real.continuous_rpow_const (by norm_num)) :
      Continuous fun v : ℝ => A * v ^ (1 / 4 : ℝ)).tendsto' 0 0 (by norm_num)).eventually
        (ge_mem_nhds hε))
  obtain ⟨v, ⟨h1, h2⟩, w573381⟩ := ((h.filter_mono nhdsWithin_le_nhds).and
    (self_mem_nhdsWithin : Set.Ioi (0 : ℝ) ∈ 𝓝[>] 0)).exists
  exact ⟨v, w573381, h1, h2⟩

theorem w401384 {m v : ℝ} (hm : 0 ≤ m) (w573381 : 0 < v) (h : m * v ≤ 1) :
    m ^ (3 / 4 : ℝ) * v ≤ v ^ (1 / 4 : ℝ) := by
  calc m ^ (3 / 4 : ℝ) * v = (m * v) ^ (3 / 4 : ℝ) * v ^ (1 / 4 : ℝ) := by
        rw [Real.mul_rpow hm w573381.le, mul_assoc, ← Real.rpow_add w573381]; norm_num
    _ ≤ _ := mul_le_of_le_one_left (by positivity)
      (Real.rpow_le_one (by positivity) h (by norm_num))

end w357961.w075803.w261963
