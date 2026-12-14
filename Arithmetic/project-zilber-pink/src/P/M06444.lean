module
public import P.M84580
public import P.M40987

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators

namespace w357961.w075803.w255221
variable {R : w913560}

theorem w759759 {ι : Type} [Fintype ι] (B : ι → ℕ) :
    ∃ (m : ℕ) (c : Fin m → ι), ∀ f : ι → ℝ, ∑ b, f (c b) = ∑ k, B k * f k := by
  let e := Fintype.equivFin (Σ k : ι, Fin (B k))
  refine ⟨_, fun b => (e.symm b).1, fun f => ?_⟩
  rw [e.symm.sum_comp (fun x => f x.1), Fintype.sum_sigma]
  simp

theorem w241017 {t v : ℝ} (ht : 0 < t) (w573381 : 0 < v) : ∃ B : ℕ, B * v < t ∧ t ≤ B * v + v := by
  have hq : 0 < t / v := div_pos ht w573381
  have h1 : 1 ≤ ⌈t / v⌉₊ := Nat.one_le_iff_ne_zero.2 (Nat.ceil_pos.2 hq).ne'
  refine ⟨⌈t / v⌉₊ - 1, ?_, ?_⟩ <;> push_cast [h1]
  · linarith [(lt_div_iff₀ w573381).1 (show (⌈t / v⌉₊ : ℝ) - 1 < t / v by linarith [Nat.ceil_lt_add_one hq.le])]
  · linarith [(div_le_iff₀ w573381).1 (Nat.le_ceil (t / v))]

theorem w589682 {u : ℕ → ℕ} {w : ℝ}
    (h : Tendsto (fun i => Real.log (u i) / R.J i) (R.U : Filter ℕ) (𝓝 w)) : R.v860484 (w220534 u) := by
  refine ⟨w + 1, ?_⟩
  filter_upwards [h.eventually (gt_mem_nhds (lt_add_one w)), w913560.w508728.eventually_gt_atTop 0] with i hi w513829
  rw [div_lt_iff₀ w513829] at hi
  simpa [w220534] using (Real.le_exp_log _).trans (Real.exp_le_exp.2 hi.le)

theorem w038148 {u : ℕ → ℕ} {w : ℝ} (hw : 0 < w)
    (h : Tendsto (fun i => Real.log (u i) / R.J i) (R.U : Filter ℕ) (𝓝 w)) :
    ∀ᶠ i in (R.U : Filter ℕ), 2 ≤ u i := by
  filter_upwards [h.eventually (lt_mem_nhds hw)] with i hi
  by_contra hlt
  obtain h' | h' : u i = 0 ∨ u i = 1 := by omega
  all_goals simp [h'] at hi

theorem w865311 {u : ℕ → ℕ} {w : ℝ} (hw : 0 < w)
    (h : Tendsto (fun i => Real.log (u i) / R.J i) (R.U : Filter ℕ) (𝓝 w)) : (v921748.fin u).v364617 R :=
  ⟨w038148 hw h, w589682 h, fun _ h' => nomatch h'⟩

theorem w529017 {κ : Type} (s : Finset κ) {u : κ → ℕ → ℕ} (h0 : ∀ b i, 0 < u b i) {w : ℝ}
    (h : ∀ b, Tendsto (fun i => Real.log (u b i) / R.J i) (R.U : Filter ℕ) (𝓝 w)) (r : ℕ) :
    Tendsto (fun i => Real.log (∏ b ∈ s, u b i ^ r : ℕ) / R.J i) (R.U : Filter ℕ) (𝓝 (∑ _b ∈ s, r * w)) := by
  refine (tendsto_finsetSum s fun b _ => (h b).const_mul (r : ℝ)).congr fun i => ?_
  push_cast
  rw [Real.log_prod fun b _ => pow_ne_zero _ (Nat.cast_ne_zero.2 (h0 b i).ne'), Finset.sum_div]
  simp [Real.log_pow, mul_div_assoc]

theorem w184001 {Q Q' : ℕ → ℕ} {Z Z' : w453644} (h : R.v341837 Q Z Z')
    (hd : ∀ᶠ i in (R.U : Filter ℕ), Q' i ∣ Q i) : R.v341837 Q' Z Z' := by
  refine w913560.w045432.mono' h (Eventually.of_forall fun _ => measureReal_nonneg) ?_
  filter_upwards [hd] with i hi
  exact measureReal_mono fun ω hω hc => hω (Int.ModEq.of_dvd (Int.natCast_dvd_natCast.2 hi) hc)

theorem w951764 (d : w370565.w194980 R) {m : ℕ} (c : Fin m → d.ι) {u : Fin m → ℕ → ℕ} (h0 : ∀ b i, 0 < u b i)
    {w : ℝ} (hw : 0 < w) (hu : ∀ b, Tendsto (fun i => Real.log (u b i) / R.J i) (R.U : Filter ℕ) (𝓝 w))
    (hcop : ∀ i, Pairwise fun b b' => Nat.Coprime (u b i) (u b' i)) {r : ℕ} (hr : 0 < r)
    (ht : ∀ k, ∑ b with c b = k, r * w < d.t k) :
    ∃ H : Fin m → Set w675311, w913560.w686907 H ∧
      ∀ b, ∀ g ∈ H b, ∀ α, d.w683382 α = c b → R.v341837 (fun i => u b i ^ r) (d.Z α) (g • d.Z α) := by
  let Q : d.ι → ℕ → ℕ := fun k i => ∏ b with c b = k, u b i ^ r
  have w146387 : ∀ k i, 1 ≤ Q k i := fun k i =>
    Nat.one_le_iff_ne_zero.2 (Finset.prod_ne_zero_iff.2 fun b _ => pow_ne_zero _ (h0 b i).ne')
  have w670458 : ∀ k, Tendsto (fun i => Real.log (Q k i : ℕ) / R.J i) (R.U : Filter ℕ)
      (𝓝 (∑ b with c b = k, r * w)) := fun k => w529017 _ h0 hu r
  have hunif : R.w733192 d.Z fun α => Q (d.w683382 α) :=
    d.w405995 Q w146387 fun k => ⟨w589682 (w670458 k), (w913560.v999886 (w670458 k)).trans_lt (ht k)⟩
  have two : ∀ᶠ i in (R.U : Filter ℕ), (∀ b, 2 ≤ u b i ^ r) ∧
      Pairwise fun b b' => Nat.Coprime (u b i ^ r) (u b' i ^ r) := by
    filter_upwards [Filter.eventually_all.2 fun b => w038148 hw (hu b)] with i hi
    exact ⟨fun b => (hi b).trans (Nat.le_self_pow hr.ne' _), fun b b' hbb' => (hcop i hbb').pow r r⟩
  exact w913560.w361043 (fun α => ((d.w024166 (d.w683382 α)).1 ⟨α, rfl⟩)) d.w683382 c
    (fun b i => u b i ^ r) two hunif

theorem v950857 (W : w678855 R) {𝔖 : Set (ℕ → ℝ)} {Ps : ℕ → Finset ℕ} (w054873 : ∀ i, Ps i ⊆ R.w247121 i)
    (w926297 : ∀ P : ℕ → ℕ, (∀ᶠ i in (R.U : Filter ℕ), P i ∈ Ps i) → W.w767388 𝔖 P)
    (ok : (v921748.fin fun i => ∏ P ∈ Ps i, P).v364617 R) {σ : Type} [Fintype σ] (hσ : Fintype.card σ ≤ 2)
    {z : σ → ℕ → ℝ} (hz : ∀ α, w678855.v298554 R 𝔖 (z α) ∧ 0 < R.v115716 (z α)) {Z : σ → w453644} (h : R.v490046 Z z)
    {r : ℕ} (hr : 0 < r) (G : Subgroup w675311)
    (hG : ∀ g ∈ G, ∀ α, R.v341837 (fun i => (∏ P ∈ Ps i, P) ^ r) (Z α) (g • Z α)) :
    ∃ p : W.B (.fin fun i => ∏ P ∈ Ps i, P), (∀ g ∈ G, g • p = p) ∧
      dist p (W.ν _ ((r : ℝ≥0) • W.K Z fun p => top R.n 1 p.2)) ≤ w507849 R.n r * r * √W.w020316 := by
  set w727035 : v921748 := .fin fun i => ∏ P ∈ Ps i, P
  set e := w507849 R.n r * r * √W.w020316
  set y : W.X := (r : ℝ≥0) • W.K Z fun p => top R.n 1 p.2
  have sizes : ∀ α, ∃ z, R.v322820 (Z α) z := fun α => ⟨_, h.w905906 α⟩
  have prime : ∀ i, ∀ P ∈ Ps i, P.Prime := fun i P hP => (Finset.mem_filter.1 (w054873 i hP)).2
  have move : ∀ g : G, dist (g • W.ν w727035 y) (W.ν w727035 y) ≤ e := by
    intro g
    have hg := g.2
    rw [Subgroup.smul_def, ← W.w628312 _ _ _ ok, W.w953400, W.w802798 _ _ _ sizes]
    refine W.w093220 Ps _ _ e prime ok fun P hP => ?_
    rw [dist_comm]
    refine W.w733652 (hP.mono fun i hi => w054873 i hi) (w926297 P hP) hσ hz h (h.smul g) hr
      fun α => w184001 (hG g hg α) ?_
    filter_upwards [hP] with i hi
    exact pow_dvd_pow_of_dvd (Finset.dvd_prod_of_mem _ hi) r
  have : IsIsometricSMul G (W.B w727035) := ⟨fun g => isometry_smul (W.B w727035) (g : w675311)⟩
  obtain ⟨p, hfix, hp⟩ := w357961.v767560.w928693 (G := G) (W.ν w727035 y) e move
  exact ⟨p, fun g hg => hfix ⟨g, hg⟩, hp⟩

end w357961.w075803.w255221
