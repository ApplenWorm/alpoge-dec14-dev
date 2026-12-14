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
  let e := Fintype.equivFin (Σ k, Fin (B k))
  refine ⟨_, fun b => (e.symm b).1, fun f => ?_⟩
  rw [e.symm.sum_comp fun s => f s.1, Fintype.sum_sigma]
  simp

theorem w241017 {t v : ℝ} (ht : 0 < t) (w573381 : 0 < v) : ∃ B : ℕ, B * v < t ∧ t ≤ B * v + v := by
  obtain ⟨B, hB⟩ := Nat.exists_eq_add_one.2 (Nat.ceil_pos.2 (div_pos ht w573381))
  have h₁ : (B : ℝ) < t / v := Nat.lt_ceil.1 (by omega)
  have h₂ := Nat.le_ceil (t / v)
  rw [hB, div_le_iff₀ w573381] at h₂
  push_cast at h₂
  exact ⟨B, (lt_div_iff₀ w573381).1 h₁, by linarith⟩

theorem w589682 {u : ℕ → ℕ} {w : ℝ}
    (h : Tendsto (fun i => Real.log (u i) / R.J i) (R.U : Filter ℕ) (𝓝 w)) : R.v860484 (w220534 u) := by
  refine ⟨w + 1, ?_⟩
  filter_upwards [h.eventually (gt_mem_nhds (lt_add_one w)), w913560.w508728.eventually_gt_atTop 0] with i hi w513829
  rw [div_lt_iff₀ w513829] at hi
  simpa using (Real.le_exp_log (u i)).trans (Real.exp_le_exp.2 hi.le)

theorem w038148 {u : ℕ → ℕ} {w : ℝ} (hw : 0 < w)
    (h : Tendsto (fun i => Real.log (u i) / R.J i) (R.U : Filter ℕ) (𝓝 w)) :
    ∀ᶠ i in (R.U : Filter ℕ), 2 ≤ u i := by
  filter_upwards [h.eventually (lt_mem_nhds hw)] with i hi
  by_contra hu
  have : u i = 0 ∨ u i = 1 := by omega
  rcases this with e | e <;> simp [e] at hi

theorem w865311 {u : ℕ → ℕ} {w : ℝ} (hw : 0 < w)
    (h : Tendsto (fun i => Real.log (u i) / R.J i) (R.U : Filter ℕ) (𝓝 w)) : (v921748.fin u).v364617 R :=
  ⟨w038148 hw h, w589682 h, fun _ e => nomatch e⟩

theorem w529017 {κ : Type} (s : Finset κ) {u : κ → ℕ → ℕ} (h0 : ∀ b i, 0 < u b i) {w : ℝ}
    (h : ∀ b, Tendsto (fun i => Real.log (u b i) / R.J i) (R.U : Filter ℕ) (𝓝 w)) (r : ℕ) :
    Tendsto (fun i => Real.log (∏ b ∈ s, u b i ^ r : ℕ) / R.J i) (R.U : Filter ℕ) (𝓝 (∑ _b ∈ s, r * w)) := by
  refine (tendsto_finsetSum s fun b _ => (h b).const_mul (r : ℝ)).congr fun i => ?_
  rw [Nat.cast_prod, Real.log_prod fun b _ => by exact_mod_cast (pow_pos (h0 b i) r).ne', Finset.sum_div]
  exact Finset.sum_congr rfl fun b _ => by rw [Nat.cast_pow, Real.log_pow, mul_div_assoc]

theorem w184001 {Q Q' : ℕ → ℕ} {Z Z' : w453644} (h : R.v341837 Q Z Z')
    (hd : ∀ᶠ i in (R.U : Filter ℕ), Q' i ∣ Q i) : R.v341837 Q' Z Z' :=
  w913560.w045432.mono' h (Eventually.of_forall fun _ => measureReal_nonneg) (hd.mono fun _ hi =>
    measureReal_mono fun _ hω hc => hω (hc.of_dvd (Int.natCast_dvd_natCast.2 hi)))

theorem w951764 (d : w370565.w194980 R) {m : ℕ} (c : Fin m → d.ι) {u : Fin m → ℕ → ℕ} (h0 : ∀ b i, 0 < u b i)
    {w : ℝ} (hw : 0 < w) (hu : ∀ b, Tendsto (fun i => Real.log (u b i) / R.J i) (R.U : Filter ℕ) (𝓝 w))
    (hcop : ∀ i, Pairwise fun b b' => Nat.Coprime (u b i) (u b' i)) {r : ℕ} (hr : 0 < r)
    (ht : ∀ k, ∑ b with c b = k, r * w < d.t k) :
    ∃ H : Fin m → Set w675311, w913560.w686907 H ∧
      ∀ b, ∀ g ∈ H b, ∀ α, d.w683382 α = c b → R.v341837 (fun i => u b i ^ r) (d.Z α) (g • d.Z α) := by
  refine w913560.w361043 (fun α => (d.w024166 (d.w683382 α)).1 ⟨α, rfl⟩) d.w683382 c (fun b i => u b i ^ r) ?_
    (d.w405995 (fun k i => ∏ b with c b = k, u b i ^ r) (fun k i => ?_) fun k => ?_)
  · filter_upwards [eventually_all.2 fun b => w038148 hw (hu b)] with i hi
    exact ⟨fun b => (hi b).trans (Nat.le_self_pow hr.ne' _), fun b b' h => Nat.Coprime.pow r r (hcop i h)⟩
  · exact Finset.prod_pos fun b _ => pow_pos (h0 b i) r
  · have w919816 := w529017 (Finset.univ.filter fun b => c b = k) h0 hu r
    exact ⟨w589682 w919816, (w913560.v999886 w919816).trans_lt (ht k)⟩

theorem v950857 (W : w678855 R) {𝔖 : Set (ℕ → ℝ)} {Ps : ℕ → Finset ℕ} (w054873 : ∀ i, Ps i ⊆ R.w247121 i)
    (w926297 : ∀ P : ℕ → ℕ, (∀ᶠ i in (R.U : Filter ℕ), P i ∈ Ps i) → W.w767388 𝔖 P)
    (ok : (v921748.fin fun i => ∏ P ∈ Ps i, P).v364617 R) {σ : Type} [Fintype σ] (hσ : Fintype.card σ ≤ 2)
    {z : σ → ℕ → ℝ} (hz : ∀ α, w678855.v298554 R 𝔖 (z α) ∧ 0 < R.v115716 (z α)) {Z : σ → w453644} (h : R.v490046 Z z)
    {r : ℕ} (hr : 0 < r) (G : Subgroup w675311)
    (hG : ∀ g ∈ G, ∀ α, R.v341837 (fun i => (∏ P ∈ Ps i, P) ^ r) (Z α) (g • Z α)) :
    ∃ p : W.B (.fin fun i => ∏ P ∈ Ps i, P), (∀ g ∈ G, g • p = p) ∧
      dist p (W.ν _ ((r : ℝ≥0) • W.K Z fun p => top R.n 1 p.2)) ≤ w507849 R.n r * r * √W.w020316 := by
  have : IsIsometricSMul G (W.B (.fin fun i => ∏ P ∈ Ps i, P)) := ⟨fun g => isometry_smul _ (g : w675311)⟩
  obtain ⟨p, fix, w305471⟩ := v767560.w928693 (G := G)
    (W.ν (.fin fun i => ∏ P ∈ Ps i, P) ((r : ℝ≥0) • W.K Z fun p => top R.n 1 p.2)) (w507849 R.n r * r * √W.w020316)
    fun g => by
      rw [Subgroup.smul_def, ← W.w628312 _ _ _ ok, W.w953400, W.w802798 _ _ _ fun α => ⟨_, h.w905906 α⟩, dist_comm]
      refine W.w093220 Ps _ _ _ (fun i P hP => (Finset.mem_filter.1 (w054873 i hP)).2) ok fun P hP => ?_
      refine W.w733652 (hP.mono fun i hi => w054873 i hi) (w926297 P hP) hσ hz h (h.smul g) hr fun α => ?_
      exact w184001 (hG g g.2 α) (hP.mono fun i hi => pow_dvd_pow_of_dvd (Finset.dvd_prod_of_mem _ hi) r)
  exact ⟨p, fun g hg => fix ⟨g, hg⟩, w305471⟩

end w357961.w075803.w255221
