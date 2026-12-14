import P.M61363

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal

namespace w439130.w772194

section w206673

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  [FiniteDimensional ℝ E] [Nontrivial E] (μ : Measure E) [μ.IsAddHaarMeasure]

private theorem w900109 {S : Set E} {x : E}
    (h : Tendsto (fun r => μ (S ∩ closedBall x r) / μ (closedBall x r)) (𝓝[>] 0) (𝓝 1))
    {η : ℝ} (hη : 0 < η) (w387727 : η ≤ 1) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), μ (closedBall x r) < μ (S ∩ closedBall x r) + μ (ball x (η * r)) := by
  set θ : ℝ≥0∞ := ENNReal.ofReal (η ^ Module.finrank ℝ E) with w606571
  have w965683 : θ ≠ 0 := by
    rw [w606571, ne_eq, ENNReal.ofReal_eq_zero, not_le]; positivity
  have w663229 : θ ≤ 1 := ENNReal.ofReal_le_one.2 (pow_le_one₀ hη.le w387727)
  have hlt : 1 - θ < 1 := ENNReal.sub_lt_self ENNReal.one_ne_top one_ne_zero w965683
  filter_upwards [h (Ioi_mem_nhds hlt), self_mem_nhdsWithin] with r hr (hr0 : 0 < r)
  have hm0 : μ (closedBall x r) ≠ 0 := (measure_closedBall_pos μ x hr0).ne'
  have hmt : μ (closedBall x r) ≠ ⊤ := measure_closedBall_lt_top.ne
  have h1 : (1 - θ) * μ (closedBall x r) < μ (S ∩ closedBall x r) :=
    (ENNReal.lt_div_iff_mul_lt (Or.inl hm0) (Or.inl hmt)).1 hr
  have h2 : μ (ball x (η * r)) = θ * μ (closedBall x r) := by
    rw [Measure.addHaar_ball_mul μ x hη.le, Measure.addHaar_closedBall_eq_addHaar_ball,
      Measure.addHaar_ball_center μ x r]
  calc μ (closedBall x r) = (1 - θ) * μ (closedBall x r) + θ * μ (closedBall x r) := by
        rw [← add_mul, tsub_add_cancel_of_le w663229, one_mul]
    _ < μ (S ∩ closedBall x r) + θ * μ (closedBall x r) :=
        ENNReal.add_lt_add_right (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hmt) h1
    _ = _ := by rw [h2]

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] [Nontrivial E] in
private theorem w770957 {S : Set E} {y : E} {s ε : ℝ}
    (h : μ (closedBall y ((1 + ε) * s)) <
      μ (S ∩ closedBall y ((1 + ε) * s)) + μ (ball y (ε * s))) :
    ∀ z ∈ ball y s, ∃ a ∈ S, dist z a < ε * s := by
  intro z hz
  by_contra hcon
  simp only [not_exists, not_and, not_lt] at hcon
  set C := closedBall y ((1 + ε) * s)
  have hsub : ball z (ε * s) ⊆ C := by
    intro w hw
    rw [mem_ball] at hw hz
    rw [mem_closedBall]
    calc dist w y ≤ dist w z + dist z y := dist_triangle _ _ _
      _ ≤ (1 + ε) * s := by linarith
  have hS : S ∩ C ⊆ C \ ball z (ε * s) := fun a ha =>
    ⟨ha.2, fun hb => (hcon a ha.1).not_gt (by rw [mem_ball, dist_comm] at hb; exact hb)⟩
  have hle : μ (S ∩ C) + μ (ball y (ε * s)) ≤ μ C := by
    rw [Measure.addHaar_ball_center, ← Measure.addHaar_ball_center μ z]
    calc μ (S ∩ C) + μ (ball z (ε * s)) ≤ μ (C \ ball z (ε * s)) + μ (C ∩ ball z (ε * s)) := by
          rw [inter_eq_right.2 hsub]; gcongr
      _ = μ C := measure_sdiff_add_inter C measurableSet_ball
  exact absurd h (not_lt.2 hle)

private theorem w582144 {S : Set E} {R : ℝ} (hS0 : μ S ≠ 0)
    (hSR : S ⊆ closedBall 0 R) :
    ∃ c > (0 : ℝ), ∀ ε > (0 : ℝ), ∀ᶠ s in 𝓝[>] (0 : ℝ), ∃ u : Finset E,
      c ≤ u.card * s ^ Module.finrank ℝ E ∧ (↑u ⊆ S) ∧
        (u : Set E).PairwiseDisjoint (fun y => ball y s) ∧
          ∀ y ∈ u, ∀ z ∈ ball y s, ∃ a ∈ S, dist z a < ε * s := by
  have w653167 : μ S ≠ ⊤ := ne_top_of_le_ne_top measure_closedBall_lt_top.ne (measure_mono hSR)
  set V := (μ (ball (0 : E) 2)).toReal with w885043
  have hV : 0 < V := ENNReal.toReal_pos (measure_ball_pos μ 0 two_pos).ne' measure_ball_lt_top.ne
  refine ⟨(μ S).toReal / (2 * V), div_pos (ENNReal.toReal_pos hS0 w653167) (by positivity),
    fun ε hε => ?_⟩
  set D := {x ∈ S | Tendsto (fun r => μ (S ∩ closedBall x r) / μ (closedBall x r)) (𝓝[>] 0) (𝓝 1)}
    with w134855
  have hD : μ S ≤ μ D := by
    have h := Besicovitch.ae_tendsto_measure_inter_div μ S
    set N := toMeasurable (μ.restrict S)
      {x | ¬ Tendsto (fun r => μ (S ∩ closedBall x r) / μ (closedBall x r)) (𝓝[>] 0) (𝓝 1)}
    have hN : μ (N ∩ S) = 0 := by
      rw [← Measure.restrict_apply (measurableSet_toMeasurable _ _), measure_toMeasurable]
      exact ae_iff.1 h
    calc μ S ≤ μ (D ∪ N ∩ S) := measure_mono fun x hx => by
          by_cases hx' : Tendsto (fun r => μ (S ∩ closedBall x r) / μ (closedBall x r)) (𝓝[>] 0) (𝓝 1)
          · exact Or.inl ⟨hx, hx'⟩
          · exact Or.inr ⟨subset_toMeasurable _ _ hx', hx⟩
      _ ≤ μ D + μ (N ∩ S) := measure_union_le _ _
      _ = μ D := by rw [hN, add_zero]
  let P : E → ℝ → Prop := fun x s => μ (closedBall x ((1 + ε) * s)) <
    μ (S ∩ closedBall x ((1 + ε) * s)) + μ (ball x (ε * s))
  let w349106 : ℕ → Set E := fun m => {x ∈ D | ∀ s ∈ Ioo (0 : ℝ) (1 / (m + 1)), P x s}
  have hmono : Monotone w349106 := fun m m' hmm' x hx =>
    ⟨hx.1, fun s hs => hx.2 s ⟨hs.1, hs.2.trans_le (Nat.one_div_le_one_div hmm')⟩⟩
  have hU : D ⊆ ⋃ m, w349106 m := by
    intro x hx
    have w000881 : ∀ᶠ s in 𝓝[>] (0 : ℝ), P x s := by
      have hη : 0 < ε / (1 + ε) := by positivity
      have w387727 : ε / (1 + ε) ≤ 1 := (div_le_one (by positivity)).2 (by linarith)
      have ht : Tendsto (fun s : ℝ => (1 + ε) * s) (𝓝[>] 0) (𝓝[>] 0) := by
        refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
        · have : Tendsto (fun s : ℝ => (1 + ε) * s) (𝓝 0) (𝓝 ((1 + ε) * 0)) :=
            tendsto_const_nhds.mul tendsto_id
          rw [mul_zero] at this
          exact this.mono_left nhdsWithin_le_nhds
        · filter_upwards [self_mem_nhdsWithin] with s (hs : 0 < s)
          exact mul_pos (by linarith) hs
      filter_upwards [ht.eventually (w900109 μ hx.2 hη w387727)] with s hs
      have : ε / (1 + ε) * ((1 + ε) * s) = ε * s := by field_simp
      rwa [this] at hs
    obtain ⟨t, w846707, w082701⟩ := (mem_nhdsGT_iff_exists_Ioo_subset).1 w000881
    obtain ⟨m, hm⟩ := exists_nat_one_div_lt (show (0 : ℝ) < t from w846707)
    exact mem_iUnion.2 ⟨m, hx, fun s hs => w082701 ⟨hs.1, hs.2.trans hm⟩⟩
  have hlim := tendsto_measure_iUnion_atTop (μ := μ) hmono
  have w117673 : μ S / 2 < μ (⋃ m, w349106 m) :=
    (ENNReal.half_lt_self hS0 w653167).trans_le (hD.trans (measure_mono hU))
  obtain ⟨m, hm⟩ := (hlim.eventually (Ioi_mem_nhds w117673)).exists
  filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / (m + 1) by positivity)] with s hs
  obtain ⟨u, w281942, w768072, w543381⟩ := Vitali.exists_disjoint_subfamily_covering_enlargement
    (fun x => ball x s) (w349106 m) (fun _ => s) 2 one_lt_two (fun _ _ => hs.1.le) s (fun _ _ => le_rfl)
    (fun x _ => nonempty_ball.2 hs.1)
  have w625383 : u ⊆ S := fun x hx => (w281942 hx).1.1
  have hfin : u.Finite := by
    have h := Measure.finite_const_le_meas_of_disjoint_iUnion₀ μ (ε := μ (ball (0 : E) s))
      (measure_ball_pos μ 0 hs.1) (As := fun i : u => ball (i : E) s)
      (fun _ => measurableSet_ball.nullMeasurableSet)
      (fun i j hij => Disjoint.aedisjoint (w768072 i.2 j.2 (Subtype.coe_injective.ne hij))) ?_
    · have : {i : u | μ (ball (0 : E) s) ≤ μ (ball (i : E) s)} = univ :=
        eq_univ_of_forall fun i => (Measure.addHaar_ball_center μ (i : E) s).ge
      rw [this] at h
      exact Set.finite_coe_iff.1 (Set.finite_univ_iff.1 h)
    · refine ne_top_of_le_ne_top (measure_closedBall_lt_top (x := (0 : E)) (r := R + s)).ne
        (measure_mono ?_)
      refine iUnion_subset fun i z hz => ?_
      have h1 := hSR (w625383 i.2)
      rw [mem_closedBall] at h1 ⊢
      rw [mem_ball] at hz
      calc dist z 0 ≤ dist z i + dist (i : E) 0 := dist_triangle _ _ _
        _ ≤ R + s := by linarith
  refine ⟨hfin.toFinset, ?_, by simpa using w625383, by simpa using w768072, ?_⟩
  · have hcov : w349106 m ⊆ ⋃ b ∈ hfin.toFinset, ball b (s * 2) := by
      intro a ha
      obtain ⟨b, hb, ⟨w, hw1, w503105⟩, -⟩ := w543381 a ha
      refine mem_iUnion₂.2 ⟨b, hfin.mem_toFinset.2 hb, ?_⟩
      rw [mem_ball] at hw1 w503105 ⊢
      calc dist a b ≤ dist a w + dist w b := dist_triangle _ _ _
        _ < s * 2 := by rw [dist_comm a w]; linarith
    have hle : μ (w349106 m) ≤
        hfin.toFinset.card * (ENNReal.ofReal (s ^ Module.finrank ℝ E) * μ (ball (0 : E) 2)) := by
      calc μ (w349106 m) ≤ μ (⋃ b ∈ hfin.toFinset, ball b (s * 2)) := measure_mono hcov
        _ ≤ ∑ b ∈ hfin.toFinset, μ (ball b (s * 2)) := measure_biUnion_finset_le _ _
        _ = _ := by
          simp only [Measure.addHaar_ball_mul μ _ hs.1.le, Finset.sum_const, nsmul_eq_mul]
    have hlt := (show μ S / 2 < μ (w349106 m) from hm).trans_le hle
    have key := (ENNReal.toReal_lt_toReal (ENNReal.div_ne_top w653167 two_ne_zero)
      (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _)
        (ENNReal.mul_ne_top ENNReal.ofReal_ne_top measure_ball_lt_top.ne))).2 hlt
    rw [ENNReal.toReal_div, ENNReal.toReal_mul, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (pow_nonneg hs.1.le _), ENNReal.toReal_natCast, ← w885043] at key
    have h2 : (2 : ℝ≥0∞).toReal = 2 := by simp
    rw [h2, div_lt_iff₀ two_pos] at key
    rw [div_le_iff₀ (by positivity)]
    calc (μ S).toReal ≤ hfin.toFinset.card * (s ^ Module.finrank ℝ E * V) * 2 := key.le
      _ = _ := by ring
  · intro y hy z hz
    exact w770957 μ ((w281942 (hfin.mem_toFinset.1 hy)).2 s hs) z hz

end w206673

theorem w416923 : w857555 := by
  intro n G hG
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · obtain ⟨x, hx⟩ := nonempty_of_measure_ne_zero hG
    refine ⟨1, one_pos, fun ε hε => ?_⟩
    filter_upwards [self_mem_nhdsWithin] with s (hs : 0 < s)
    refine ⟨1, fun _ => x, by simp, fun _ => hx, fun i j hij => absurd (Subsingleton.elim i j) hij,
      fun i z _ => ⟨x, hx, ?_⟩⟩
    rw [Subsingleton.elim z x, dist_self]
    positivity
  · have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    obtain ⟨R, hR⟩ : ∃ R : ℕ, volume (G ∩ closedBall (0 : v506607 n) R) ≠ 0 := by
      by_contra h
      simp only [not_exists, not_not] at h
      apply hG
      have hGU : G = ⋃ R : ℕ, G ∩ closedBall (0 : v506607 n) R := by
        ext x
        simp only [mem_iUnion, mem_inter_iff, mem_closedBall, dist_zero_right]
        exact ⟨fun hx => let ⟨R, hR⟩ := exists_nat_ge ‖x‖; ⟨R, hx, hR⟩, fun ⟨_, hx, _⟩ => hx⟩
      rw [hGU]
      exact measure_iUnion_null h
    obtain ⟨c, hc, w000881⟩ := w582144 volume hR inter_subset_right
    have hd : Module.finrank ℝ (v506607 n) = 2 * n := by
      simp [v506607, Module.finrank_pi_fintype, Complex.finrank_real_complex, mul_comm]
    refine ⟨c, hc, fun ε hε => (w000881 ε hε).mono fun s ⟨u, hcard, w625383, hud, w926297⟩ => ?_⟩
    refine ⟨u.card, fun i => u.equivFin.symm i, by rwa [hd] at hcard,
      fun i => (w625383 (Finset.mem_coe.2 (u.equivFin.symm i).2)).1,
      fun i j hij => hud (u.equivFin.symm i).2 (u.equivFin.symm j).2
        (fun h => hij (u.equivFin.symm.injective (Subtype.ext h))), fun i z hz => ?_⟩
    obtain ⟨a, ha, hda⟩ := w926297 _ (u.equivFin.symm i).2 z hz
    exact ⟨a, ha.1, hda⟩

end w439130.w772194
