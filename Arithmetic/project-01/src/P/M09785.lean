import Mathlib
set_option autoImplicit false
noncomputable section
namespace w249175.P.w386868
open Filter Topology Set Metric
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

theorem w314679 (V : Submodule ℝ E) : ∃ π : E →L[ℝ] E, (∀ z, π z = 0 ↔ z ∈ V) ∧ ∀ z, z - π z ∈ V := by
  obtain ⟨g, hg⟩ := LinearMap.exists_rightInverse_of_surjective V.mkQ V.range_mkQ
  have h1 : ∀ z, z - g (V.mkQ z) ∈ V := fun z => by
    have e : V.mkQ (g (V.mkQ z)) = V.mkQ z := LinearMap.congr_fun hg _
    rw [← Submodule.Quotient.mk_eq_zero, ← Submodule.mkQ_apply, map_sub, e, sub_self]
  refine ⟨LinearMap.toContinuousLinearMap (g ∘ₗ V.mkQ), fun z => ⟨fun h => ?_, fun h => ?_⟩, h1⟩
  · have h' : g (V.mkQ z) = 0 := h
    simpa [h'] using (sub_zero z ▸ h' ▸ h1 z : z ∈ V)
  · change g (V.mkQ z) = 0
    rw [Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero V).2 h, map_zero]

theorem v706487 (Λ : AddSubgroup E) (h : Submodule.span ℝ (Λ : Set E) = ⊤) : ∃ R : ℝ, ∀ z, ∃ l ∈ Λ, ‖z - l‖ ≤ R := by
  obtain ⟨f, hf, hs, -⟩ := Submodule.exists_fun_fin_finrank_span_eq ℝ (Λ : Set E)
  refine ⟨∑ i, ‖f i‖, fun z => ?_⟩
  obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).1 (show z ∈ Submodule.span ℝ (range f) by rw [hs, h]; trivial)
  refine ⟨∑ i, ⌊c i⌋ • f i, Λ.sum_mem fun i _ => Λ.zsmul_mem (hf i) _, ?_⟩
  rw [← Finset.sum_sub_distrib]
  refine norm_sum_le_of_le _ fun i _ => ?_
  rw [← Int.cast_smul_eq_zsmul ℝ, ← sub_smul, norm_smul]
  refine mul_le_of_le_one_left (norm_nonneg _) ?_
  rw [Real.norm_eq_abs, abs_le]
  constructor <;> linarith [Int.floor_le (c i), Int.lt_floor_add_one (c i)]

theorem w231040 (S : AddSubgroup E) (hS : IsClosed (S : Set E)) (π : E →L[ℝ] E) (hπ : ∀ z, (∀ t : ℝ, t • z ∈ S) → π z = 0) :
    ∃ ε > (0 : ℝ), ∀ w ∈ S, π w = w → ‖w‖ < ε → w = 0 := by
  by_contra h
  have : ∀ n : ℕ, ∃ w ∈ S, π w = w ∧ ‖w‖ < 1 / ((n : ℝ) + 1) ∧ w ≠ 0 := fun n => by
    by_contra h'
    exact h ⟨1 / ((n : ℝ) + 1), by positivity, fun w h1 h2 h3 => by_contra fun h4 => h' ⟨w, h1, h2, h3, h4⟩⟩
  choose w h1 h2 h3 h4 using this
  have hr : ∀ n, 0 < ‖w n‖ := fun n => norm_pos_iff.2 (h4 n)
  obtain ⟨e, he, φ, hφ, lim⟩ := (isCompact_sphere (0 : E) 1).tendsto_subseq (x := fun n => ‖w n‖⁻¹ • w n) fun n => by
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (hr n).ne']
  have w575353 : Tendsto (fun n => ‖w (φ n)‖) atTop (𝓝 0) :=
    (squeeze_zero (fun n => norm_nonneg (w n)) (fun n => (h3 n).le) tendsto_one_div_add_atTop_nhds_zero_nat).comp hφ.tendsto_atTop
  have e1 : π e = e := tendsto_nhds_unique ((π.continuous.tendsto e).comp lim) (lim.congr fun n => by simp [h2])
  have e2 : π e = 0 := hπ e fun t => by
    have c : Tendsto (fun n => (⌊t / ‖w (φ n)‖⌋ : ℝ) * ‖w (φ n)‖) atTop (𝓝 t) := by
      have l : Tendsto (fun n => t - ‖w (φ n)‖) atTop (𝓝 t) := by simpa using w575353.const_sub t
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le l tendsto_const_nhds (fun n => ?_) fun n => (le_div_iff₀ (hr _)).1 (Int.floor_le _)
      have := (div_lt_iff₀ (hr (φ n))).1 (Int.lt_floor_add_one (t / ‖w (φ n)‖))
      beta_reduce
      linarith
    refine hS.mem_of_tendsto (c.smul lim) (Eventually.of_forall fun n => ?_)
    have : ((⌊t / ‖w (φ n)‖⌋ : ℝ) * ‖w (φ n)‖) • (‖w (φ n)‖⁻¹ • w (φ n)) = ⌊t / ‖w (φ n)‖⌋ • w (φ n) := by
      rw [smul_smul, mul_assoc, mul_inv_cancel₀ (hr _).ne', mul_one, Int.cast_smul_eq_zsmul]
    change ((⌊t / ‖w (φ n)‖⌋ : ℝ) * ‖w (φ n)‖) • (‖w (φ n)‖⁻¹ • w (φ n)) ∈ S
    rw [this]
    exact S.zsmul_mem (h1 _) _
  rw [← e1, e2] at he
  simp at he

theorem fin (S : AddSubgroup E) (π : E →L[ℝ] E) {ε : ℝ} (hε : 0 < ε) (h : ∀ w ∈ S, π w = w → ‖w‖ < ε → w = 0) (R : ℝ) :
    {w | w ∈ S ∧ π w = w ∧ ‖w‖ ≤ R}.Finite := by
  obtain ⟨t, -, ht, hc⟩ := finite_cover_balls_of_compact (isCompact_closedBall (0 : E) R) (half_pos hε)
  refine (ht.biUnion fun x _ => Set.Subsingleton.finite (s := {w | w ∈ S ∧ π w = w ∧ w ∈ ball x (ε / 2)}) ?_).subset ?_
  · rintro a ⟨a1, a2, a3⟩ b ⟨w747348, w583709, w462446⟩
    refine sub_eq_zero.1 (h _ (S.sub_mem a1 w747348) (by rw [map_sub, a2, w583709]) ?_)
    rw [← dist_eq_norm]
    linarith [dist_triangle_right a b x, mem_ball.1 a3, mem_ball.1 w462446]
  · rintro w ⟨a1, a2, a3⟩
    obtain ⟨x, hx, hw⟩ := mem_iUnion₂.1 (hc (mem_closedBall_zero_iff.2 a3))
    exact mem_iUnion₂.2 ⟨x, hx, a1, a2, hw⟩

theorem v044035 (Λ S : AddSubgroup E) (hΛ : Submodule.span ℝ (Λ : Set E) = ⊤) (hle : Λ ≤ S) (hS : IsClosed (S : Set E)) : ∃ (U : Submodule ℝ E) (N : ℕ), N ≠ 0 ∧
    (∀ z, z ∈ U ↔ ∀ t : ℝ, t • z ∈ S) ∧ U = Submodule.span ℝ (U ∩ Λ : Set E) ∧ ∀ z ∈ S, ∃ l ∈ Λ, N • z - l ∈ U := by
  obtain ⟨U, hU⟩ : ∃ U : Submodule ℝ E, ∀ z, z ∈ U ↔ ∀ t : ℝ, t • z ∈ S :=
    ⟨{ carrier := {z | ∀ t : ℝ, t • z ∈ S}
       add_mem' := fun ha hb t => by rw [smul_add]; exact S.add_mem (ha t) (hb t)
       zero_mem' := fun t => by rw [smul_zero]; exact S.zero_mem
       smul_mem' := fun c z hz t => by rw [smul_smul]; exact hz _ }, fun z => Iff.rfl⟩
  have US : ∀ z ∈ U, z ∈ S := fun z hz => by simpa using (hU z).1 hz 1
  obtain ⟨π, p1, p2⟩ := w314679 U
  obtain ⟨R, hR⟩ := v706487 Λ hΛ
  choose l l1 w079641 using hR
  obtain ⟨ε, hε, hd⟩ := w231040 S hS π fun z hz => (p1 z).2 ((hU z).2 hz)
  have hF := fin S π hε hd (‖π‖ * R)
  have mem : ∀ z ∈ S, π (z - l z) ∈ hF.toFinset := fun z hz => by
    have a1 : z - l z ∈ S := S.sub_mem hz (hle (l1 z))
    have a2 := (p1 _).2 (p2 (z - l z))
    rw [map_sub π (z - l z), sub_eq_zero] at a2
    refine hF.mem_toFinset.2 ⟨?_, a2.symm, (π.le_opNorm _).trans (mul_le_mul_of_nonneg_left (w079641 z) (norm_nonneg _))⟩
    have := S.sub_mem a1 (US _ (p2 (z - l z)))
    rwa [sub_sub_cancel] at this
  have w546767 : ∀ z ∈ S, ∃ d : ℕ, 0 < d ∧ d ≤ hF.toFinset.card ∧ ∃ l' ∈ Λ, d • z - l' ∈ U ∧ ‖d • z - l'‖ ≤ R + R := by
    intro z hz
    obtain ⟨m, hm, n, hn, w713276, e⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to (s := Finset.range (hF.toFinset.card + 1)) (t := hF.toFinset) (by simp)
      (f := fun n : ℕ => π (n • z - l (n • z))) fun n _ => mem _ (S.nsmul_mem hz n)
    wlog hlt : m < n generalizing m n
    · exact this n hn m hm w713276.symm e.symm (by omega)
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hlt.le
    have hn' := Finset.mem_range.1 hn
    have e' : d • z - (l ((m + d) • z) - l (m • z)) = ((m + d) • z - l ((m + d) • z)) - (m • z - l (m • z)) := by
      generalize l ((m + d) • z) = a
      rw [add_smul]
      abel
    refine ⟨d, by omega, by omega, l ((m + d) • z) - l (m • z), Λ.sub_mem (l1 _) (l1 _), ?_, ?_⟩
    · rw [e', ← p1, map_sub π ((m + d) • z - _), sub_eq_zero]
      exact e.symm
    · rw [e']
      exact norm_sub_le_of_le (w079641 _) (w079641 _)
  refine ⟨U, hF.toFinset.card.factorial, Nat.factorial_ne_zero _, hU, le_antisymm (fun z hz => ?_) (Submodule.span_le.2 inter_subset_left), fun z hz => ?_⟩
  · obtain ⟨ρ, w087246, -⟩ := w314679 (Submodule.span ℝ (U ∩ Λ : Set E))
    rw [← w087246]
    by_contra h0
    have pos := norm_pos_iff.2 h0
    obtain ⟨n, hn⟩ := exists_nat_gt (‖ρ‖ * (R + R) / ‖ρ z‖)
    have w488112 : n • z ∈ U := U.smul_of_tower_mem n hz
    obtain ⟨d, d0, -, l', a1, a2, a3⟩ := w546767 _ (US _ w488112)
    have w560602 : l' ∈ U := by
      have := U.sub_mem (U.smul_of_tower_mem d w488112) a2
      rwa [sub_sub_cancel] at this
    have w531508 : ρ l' = 0 := (w087246 _).2 (Submodule.subset_span ⟨w560602, a1⟩)
    have w142267 := (ρ.le_opNorm _).trans (mul_le_mul_of_nonneg_left a3 (norm_nonneg ρ))
    rw [map_sub, w531508, sub_zero, map_nsmul, map_nsmul, ← Nat.cast_smul_eq_nsmul ℝ, ← Nat.cast_smul_eq_nsmul ℝ, norm_smul, norm_smul, Real.norm_natCast,
      Real.norm_natCast] at w142267
    rw [div_lt_iff₀ pos] at hn
    have a7 : (1 : ℝ) ≤ d := by exact_mod_cast d0
    have w955566 : 0 ≤ (n : ℝ) * ‖ρ z‖ := by positivity
    nlinarith
  · obtain ⟨d, d0, d1, l', a1, a2, -⟩ := w546767 z hz
    obtain ⟨c, hc⟩ := Nat.dvd_factorial d0 d1
    refine ⟨c • l', Λ.nsmul_mem a1 c, ?_⟩
    rw [hc, mul_comm, mul_smul, ← smul_sub]
    exact U.smul_of_tower_mem c a2
end w249175.P.w386868
