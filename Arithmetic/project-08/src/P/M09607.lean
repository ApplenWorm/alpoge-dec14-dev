module
public import P.M83332
import P.M28978
import P.M51920

@[expose] public section

namespace w387988

open Metric Set Filter Topology WeierstrassCurve

private lemma w889235 (Lp : PeriodPair) {R : ℝ} (hR : 0 < R) {z₀ : ℂ}
    (hz₀ : R ≤ infDist z₀ (Lp.lattice : Set ℂ)) :
    ∃ z₁, R ≤ infDist z₁ (Lp.lattice : Set ℂ) ∧
      ∀ z, R ≤ infDist z (Lp.lattice : Set ℂ) → ‖Lp.weierstrassP z‖ ≤ ‖Lp.weierstrassP z₁‖ := by
  have w713276 : (Lp.lattice : Set ℂ).Nonempty := ⟨0, Lp.lattice.zero_mem⟩
  have hinv : ∀ z ω : ℂ, ω ∈ Lp.lattice →
      infDist (z - ω) (Lp.lattice : Set ℂ) = infDist z (Lp.lattice : Set ℂ) := by
    intro z ω hω
    apply le_antisymm
    · refine (le_infDist w713276).2 fun y hy => ?_
      refine (infDist_le_dist_of_mem (Lp.lattice.sub_mem hy hω)).trans_eq ?_
      rw [dist_eq_norm, dist_eq_norm]; congr 1; ring
    · refine (le_infDist w713276).2 fun y hy => ?_
      refine (infDist_le_dist_of_mem (Lp.lattice.add_mem hy hω)).trans_eq ?_
      rw [dist_eq_norm, dist_eq_norm]; congr 1; ring
  have hrep : ∀ z : ℂ, ∃ ω ∈ Lp.lattice,
      z - ω ∈ closure (ZSpan.fundamentalDomain Lp.basis) := by
    intro z
    refine ⟨ZSpan.floor Lp.basis z, ?_, ?_⟩
    · rw [Lp.lattice_eq_span_range_basis]; exact (ZSpan.floor Lp.basis z).2
    · rw [← ZSpan.fract_apply]
      exact subset_closure (ZSpan.fract_mem_fundamentalDomain Lp.basis z)
  have hnot : ∀ y, R ≤ infDist y (Lp.lattice : Set ℂ) → y ∉ Lp.lattice := fun y hy hmem => by
    have := infDist_zero_of_mem (s := (Lp.lattice : Set ℂ)) hmem; linarith
  set K := {z | R ≤ infDist z (Lp.lattice : Set ℂ)} ∩ closure (ZSpan.fundamentalDomain Lp.basis)
  have hKc : IsCompact K := by
    refine Metric.isCompact_of_isClosed_isBounded
      ((isClosed_le continuous_const (continuous_infDist_pt _)).inter isClosed_closure) ?_
    exact (ZSpan.fundamentalDomain_isBounded Lp.basis).closure.subset inter_subset_right
  obtain ⟨w644953, w829183, w983301⟩ := hrep z₀
  have w068509 : K.Nonempty := ⟨z₀ - w644953, by change R ≤ _; rw [hinv _ _ w829183]; exact hz₀, w983301⟩
  have hcont : ContinuousOn (fun z => ‖Lp.weierstrassP z‖) K :=
    (Lp.differentiableOn_weierstrassP.continuousOn.mono fun y hy => hnot y hy.1).norm
  obtain ⟨z₁, hz₁, hmax⟩ := hKc.exists_isMaxOn w068509 hcont
  refine ⟨z₁, hz₁.1, fun z hz => ?_⟩
  obtain ⟨ω, hω, w465981⟩ := hrep z
  have hmem : z - ω ∈ K := ⟨by change R ≤ _; rw [hinv _ _ hω]; exact hz, w465981⟩
  have := isMaxOn_iff.1 hmax _ hmem
  rwa [Lp.weierstrassP_sub_coe z ⟨ω, hω⟩] at this

private lemma w279132 (Lp : PeriodPair) {R C : ℝ} (hR : 0 < R)
    (hsep : ∀ ω ∈ Lp.lattice, ω ≠ 0 → 2 * R ≤ ‖ω‖)
    (hC : ∀ w : ℂ, ‖w‖ = R → ‖Lp.weierstrassP w‖ ≤ C) {z : ℂ}
    (hz : R ≤ infDist z (Lp.lattice : Set ℂ)) : ‖Lp.weierstrassP z‖ ≤ C := by
  obtain ⟨z₁, hz₁, hmax⟩ := w889235 Lp hR hz
  refine (hmax z hz).trans ?_
  have w713276 : (Lp.lattice : Set ℂ).Nonempty := ⟨0, Lp.lattice.zero_mem⟩
  have hnot : ∀ y, R ≤ infDist y (Lp.lattice : Set ℂ) → y ∉ Lp.lattice := fun y hy hmem => by
    have := infDist_zero_of_mem (s := (Lp.lattice : Set ℂ)) hmem; linarith
  rcases hz₁.eq_or_lt with h | h
  · obtain ⟨ω, hω, hd⟩ := Lp.isClosed_lattice.exists_infDist_eq_dist w713276 z₁
    rw [← Lp.weierstrassP_sub_coe z₁ ⟨ω, hω⟩]
    apply hC
    rw [← dist_eq_norm, ← hd, ← h]
  · set δ := infDist z₁ (Lp.lattice : Set ℂ) - R
    have hball : ball z₁ δ ⊆ {y | R ≤ infDist y (Lp.lattice : Set ℂ)} := by
      intro y hy
      have h1 := infDist_le_infDist_add_dist (x := z₁) (y := y) (s := (Lp.lattice : Set ℂ))
      rw [mem_ball] at hy
      change R ≤ _
      rw [dist_comm] at h1
      linarith
    have hdiff : DifferentiableOn ℂ Lp.weierstrassP (ball z₁ δ) :=
      Lp.differentiableOn_weierstrassP.mono fun y hy => hnot y (hball hy)
    have heq := Complex.eqOn_of_isPreconnected_of_isMaxOn_norm (convex_ball z₁ δ).isPreconnected
      isOpen_ball hdiff (mem_ball_self (by simp only [δ]; linarith))
      (isMaxOn_iff.2 fun y hy => hmax y (hball hy))
    have w725415 : (Lp.lattice : Set ℂ).Countable :=
      Set.countable_coe_iff.mp Lp.latticeEquivProd.toEquiv.injective.countable
    have hconn : IsPreconnected (Lp.lattice : Set ℂ)ᶜ :=
      (w725415.isConnected_compl_of_one_lt_rank
        (by rw [Complex.rank_real_complex]; norm_num)).isPreconnected
    have w264725 := Lp.analyticOnNhd_weierstrassP.eqOn_of_preconnected_of_eventuallyEq
      analyticOnNhd_const hconn (hnot z₁ hz₁)
      (Filter.eventuallyEq_of_mem (ball_mem_nhds z₁ (by simp only [δ]; linarith)) heq)
    have w940788 : ((R : ℝ) : ℂ) ∉ Lp.lattice := by
      intro hmem
      have h0 : ((R : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hR.ne'
      have := hsep _ hmem h0
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hR] at this
      linarith
    have h2 : Lp.weierstrassP ((R : ℝ) : ℂ) = Lp.weierstrassP z₁ := w264725 w940788
    rw [← h2]
    apply hC
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hR]

private lemma w287274 (Lp : PeriodPair) {r M : ℝ} (hr : 0 < r)
    (hsep : ∀ ω ∈ Lp.lattice, ω ≠ 0 → r ≤ ‖ω‖)
    (hM : ∀ u : ℂ, ‖u‖ = r / 2 → ‖Lp.weierstrassP u‖ ≤ M) {w : ℂ}
    (hw : ‖w‖ < r / 2) :
    ‖Lp.weierstrassP w‖ ≤ 1 / ‖w‖ ^ 2 + (M + 4 / r ^ 2) / (r / 2) * ‖w‖ := by
  set f := Lp.weierstrassPExcept 0
  have hf : ∀ u : ℂ, Lp.weierstrassP u = f u + 1 / u ^ 2 := by
    intro u
    have h1 : f u = Lp.weierstrassP u + (1 / 0 ^ 2 - 1 / u ^ 2) := by
      simpa using Lp.weierstrassPExcept_def 0 u
    rw [h1, zero_pow two_ne_zero, div_zero]; ring
  have w029106 : f 0 = 0 := Lp.weierstrassPExcept_zero 0
  have hsub : closedBall (0 : ℂ) (r / 2) ⊆ ((Lp.lattice : Set ℂ) \ {0})ᶜ := by
    intro u hu hmem
    have h1 := hsep u hmem.1 hmem.2
    rw [mem_closedBall, dist_zero_right] at hu
    linarith
  have hd : DifferentiableOn ℂ f (closedBall 0 (r / 2)) :=
    (Lp.differentiableOn_weierstrassPExcept 0).mono hsub
  have w367731 : r / 2 ≠ 0 := by positivity
  have hbound : ∀ u ∈ closedBall (0 : ℂ) (r / 2), ‖f u‖ ≤ M + 4 / r ^ 2 := by
    intro u hu
    refine Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball
      (by rw [← closure_ball (0 : ℂ) w367731] at hd; exact hd.diffContOnCl) ?_
      (by rwa [closure_ball (0 : ℂ) w367731])
    intro v w573381
    rw [frontier_ball (0 : ℂ) w367731, mem_sphere, dist_zero_right] at w573381
    have hfv : f v = Lp.weierstrassP v - 1 / v ^ 2 := by rw [hf v]; ring
    rw [hfv]
    refine (norm_sub_le _ _).trans ?_
    have h1 : ‖1 / v ^ 2‖ = 4 / r ^ 2 := by
      rw [norm_div, norm_one, norm_pow, w573381]; field_simp; ring
    rw [h1]
    linarith [hM v w573381]
  have hmaps : MapsTo f (ball (0 : ℂ) (r / 2)) (closedBall (f 0) (M + 4 / r ^ 2)) := by
    intro u hu
    rw [mem_closedBall, w029106, dist_zero_right]
    exact hbound u (ball_subset_closedBall hu)
  have hs := Complex.dist_le_div_mul_dist_of_mapsTo_ball (hd.mono ball_subset_closedBall) hmaps
    (mem_ball_zero_iff.2 hw)
  rw [w029106, dist_zero_right, dist_zero_right] at hs
  rw [hf w]
  refine (norm_add_le _ _).trans ?_
  rw [norm_div, norm_one, norm_pow]
  linarith

private lemma w735093 (Lp : PeriodPair) {r : ℝ} (hr : 0 < r)
    (hsep : ∀ ω ∈ Lp.lattice, ω ≠ 0 → r ≤ ‖ω‖) :
    ∀ u : ℂ, ‖u‖ = r / 2 → ‖Lp.weierstrassP u‖ ≤ 36 / r ^ 2 := by
  have w713276 : (Lp.lattice : Set ℂ).Nonempty := ⟨0, Lp.lattice.zero_mem⟩
  have hnot : ∀ u : ℂ, ‖u‖ = r / 2 → u ∉ Lp.lattice := by
    intro u hu hmem
    by_cases h0 : u = 0
    · rw [h0, norm_zero] at hu; linarith
    · have := hsep u hmem h0; linarith
  have hcont : ContinuousOn (fun u => ‖Lp.weierstrassP u‖) (sphere (0 : ℂ) (r / 2)) :=
    (Lp.differentiableOn_weierstrassP.continuousOn.mono fun u hu =>
      hnot u (by rwa [mem_sphere, dist_zero_right] at hu)).norm
  have hsne : (sphere (0 : ℂ) (r / 2)).Nonempty :=
    ⟨((r / 2 : ℝ) : ℂ), by
      rw [mem_sphere, dist_zero_right, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (by positivity)]⟩
  obtain ⟨u₀, w407711, hmax⟩ := (isCompact_sphere (0 : ℂ) (r / 2)).exists_isMaxOn hsne hcont
  rw [mem_sphere, dist_zero_right] at w407711
  set Y := ‖Lp.weierstrassP u₀‖
  have hM : ∀ u : ℂ, ‖u‖ = r / 2 → ‖Lp.weierstrassP u‖ ≤ Y := fun u hu =>
    isMaxOn_iff.1 hmax u (by rwa [mem_sphere, dist_zero_right])
  have hC : ∀ w : ℂ, ‖w‖ = r / 4 → ‖Lp.weierstrassP w‖ ≤ 16 / r ^ 2 + (Y + 4 / r ^ 2) / 2 := by
    intro w hw
    have := w287274 Lp hr hsep hM (by rw [hw]; linarith)
    rw [hw] at this
    have e1 : 1 / (r / 4) ^ 2 = 16 / r ^ 2 := by field_simp; ring
    have e2 : (Y + 4 / r ^ 2) / (r / 2) * (r / 4) = (Y + 4 / r ^ 2) / 2 := by field_simp; ring
    rwa [e1, e2] at this
  have w965006 : r / 4 ≤ infDist u₀ (Lp.lattice : Set ℂ) := by
    refine (le_infDist w713276).2 fun ω hω => ?_
    rw [dist_eq_norm]
    by_cases h0 : ω = 0
    · rw [h0, sub_zero, w407711]; linarith
    · have h1 := hsep ω hω h0
      have h2 := norm_sub_norm_le ω u₀
      rw [norm_sub_rev] at h2
      linarith
  have hY := w279132 Lp (R := r / 4) (by positivity)
    (fun ω hω h0 => by linarith [hsep ω hω h0]) hC w965006
  intro u hu
  refine (hM u hu).trans ?_
  have : 0 < 1 / r ^ 2 := by positivity
  have w694113 : 16 / r ^ 2 + (Y + 4 / r ^ 2) / 2 = Y / 2 + 18 * (1 / r ^ 2) := by ring
  have w033666 : 36 / r ^ 2 = 36 * (1 / r ^ 2) := by ring
  rw [w694113] at hY
  rw [w033666]
  linarith

private lemma w606373 (Lp : PeriodPair) {r p : ℝ} (hr : 0 < r)
    (hsep : ∀ ω ∈ Lp.lattice, ω ≠ 0 → r ≤ ‖ω‖) (hp : 5 ≤ p) {z : ℂ}
    (hz : ∀ ω ∈ Lp.lattice, r / p ≤ ‖z - ω‖) :
    ‖Lp.weierstrassP z‖ ≤ p ^ 2 / r ^ 2 + 80 / (p * r ^ 2) := by
  have hp0 : 0 < p := by linarith
  have hrp : r / p ≤ r / 5 := div_le_div_of_nonneg_left hr.le (by norm_num) hp
  have w713276 : (Lp.lattice : Set ℂ).Nonempty := ⟨0, Lp.lattice.zero_mem⟩
  have hC : ∀ w : ℂ, ‖w‖ = r / p → ‖Lp.weierstrassP w‖ ≤ p ^ 2 / r ^ 2 + 80 / (p * r ^ 2) := by
    intro w hw
    have := w287274 Lp hr hsep (w735093 Lp hr hsep)
      (by rw [hw]; linarith)
    rw [hw] at this
    have e1 : 1 / (r / p) ^ 2 = p ^ 2 / r ^ 2 := by field_simp
    have e2 : (36 / r ^ 2 + 4 / r ^ 2) / (r / 2) * (r / p) = 80 / (p * r ^ 2) := by
      field_simp; ring
    rwa [e1, e2] at this
  refine w279132 Lp (by positivity) (fun ω hω h0 => ?_) hC
    ((le_infDist w713276).2 fun ω hω => by rw [dist_eq_norm]; exact hz ω hω)
  have := hsep ω hω h0
  linarith

open Classical in
private lemma w316875
    (hper : ∀ (W : WeierstrassCurve ℂ) (Lp : PeriodPair), w266749 W Lp →
      0 < w019674 W → ∀ ω ∈ Lp.lattice, ω ≠ 0 → 3 * w019674 W ^ (-(1 / 12 : ℝ)) ≤ ‖ω‖)
    (w208364 : ∀ {L : Type} [Field L] [NumberField L] (W : WeierstrassCurve L), W.Δ ≠ 0 →
      ∀ (v : NumberField.InfinitePlace L) (p : ℕ) (P : W.toAffine.Point), P ≠ 0 → p • P = 0 →
        ∃ (Lp : PeriodPair) (z : ℂ), w266749 (W.map v.embedding) Lp ∧
          z ∉ Lp.lattice ∧ (p : ℂ) * z ∈ Lp.lattice ∧
            v.embedding (P.xRep 0 + W.b₂ / 12) = Lp.weierstrassP z) :
    w266074 := by
  intro L _ _ W p T hΔ hp w729210 hT k hk v
  rw [Finset.mem_Ico] at hk
  have hP : k • T ≠ 0 := by
    intro h
    have := Nat.le_of_dvd (by omega) (addOrderOf_dvd_of_nsmul_eq_zero h)
    omega
  have hpP : p • (k • T) = 0 := by rw [smul_comm, ← hT, addOrderOf_nsmul_eq_zero, smul_zero]
  obtain ⟨Lp, z, hW, hz, hpz, hx⟩ := w208364 W hΔ v p (k • T) hP hpP
  set W' := W.map v.embedding with hW'
  have w870431 : W'.Δ ≠ 0 := by rw [hW', map_Δ]; exact (map_ne_zero v.embedding).2 hΔ
  set s := w019674 W'
  have hs : 0 < s := by
    by_contra hle
    have h3 : ‖W'.c₄‖ ^ 3 ≤ 0 := le_trans (le_max_left _ _) (not_lt.1 hle)
    have h2 : ‖W'.c₆‖ ^ 2 ≤ 0 := le_trans (le_max_right _ _) (not_lt.1 hle)
    have w033666 : W'.c₄ = 0 := by
      have : ‖W'.c₄‖ ^ 3 = 0 := le_antisymm h3 (by positivity)
      exact norm_eq_zero.1 (pow_eq_zero_iff (by norm_num) |>.1 this)
    have w727708 : W'.c₆ = 0 := by
      have : ‖W'.c₆‖ ^ 2 = 0 := le_antisymm h2 (by positivity)
      exact norm_eq_zero.1 (pow_eq_zero_iff (by norm_num) |>.1 this)
    apply w870431
    have := W'.c_relation
    rw [w033666, w727708] at this
    have h1728 : (1728 : ℂ) ≠ 0 := by norm_num
    exact (mul_eq_zero.1 (by rw [this]; ring)).resolve_left h1728
  set ρ := s ^ (-(1 / 12 : ℝ))
  have hρ : 0 < ρ := Real.rpow_pos_of_pos hs _
  have hsep : ∀ ω ∈ Lp.lattice, ω ≠ 0 → 3 * ρ ≤ ‖ω‖ := hper W' Lp hW hs
  have hp' : (5 : ℝ) ≤ p := by exact_mod_cast w729210
  have hp0 : (0 : ℝ) < p := by linarith
  have hdist : ∀ ω ∈ Lp.lattice, 3 * ρ / p ≤ ‖z - ω‖ := by
    intro ω hω
    have hmem : (p : ℂ) * (z - ω) ∈ Lp.lattice := by
      rw [mul_sub]
      refine Lp.lattice.sub_mem hpz ?_
      rw [← nsmul_eq_mul]; exact Lp.lattice.nsmul_mem hω p
    have w713276 : (p : ℂ) * (z - ω) ≠ 0 := by
      refine mul_ne_zero (by exact_mod_cast hp.ne_zero) (sub_ne_zero.2 ?_)
      rintro rfl; exact hz hω
    have := hsep _ hmem w713276
    rw [norm_mul, Complex.norm_natCast] at this
    rw [div_le_iff₀ hp0]; linarith
  have hbound := w606373 Lp (by positivity) hsep hp' hdist
  have w036682 : ‖Lp.weierstrassP z‖ ≤ (p : ℝ) ^ 2 / ρ ^ 2 := by
    refine hbound.trans ?_
    have e : (p : ℝ) ^ 2 / (3 * ρ) ^ 2 + 80 / (p * (3 * ρ) ^ 2) =
        ((p : ℝ) ^ 2 + 80 / p) / 9 / ρ ^ 2 := by
      field_simp; ring
    rw [e]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    have h80 : 80 / (p : ℝ) ≤ 16 := by rw [div_le_iff₀ hp0]; linarith
    nlinarith
  have w573381 : v ((k • T).xRep 0 + W.b₂ / 12) = ‖Lp.weierstrassP z‖ := by
    rw [← hx]; exact (NumberField.InfinitePlace.norm_embedding_eq v _).symm
  have hsize : max (v W.c₄ ^ 3) (v W.c₆ ^ 2) = s := by
    simp only [s, w019674, hW', map_c₄, map_c₆, NumberField.InfinitePlace.norm_embedding_eq]
  rw [w573381, hsize]
  have w660273 : ρ ^ 12 = s⁻¹ := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hs.le]
    norm_num [Real.rpow_neg_one]
  calc ‖Lp.weierstrassP z‖ ^ 6 ≤ ((p : ℝ) ^ 2 / ρ ^ 2) ^ 6 :=
        pow_le_pow_left₀ (norm_nonneg _) w036682 6
    _ = (p : ℝ) ^ 12 * s := by
        rw [div_pow, ← pow_mul, ← pow_mul, w660273]; field_simp

theorem w797638 : w068451 := fun hU hA _ =>
  w316875 w158545
    (fun W hΔ v p P hP hpP => w262890 hU hA W hΔ v p P hP hpP)

end w387988
