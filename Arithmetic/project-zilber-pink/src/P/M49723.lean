import P.M84766
import P.M87196
import P.M58449

set_option autoImplicit false
noncomputable section
namespace w581521.w260169
open Matrix Complex Metric Filter Topology MeasureTheory
open W (w997872 w225675)
open w926680 (v974390 w917840 w975152 w738794 v508713 w181703 w786125 w311168 w220639 w240200 w523590 v880193)
open w964983 (v376252 w595371 w731612)
variable {D : w063846} {gp : v508713}

theorem w598952 : D.co D.y₀ D.y₀ = 0 := by
  have := L.w258724 D.mem (L.w328778 D.mem).1
  rw [← (L.w328778 D.mem).2] at this
  rw [this]; ext i; simp [Lie.w596062, Lie.w059037, v337716]
theorem w433707 {k τ a B : ℝ} (h : k * τ ^ 2 = 1) (t : 0 < τ) (b : 0 < B) : √a < B * τ ↔ k * a < B ^ 2 := by
  rw [Real.sqrt_lt' (by positivity), mul_pow, ← mul_lt_mul_iff_left₀ (pow_pos t 2) (b := k * a), mul_right_comm, h, one_mul]
theorem w945489 : Continuous fun p : w427199 D.n ℝ × w295602 D.n ℂ => (D.v132842 D.y₀ * p.1.map ofReal * D.e2 p.2 * D.v132842 D.y₀ + (1 - D.v132842 D.y₀)).det :=
  ((((continuous_const.matrix_mul (continuous_fst.matrix_map continuous_ofReal)).matrix_mul
    (w964983.P.w697890.comp continuous_snd)).matrix_mul continuous_const).add continuous_const).matrix_det
def w161593 (gp : v508713) (D : w063846) (g : v527414 gp D) : w523590 D.n := g.1
theorem v186732 [MeasurableSpace (v527414 gp D)] [BorelSpace (v527414 gp D)] {ν} (h : v880193 D ν) : ∃ μ : Measure (v527414 gp D), μ.IsMulLeftInvariant ∧
    MeasurableEmbedding (w161593 gp D) ∧ μ.map (w161593 gp D) = ν := by
  have em := IsClosedEmbedding.measurableEmbedding (f := w161593 gp D) (gp D).1.isClosedEmbedding_subtypeVal
  have e := (em.map_comap ν).trans (Measure.restrict_eq_self_of_ae_mem (mem_of_superset (mem_ae_iff.2 h.1)
    fun g hg => ⟨⟨g, hg⟩, rfl⟩))
  refine ⟨_, ⟨fun g => em.map_injective ?_⟩, em, e⟩
  have := h.2.1 g g.2
  rw [← e] at this
  exact (Measure.map_map em.measurable (measurable_const_mul g)).trans ((Measure.map_map (Continuous.measurable
    (f := fun a : w523590 D.n => ((g.1 * of a : w427199 D.n ℝ) : w523590 D.n)) (continuous_const_mul g.1)) em.measurable).symm.trans this)

variable {e : ℕ} {d : Fin 2 → ℕ} {S : w467740 (v527414 gp D) D.X e d} {l : w295602 D.n ℂ →L[ℂ] (Fin e → ℂ)}
theorem v512875 (cn : w731612) (w292208 : w738794) (J : S.v405338 (fun g x => w917840 D g x) fun x => v376252 D x) (w223984 : S.y.1 = D.y₀) :
    ∀ g : v527414 gp D, w917840 D (g⁻¹).1 S.y = star (w917840 D g S.y) := fun g => by
  have w450000 : w595371 D S.y = 1 := by simp [w595371, w223984, w598952, w063846.e2, L.w611040]
  have a := ((w292208 D _ S.y.2).2.2.1 _ (g⁻¹ • S.y).2).2.2.2 _ (w425014 g)
  have b := J.v308409 g (g⁻¹ • S.y)
  rw [show g.1 *ᵥ (g⁻¹ • S.y).1 = S.y.1 from congrArg Subtype.val (smul_inv_smul g S.y),
    ((w292208 D (g.1 *ᵥ S.y.1) (g • S.y).2).2.2.1 _ S.y.2).1, w450000, w964983.P.w827375 cn (y := g.1 *ᵥ S.y.1) (g • S.y).2,
    w964983.P.w827375 cn (g⁻¹ • S.y).2, star_one, one_mul] at a
  rw [smul_inv_smul] at b
  exact b.trans (inv_eq_of_mul_eq_one_right a)
theorem w353001 [MeasurableSpace (v527414 gp D)] (em : MeasurableEmbedding (w161593 gp D)) :
    ∀ x : D.X, Measurable fun g : v527414 gp D => w917840 D (g⁻¹).1 x := fun x => by
  have w140793 : (fun (g : w523590 D.n) i j => (of g)⁻¹ i j) ∘ w161593 gp D = fun g => w161593 gp D g⁻¹ := rfl
  have m : Measurable fun g : v527414 gp D => w161593 gp D g⁻¹ := by rw [← w140793]; exact w543616.comp em.measurable
  have c : Continuous fun a : w427199 D.n ℝ => w917840 D a x := (w945489.comp (Continuous.prodMk_left (D.co D.y₀ x)) :)
  have c' : Continuous fun a : w523590 D.n => w917840 D a x := c
  exact (c'.measurable.comp m :)
theorem w929975 (hA : ∀ x, S.A x = l (D.co D.y₀ x)) : Continuous fun g : v527414 gp D => S.A (g • S.y) := by
  simp only [hA]
  exact l.continuous.comp (((L.w172982 D).1 D.y₀ (w253539 D).2).1.comp_continuous
    (continuous_subtype_val.matrix_mulVec continuous_const) fun g => (g • S.y).2)
theorem w723868 (cn : w731612) (hq : ∀ x z, S.q x z = √(v974390 D x z)) :
    ∀ R, ∃ M, ∀ (s : v527414 gp D) (z : D.X), S.q S.y (s • S.y) ≤ R → ‖w917840 D s z‖ ≤ M := fun R => by
  obtain ⟨B, _, b, -⟩ := (cn D).2.2.2.2
  obtain ⟨M, hM⟩ := ((((gp D).2.2.2.2 _ S.y.2).1 (R ^ 2)).prod (isCompact_closedBall 0 B)).exists_bound_of_continuousOn
    w945489.continuousOn
  exact ⟨M, fun s z h => hM (s, D.co D.y₀ z) ⟨⟨s.2, (Real.sqrt_le_iff.1 ((hq _ _).ge.trans h)).2⟩,
    mem_closedBall_zero_iff.2 (b _ z.2).2.2.2.2⟩⟩
theorem w645499 (w292208 : w738794) (hA : ∀ x, S.A x = l (D.co D.y₀ x)) (w223984 : S.y.1 = D.y₀) :
    ∀ a : ℂ, ‖a‖ = 1 → ∃ r : v527414 gp D, r • S.y = S.y ∧ ∀ x, S.A (r • x) = a • S.A x := fun a h => by
  have b := (w292208 D D.y₀ (w253539 D).2).2.2.2 (-a.arg)
  rw [← L.w758509, show exp (-((-a.arg : ℝ) * I)) = a by simpa [h] using norm_mul_exp_arg_mul_I a] at b
  exact ⟨⟨_, (gp D).2.1 _⟩, w364310 ((b _ S.y.2).trans (by rw [w223984, w598952, smul_zero])), fun x => by
    rw [hA, hA, ← map_smul]; exact congrArg l (b _ x.2)⟩

theorem proj (cn : w731612) (w130284 : v783488.w832119) (tr : w975152) (w292208 : w738794) (gp : v508713) (nu : w181703) (cl : w786125) (ha : w311168) (ke : w220639) : w240200 :=
    fun D => by
  obtain ⟨e, d, S, l, hy, hq, -, -, hA, -, J, hχ⟩ := v657442 tr w292208 gp nu cl (D := D) (t := fun _ => 1)
    ⟨fun _ => ⟨w425014 (1 : v527414 gp D), mul_one _, one_mulVec _, (w253539 D).2⟩, fun v _ h => L.w755921 ((one_mulVec v).symm.trans (h 0))⟩
  replace J := J cn
  obtain ⟨ch, -⟩ := w130284 D
  obtain ⟨ν, hν⟩ := ha gp D
  obtain ⟨C, hC⟩ := ke D ν hν
  let _ : MeasurableSpace (v527414 gp D) := borel _
  have : BorelSpace (v527414 gp D) := ⟨rfl⟩
  obtain ⟨μ, _, em, rfl⟩ := v186732 (gp := gp) hν
  have c0 := S.v130047
  have w223984 : S.y.1 = D.y₀ := congrArg _ hy
  have w580876 : ∀ g : v527414 gp D, (g • S.y).1 = g.1 *ᵥ D.y₀ := fun g => by rw [hy]; rfl
  refine ⟨C, fun ε hε => ?_⟩
  obtain ⟨R, c, hR⟩ := hC ε hε
  obtain ⟨B, w858269, w971503⟩ : ∃ B : ℝ, 0 < B ∧ R ≤ B ^ 2 := ⟨|R| + 1, by positivity, by nlinarith [le_abs_self R, abs_nonneg R]⟩
  obtain ⟨c₂, h₂⟩ := w164983 (small (3 * (S.c * B)) one_pos)
  refine ⟨(3 * (S.c * B)) ^ 2, max c c₂, fun k hk Φ m b => ?_⟩
  obtain ⟨τ, t0, t1, t2, -⟩ := h₂ k (le_of_max_le_right hk)
  obtain ⟨w456038, w475049, w303567, w824431⟩ := hR k (le_of_max_le_left hk)
  have p0 : 0 < S.c * (B * τ) := by positivity
  clear hC hR hν h₂
  rw [em.integrable_map_iff] at w456038
  simp only [em.setIntegral_map, em.integral_map] at w475049 w303567 w824431
  rw [← w223984] at w456038 w475049 w303567 w824431
  obtain ⟨u, u1, w780697⟩ := J.proj (v512875 cn w292208 J w223984) (w353001 em) (w929975 hA) (w723868 cn hq) (w645499 w292208 hA w223984) (k := k) (μ := μ)
    (Φ := fun g => Φ g.1) (measurableSet_Iio (a := B * τ)) p0 (by linarith)
    (fun s h _ => mul_lt_mul_of_pos_left h c0) (mul_pos w858269 t0) w456038 w475049 w303567 (le_trans (setIntegral_mono_set w456038.integrableOn
      (Eventually.of_forall fun _ => Real.sqrt_nonneg _) (HasSubset.Subset.eventuallyLE fun g hg => w971503.trans (le_of_not_gt fun o =>
        hg ((hq _ _).trans_lt ((w433707 t2 t0 w858269).2 o))))) w824431) (m.comp em.measurable) fun _ => b _
  have ex := Subtype.val_injective.extend_apply u 0
  generalize Function.extend Subtype.val u 0 = U at ex
  refine ⟨U, (w964983.P.w733708 ch).2 fun v w573381 => ?_, fun h w005041 => ?_⟩
  · obtain ⟨r, w575353, r1, K, K1, K2, w513889⟩ := w964983.P.w305471 ch w573381
    obtain ⟨T, hT⟩ := K2.bddAbove_image (f := fun x => √(v974390 D S.y x)) ((continuous_sub_right _).dotProduct
      (continuous_const.matrix_mulVec (continuous_sub_right _))).sqrt.continuousOn
    have : ∀ a, ∃ x : D.X, a ∈ ball v r → x.1 = ch.pt a := fun a => by
      by_cases ha : a ∈ ball v r
      exacts [⟨⟨_, K1 (w513889 ha)⟩, fun _ => rfl⟩, ⟨w253539 D, fun n => (ha n).elim⟩]
    choose p hp using this
    exact ((u1 _ p v r T w575353 (fun g => (((w964983.P.w733708 ch).1 (w964983.P.w006277 cn (g.1.map ofReal)).1).mono r1).congr fun a ha =>
      congrArg (w917840 D g) (hp a ha)) fun a ha => by rw [hq, hp a ha]; exact hT ⟨_, w513889 ha, rfl⟩).congr_of_eventuallyEq
      (mem_of_superset (ball_mem_nhds v w575353) fun a ha => (congrArg U (hp a ha).symm).trans (ex _))).differentiableWithinAt
  obtain ⟨v1, v2, v3⟩ := w780697 ⟨h, w005041⟩
  rw [← ex] at v1 v3
  clear u1 w780697 w456038 w475049 w303567 w824431
  refine ⟨(congrArg (w225675 D k U) (w580876 ⟨h, w005041⟩)).ge.trans ((J.w225675 ⟨h, w005041⟩ _ k).trans_le v1),
    fun i y my => (ex ((⟨h, w005041⟩ : v527414 gp D) • ⟨y, my⟩)).trans
    ((v2 (fun g => i g g.2) _).trans (congrArg _ (ex ⟨y, my⟩).symm)), fun φ δ ⟨ψ, p1, p2⟩ w042049 => ?_⟩
  have sub : ball (0 : Fin e → ℂ) (3 * (S.c * (B * τ))) ⊆ ball 0 1 := ball_subset_ball (by linarith)
  have lt : ∀ x : D.X, S.q S.y x < 3 * (S.c * (B * τ)) → k * v974390 D D.y₀ x < (3 * (S.c * B)) ^ 2 := fun x o =>
    (w433707 t2 t0 (by positivity)).1 (by rw [← w223984, ← hq]; linarith)
  have mp := fun a ha => lt _ ((S.w806159 (sub ha)).trans_lt (mem_ball_zero_iff.1 (show a ∈ _ from ha)))
  have := v3 (fun a => φ (S.χ a)) δ ((p1.comp ((differentiableOn_pi.2 fun i => hχ (fun y => D.co D.y₀ y i)
    ⟨fun ξ => ξ i, (differentiable_apply i).differentiableOn, fun _ _ => rfl⟩).mono sub) fun a ha =>
      ⟨_, ⟨(S.χ a).2, mp a ha⟩, rfl⟩).congr fun a ha => p2 _ ⟨(S.χ a).2, mp a ha⟩) fun g o => by
    replace o := Set.mem_Iio.1 o
    have o' := mul_lt_mul_of_pos_left o c0
    have w538570 := (S.v308409 (x := g • S.y) (by linarith)).2
    simp only [w538570]
    rw [w580876, w223984]
    exact w042049 g g.2 (by rw [← w580876]; exact lt _ (by nlinarith [S.c1, mul_pos w858269 t0]))
  rwa [S.w013014, w580876, w223984] at this
end w581521.w260169
