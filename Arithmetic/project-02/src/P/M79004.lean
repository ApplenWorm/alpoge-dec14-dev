import P.M10377

noncomputable section

namespace w439130.w705092.v651840

open w772194 (w566298 w316825 w095509 w823998)

namespace w167065

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal
open w772194 (v506607)

variable {Y : Type} [MeasurableSpace Y] [TopologicalSpace Y] {n : ℕ}

def proj (a z : v506607 (n + 1)) : v506607 (n + 1) := v602423 a (Fin.tail z)

def v667774 (C : w310941 Y (n + 1)) (a : v506607 (n + 1)) (x y : Y) : Prop :=
  ∃ O σ, C.w166675 O σ ∧ Convex ℝ O ∧ C.p x ∈ O ∧ proj a (C.p x) ∈ O ∧ σ (C.p x) = x ∧
    σ (proj a (C.p x)) = y

open Classical in
def w088624 (C : w310941 Y (n + 1)) (a : v506607 (n + 1)) (x : Y) : Y :=
  if h : ∃ y, v667774 C a x y then h.choose else x

lemma w646503 {C : w310941 Y (n + 1)} {O O' : Set (v506607 (n + 1))} {σ : v506607 (n + 1) → Y}
    (h : C.w166675 O σ) (w494166 : IsOpen O') : C.w166675 (O ∩ O') σ :=
  ⟨h.1.inter w494166, inter_subset_left.trans h.2.1, h.2.2.1.mono inter_subset_left,
    fun ξ hξ => h.2.2.2 ξ hξ.1⟩

lemma w944292 {C : w310941 Y (n + 1)} (hG : C.w265654) (a : v506607 (n + 1)) {x : Y}
    {O : Set (v506607 (n + 1))} {σ : v506607 (n + 1) → Y} (hs : C.w166675 O σ) (hc : Convex ℝ O)
    (h1 : C.p x ∈ O) (h2 : proj a (C.p x) ∈ O) (h3 : σ (C.p x) = x) :
    w088624 C a x = σ (proj a (C.p x)) := by
  have hex : ∃ y, v667774 C a x y := ⟨_, O, σ, hs, hc, h1, h2, h3, rfl⟩
  obtain ⟨O', σ', hs', hc', w860464, h2', w977972, w110434⟩ := hex.choose_spec
  have hr : w088624 C a x = hex.choose := by simp only [w088624, hex, ↓reduceDIte]
  rw [hr, ← w110434]
  have w344415 : C.w166675 (O' ∩ O) σ := by rw [inter_comm]; exact w646503 hs hs'.1
  have heq : EqOn σ' σ (O' ∩ O) :=
    hG.unique _ σ' σ (w646503 hs' hs.1) w344415 (hc'.inter hc).isPreconnected
      ⟨C.p x, ⟨w860464, h1⟩, w977972.trans h3.symm⟩
  exact heq ⟨h2', h2⟩

lemma w341070 {C : w310941 Y (n + 1)} (hG : C.w265654) (a : v506607 (n + 1))
    {O : Set (v506607 (n + 1))} {σ : v506607 (n + 1) → Y} (hs : C.w166675 O σ) (hc : Convex ℝ O)
    {ξ : v506607 (n + 1)} (h1 : ξ ∈ O) (h2 : proj a ξ ∈ O) : w088624 C a (σ ξ) = σ (proj a ξ) := by
  have hp : C.p (σ ξ) = ξ := hs.2.2.2 ξ h1
  have := w944292 hG a hs hc (by rw [hp]; exact h1) (by rw [hp]; exact h2) (by rw [hp])
  rw [this, hp]

lemma w191526 (hS : w769482) (a : v506607 (n + 1)) : Continuous (proj a) :=
  (hS n a).2.1.continuous.comp
    (continuous_pi fun i => continuous_apply (Fin.succ i) : Continuous fun z : v506607 (n + 1) =>
      Fin.tail z)

lemma w369450 (z : v506607 (n + 1)) :
    DifferentiableAt ℂ (fun ξ : v506607 (n + 1) => Fin.tail ξ) z :=
  differentiableAt_pi.2 fun i => differentiableAt_apply (Fin.succ i) z

def w292460 (C : w310941 Y (n + 1)) (a : v506607 (n + 1)) (φ : Y → ℝ) : Set (v506607 (n + 1)) :=
  {z | ∃ ρ, ball (proj a z) ρ ⊆ C.base ∧ z ∈ ball (proj a z) ρ ∧
    ∀ x ∈ C.p ⁻¹' {z}, φ (w088624 C a x) < φ x + 1}

lemma w633225 {C : w310941 Y (n + 1)} (hC : C.w767388) (hG : C.w265654) (hS : w769482)
    (a : v506607 (n + 1)) {x : Y} (hx : x ∈ C.v202846) (hl : w282760 a (C.p x) = 0) : w088624 C a x = x := by
  obtain ⟨z, hzx⟩ : ∃ z, C.p x = z := ⟨_, rfl⟩
  have hz : z ∈ C.base := hzx ▸ hx
  rw [hzx] at hl
  have hpz : proj a z = z := ((hS n a).1 z).2.2.1.1 hl
  obtain ⟨ρ, hρ, hb⟩ := Metric.isOpen_iff.1 hC.isOpen z hz
  obtain ⟨d, σ, w217862⟩ := hC.split (ball z ρ) isOpen_ball (convex_ball _ _) hb
  obtain ⟨i, -, hi⟩ := (w217862.2 z (mem_ball_self hρ)).surjOn (show x ∈ C.p ⁻¹' {z} from hzx)
  rw [← hi, w341070 hG a (w217862.1 i) (convex_ball _ _) (mem_ball_self hρ)
    (by rw [hpz]; exact mem_ball_self hρ), hpz]

lemma w459949 {C : w310941 Y (n + 1)} (hC : C.w767388) (hG : C.w265654) (hS : w769482)
    (a : v506607 (n + 1)) (φ : Y → ℝ) {z : v506607 (n + 1)} (hz : z ∈ C.base) (hl : w282760 a z = 0) :
    z ∈ w292460 C a φ := by
  have hpz : proj a z = z := ((hS n a).1 z).2.2.1.1 hl
  obtain ⟨ρ, hρ, hb⟩ := Metric.isOpen_iff.1 hC.isOpen z hz
  refine ⟨ρ, by rw [hpz]; exact hb, by rw [hpz]; exact mem_ball_self hρ, ?_⟩
  intro x hx
  have hx' : C.p x = z := hx
  have hxd : x ∈ C.v202846 := by show C.p x ∈ C.base; rw [hx']; exact hz
  rw [w633225 hC hG hS a hxd (by rw [hx']; exact hl)]
  linarith

lemma w026109 {C : w310941 Y (n + 1)} (hC : C.w767388) (hG : C.w265654) (hS : w769482)
    (a : v506607 (n + 1)) {φ : Y → ℝ} (hφ : ContinuousOn φ C.v202846) : IsOpen (w292460 C a φ) := by
  rw [isOpen_iff_mem_nhds]
  rintro z ⟨ρ, hsub, hz, hw⟩
  obtain ⟨d, σ, w217862⟩ := hC.split (ball (proj a z) ρ) isOpen_ball (convex_ball _ _) hsub
  have hpc := w191526 hS a
  have w175621 : proj a z ∈ ball (proj a z) ρ := mem_ball_self (lt_of_le_of_lt dist_nonneg hz)
  have hd : ∀ᶠ ξ in 𝓝 z, dist ξ (proj a ξ) + dist (proj a ξ) (proj a z) < ρ := by
    have hcont : Continuous fun ξ => dist ξ (proj a ξ) + dist (proj a ξ) (proj a z) :=
      (continuous_id.dist hpc).add (hpc.dist continuous_const)
    have h0 : dist z (proj a z) + dist (proj a z) (proj a z) < ρ := by
      rw [dist_self, add_zero]; exact mem_ball.1 hz
    exact hcont.continuousAt.eventually_lt continuousAt_const h0
  have hwt : ∀ i, ∀ᶠ ξ in 𝓝 z, φ (σ i (proj a ξ)) < φ (σ i ξ) + 1 := by
    intro i
    have hs := w217862.1 i
    have w515693 : ContinuousOn (fun ξ => φ (σ i ξ)) (ball (proj a z) ρ) :=
      hφ.comp hs.2.2.1 (fun ξ hξ => by
        show C.p (σ i ξ) ∈ C.base
        rw [hs.2.2.2 ξ hξ]; exact hsub hξ)
    have c1 : ContinuousAt (fun ξ => φ (σ i ξ)) z := w515693.continuousAt (isOpen_ball.mem_nhds hz)
    have c2 : ContinuousAt (fun ξ => φ (σ i (proj a ξ))) z :=
      (w515693.continuousAt (isOpen_ball.mem_nhds w175621)).comp hpc.continuousAt
    have h0 : φ (σ i (proj a z)) < φ (σ i z) + 1 := by
      have := hw (σ i z) (show C.p (σ i z) = z from hs.2.2.2 z hz)
      rwa [w341070 hG a hs (convex_ball _ _) hz w175621] at this
    exact c2.eventually_lt (c1.add continuousAt_const) h0
  filter_upwards [hd, Filter.eventually_all.2 hwt] with ξ hξ w965942
  have w509855 : ξ ∈ ball (proj a z) ρ :=
    mem_ball.2 (lt_of_le_of_lt (dist_triangle _ _ _) hξ)
  have w170758 : proj a ξ ∈ ball (proj a z) ρ :=
    mem_ball.2 (by linarith [dist_nonneg (x := ξ) (y := proj a ξ)])
  refine ⟨ρ - dist (proj a ξ) (proj a z), ?_, ?_, ?_⟩
  · exact (ball_subset_ball' (by linarith)).trans hsub
  · rw [mem_ball]; linarith
  · intro x hx
    obtain ⟨i, -, rfl⟩ := (w217862.2 ξ w509855).surjOn hx
    rw [w341070 hG a (w217862.1 i) (convex_ball _ _) w509855 w170758]
    exact w965942 i

omit [MeasurableSpace Y] [TopologicalSpace Y] in
lemma w569586 {x y : Y} (φ : Y → ℝ) (f : Y → ℂ) (h : φ y < φ x + 1) :
    ENNReal.ofReal (‖f y‖ ^ 2 * Real.exp (-φ x)) ≤ 3 * wt f φ y := by
  unfold wt
  have h3 : (3 : ℝ≥0∞) = ENNReal.ofReal 3 := by norm_num
  rw [h3, ← ENNReal.ofReal_mul (by norm_num)]
  apply ENNReal.ofReal_le_ofReal
  have he1 : Real.exp 1 ≤ 3 := by
    have := Real.exp_one_lt_d9; norm_num at this; linarith
  have he : Real.exp (-φ x) ≤ 3 * Real.exp (-φ y) := by
    calc Real.exp (-φ x) ≤ Real.exp (1 + -φ y) := Real.exp_le_exp.2 (by linarith)
      _ = Real.exp 1 * Real.exp (-φ y) := Real.exp_add _ _
      _ ≤ 3 * Real.exp (-φ y) := mul_le_mul_of_nonneg_right he1 (Real.exp_pos _).le
  calc ‖f y‖ ^ 2 * Real.exp (-φ x) ≤ ‖f y‖ ^ 2 * (3 * Real.exp (-φ y)) :=
        mul_le_mul_of_nonneg_left he (sq_nonneg _)
    _ = 3 * (‖f y‖ ^ 2 * Real.exp (-φ y)) := by ring

lemma w499379 {C : w310941 Y (n + 1)} (hC : C.w767388) (hG : C.w265654) (hS : w769482) (a : v506607 (n + 1))
    (φ : Y → ℝ) {f : Y → ℂ} (hf : C.w658539 a f) :
    (C.v243971 (w292460 C a φ)).w750543 fun x => f (w088624 C a x) := by
  intro x hx
  change C.p x ∈ w292460 C a φ at hx
  change DifferentiableAt ℂ ((fun x => f (w088624 C a x)) ∘ C.sec x) (C.p x)
  obtain ⟨z, hzx⟩ : ∃ z, C.p x = z := ⟨_, rfl⟩
  rw [hzx] at hx ⊢
  obtain ⟨ρ, hsub, hz, -⟩ := hx
  obtain ⟨d, σ, w217862⟩ := hC.split (ball (proj a z) ρ) isOpen_ball (convex_ball _ _) hsub
  have w175621 : proj a z ∈ ball (proj a z) ρ := mem_ball_self (lt_of_le_of_lt dist_nonneg hz)
  obtain ⟨i, -, hi⟩ := (w217862.2 z hz).surjOn (show x ∈ C.p ⁻¹' {z} from hzx)
  have hs := w217862.1 i
  have w114966 : C.sec x =ᶠ[𝓝 z] σ i := by rw [← hi]; exact (hG.w793227 _ _ hs).2 z hz
  have w000881 : ((fun x => f (w088624 C a x)) ∘ C.sec x) =ᶠ[𝓝 z]
      fun ξ => f (σ i (v602423 a (Fin.tail ξ))) := by
    have hO : ∀ᶠ ξ in 𝓝 z, ξ ∈ ball (proj a z) ρ := isOpen_ball.mem_nhds hz
    have w494166 : ∀ᶠ ξ in 𝓝 z, proj a ξ ∈ ball (proj a z) ρ :=
      (w191526 hS a).continuousAt.preimage_mem_nhds (isOpen_ball.mem_nhds w175621)
    filter_upwards [w114966, hO, w494166] with ξ h1 h2 h3
    simp only [Function.comp_apply]
    rw [h1, w341070 hG a hs (convex_ball _ _) h2 h3]
    rfl
  have hdiff : DifferentiableAt ℂ (fun ξ : v506607 (n + 1) => f (σ i (v602423 a (Fin.tail ξ)))) z := by
    have hF := hf _ _ hs
    have hopen : IsOpen (v602423 a ⁻¹' ball (proj a z) ρ) :=
      isOpen_ball.preimage (hS n a).2.1.continuous
    have hmem : Fin.tail z ∈ v602423 a ⁻¹' ball (proj a z) ρ := w175621
    exact (hF.differentiableAt (hopen.mem_nhds hmem)).comp z (w369450 z)
  exact hdiff.congr_of_eventuallyEq w000881

lemma w903181 {C : w310941 Y (n + 1)} (hC : C.w767388) (hG : C.w265654) (a : v506607 (n + 1))
    (φ : Y → ℝ) (f : Y → ℂ) {z : v506607 (n + 1)} (w830813 : z ∈ w292460 C a φ) :
    ∑' x : C.p ⁻¹' {z}, wt (fun x => f (w088624 C a x)) φ x ≤
      3 * ∑' x : C.p ⁻¹' {v602423 a (Fin.tail z)}, wt f φ x := by
  obtain ⟨ρ, hsub, hz, hw⟩ := w830813
  obtain ⟨d, σ, w217862⟩ := hC.split (ball (proj a z) ρ) isOpen_ball (convex_ball _ _) hsub
  have w175621 : proj a z ∈ ball (proj a z) ρ := mem_ball_self (lt_of_le_of_lt dist_nonneg hz)
  have w428092 : ∀ x : C.p ⁻¹' {z}, w088624 C a x.1 ∈ C.p ⁻¹' {v602423 a (Fin.tail z)} := by
    rintro ⟨x, hx⟩
    obtain ⟨i, -, rfl⟩ := (w217862.2 z hz).surjOn hx
    rw [w341070 hG a (w217862.1 i) (convex_ball _ _) hz w175621]
    exact (w217862.1 i).2.2.2 _ w175621
  let m : C.p ⁻¹' {z} → C.p ⁻¹' {v602423 a (Fin.tail z)} := fun x => ⟨w088624 C a x.1, w428092 x⟩
  have hinj : Function.Injective m := by
    rintro ⟨x, hx⟩ ⟨x', hx'⟩ h
    obtain ⟨i, -, rfl⟩ := (w217862.2 z hz).surjOn hx
    obtain ⟨j, -, rfl⟩ := (w217862.2 z hz).surjOn hx'
    have h' : σ i (proj a z) = σ j (proj a z) := by
      have := congrArg Subtype.val h
      simp only [m] at this
      rwa [w341070 hG a (w217862.1 i) (convex_ball _ _) hz w175621,
        w341070 hG a (w217862.1 j) (convex_ball _ _) hz w175621] at this
    have hij : i = j := (w217862.2 _ w175621).injOn (mem_univ _) (mem_univ _) h'
    subst hij; rfl
  calc ∑' x : C.p ⁻¹' {z}, wt (fun x => f (w088624 C a x)) φ x
      ≤ ∑' x : C.p ⁻¹' {z}, 3 * wt f φ (m x) :=
        ENNReal.tsum_le_tsum fun x => w569586 φ f (hw x.1 x.2)
    _ = 3 * ∑' x : C.p ⁻¹' {z}, wt f φ (m x) := ENNReal.tsum_mul_left
    _ ≤ 3 * ∑' y : C.p ⁻¹' {v602423 a (Fin.tail z)}, wt f φ y :=
        by gcongr; exact ENNReal.tsum_comp_le_tsum_of_injective hinj fun y => wt f φ y

end w167065

theorem w167065 : w564264 := by
  intro w537204 hS n Y _ _ C a φ f hC hφ hf
  have hG : C.w265654 := w537204.germ (n + 1) Y C hC
  refine ⟨w167065.w292460 C a φ, fun x => f (w167065.w088624 C a x),
    w167065.w026109 hC hG hS a hφ, fun z hz => ?_,
    fun z hz hl => w167065.w459949 hC hG hS a φ hz hl, w167065.w499379 hC hG hS a φ hf,
    fun x hx hl => ?_, fun z hz => w167065.w903181 hC hG a φ f hz⟩
  · obtain ⟨ρ, hsub, hzb, -⟩ := hz
    exact hsub hzb
  · show f _ = f x
    rw [w167065.w633225 hC hG hS a hx hl]

end w439130.w705092.v651840
