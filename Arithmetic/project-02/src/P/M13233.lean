import P.M40020

noncomputable section

open MeasureTheory Metric Set Filter Topology

namespace w439130.w705092.Order
open w772194 (v506607 w142498)

variable {n : ℕ} {X : Type} [TopologicalSpace X]

private lemma w772980 {U : w166840 X n} {f g : X → ℂ} (hf : U.w750543 f) (hg : U.w750543 g) : U.w750543 (f * g) :=
  fun O σ hσ => (hf O σ hσ).mul (hg O σ hσ)

private lemma w811651 {U : w166840 X n} {f g : X → ℂ} (hf : U.w750543 f) (h : EqOn f g U.Ω) : U.w750543 g :=
  fun O σ hσ => (hf O σ hσ).congr fun ξ hξ => (h (hσ.2.2 ξ hξ).1).symm

private lemma w063522 (w727006 : v602443) {U : w166840 X n} (hU : U.w169128) {g : X → ℂ}
    (hg : U.w750543 g) {x₀ : X} (hx₀ : x₀ ∈ U.Ω) (w553681 : g x₀ ≠ 0) {Q : MvPolynomial (Fin n) ℂ} (hQ : Q ≠ 0) :
    ∃ x ∈ U.Ω, g x ≠ 0 ∧ MvPolynomial.eval (U.p x) Q ≠ 0 := by
  obtain ⟨O, σ, hσ, w538510, w507174, hdiff⟩ := ((w727006.w793227 n X U hU).2.2.2.2.1 g).1 hg x₀ hx₀
  have hW : IsOpen (O ∩ (g ∘ σ) ⁻¹' {0}ᶜ) := hdiff.continuousOn.isOpen_inter_preimage hσ.1 isOpen_compl_singleton
  obtain ⟨r, hr, w076686⟩ := Metric.isOpen_iff.1 hW (U.p x₀) ⟨w538510, by simpa [w507174] using w553681⟩
  by_contra w713276
  push Not at w713276
  apply hQ
  refine MvPolynomial.funext_set (fun i => ball (U.p x₀ i) r)
    (fun i => infinite_of_mem_nhds _ (ball_mem_nhds _ hr)) fun ξ hξ => ?_
  rw [← ball_pi _ hr] at hξ
  obtain ⟨w509855, w755397⟩ := w076686 hξ
  have w786965 := hσ.2.2 ξ w509855
  simpa [w786965.2] using w713276 (σ ξ) w786965.1 w755397

private lemma w578395 {X' : Type} [TopologicalSpace X'] {Ω S : Set X} {π : X' → X}
    (hπ : IsCoveringMapOn π Ω) {F : X' → ℝ} {G : X → ℝ} (hF : ContinuousOn F (π ⁻¹' Ω)) (hG : ContinuousOn G Ω)
    (hS : S ⊆ Ω) (hd : Ω ⊆ closure S)
    (h : ∀ x ∈ S, ∀ A : Finset X', (∀ z ∈ A, π z = x) → ∑ z ∈ A, F z ≤ G x) :
    ∀ x ∈ Ω, ∀ A : Finset X', (∀ z ∈ A, π z = x) → ∑ z ∈ A, F z ≤ G x := by
  classical
  intro x hx A hA
  obtain ⟨-, W, hxW, hW, -, H, hH⟩ := hπ x hx
  let T : X → X' → X' := fun y z =>
    if hy : y ∈ W then if hz : π z ∈ W then (H.symm (⟨y, hy⟩, (H ⟨z, hz⟩).2)).1 else z else z
  have w108892 : ∀ y ∈ W, ∀ z, π z ∈ W → π (T y z) = y := by
    intro y hy z hz
    simp only [T, hy, hz, ↓reduceDIte]
    rw [← hH]
    simp
  have w318454 : ∀ z, π z ∈ W → T (π z) z = z := by
    intro z hz
    simp only [T, hz, ↓reduceDIte]
    have : (⟨π z, hz⟩ : W) = (H ⟨z, hz⟩).1 := Subtype.ext (hH ⟨z, hz⟩).symm
    rw [this]
    simp
  have w249976 : ∀ y ∈ W, ∀ z z', π z = x → π z' = x → T y z = T y z' → z = z' := by
    intro y hy z z' hz hz' he
    have w925840 : π z ∈ W := hz ▸ hxW
    have w560772 : π z' ∈ W := hz' ▸ hxW
    simp only [T, hy, w925840, w560772, ↓reduceDIte] at he
    have h2 : (H ⟨z, w925840⟩).2 = (H ⟨z', w560772⟩).2 := by
      have := congrArg (fun w => (H w).2) (Subtype.ext he :
        (H.symm (⟨y, hy⟩, (H ⟨z, w925840⟩).2) : π ⁻¹' W) = H.symm (⟨y, hy⟩, (H ⟨z', w560772⟩).2))
      simpa using this
    have h1 : (H ⟨z, w925840⟩).1 = (H ⟨z', w560772⟩).1 := Subtype.ext (by rw [hH, hH]; simp [hz, hz'])
    exact congrArg Subtype.val (H.injective (Prod.ext h1 h2))
  have w764742 : ∀ z, π z ∈ W → ContinuousOn (fun y => T y z) W := by
    intro z hz
    rw [continuousOn_iff_continuous_domRestrict]
    have : W.domRestrict (fun y => T y z) = fun y : W => (H.symm (y, (H ⟨z, hz⟩).2)).1 := by
      funext y
      simp [T, hz]
    rw [this]
    fun_prop
  have hψ : ContinuousOn (fun y => ∑ z ∈ A, F (T y z)) (W ∩ Ω) := by
    refine continuousOn_finsetSum A fun z hz => ?_
    have w925840 : π z ∈ W := (hA z hz) ▸ hxW
    refine hF.comp ((w764742 z w925840).mono inter_subset_left) fun y hy => ?_
    show π (T y z) ∈ Ω
    rw [w108892 y hy.1 z w925840]
    exact hy.2
  have w005232 : x ∈ closure (W ∩ S) := hW.inter_closure ⟨hxW, hd hx⟩
  have key := ContinuousWithinAt.closure_le (f := fun y => ∑ z ∈ A, F (T y z)) (g := G) w005232
    ((hψ x ⟨hxW, hx⟩).mono fun y hy => ⟨hy.1, hS hy.2⟩) ((hG x hx).mono fun y hy => hS hy.2) (by
      intro y hy
      rw [← Finset.sum_image (f := F) (g := fun z => T y z)
        fun z hz z' hz' he => w249976 y hy.1 z z' (hA z hz) (hA z' hz') he]
      refine h y hy.2 _ fun w hw => ?_
      obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 hw
      exact w108892 y hy.1 z ((hA z hz) ▸ hxW))
  have hfix : ∀ z ∈ A, T x z = z := fun z hz => by
    have := w318454 z ((hA z hz) ▸ hxW)
    rwa [hA z hz] at this
  calc ∑ z ∈ A, F z = ∑ z ∈ A, F (T x z) := Finset.sum_congr rfl fun z hz => by rw [hfix z hz]
    _ ≤ G x := key

private lemma w584610 {ι : Type} [Fintype ι] (v : ι → ℂ) : 0 ≤ w142498 v :=
  Finset.sum_nonneg fun _ _ => by positivity

private lemma w970712 (ξ : v506607 n) : ‖ξ‖ ^ 2 ≤ w142498 ξ := by
  have h : ‖ξ‖ ≤ √(w142498 ξ) := (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2 fun i => by
    rw [← abs_norm]
    exact Real.abs_le_sqrt (Finset.single_le_sum (f := fun j => ‖ξ j‖ ^ 2) (fun j _ => by positivity)
      (Finset.mem_univ i))
  calc ‖ξ‖ ^ 2 ≤ √(w142498 ξ) ^ 2 := by gcongr
    _ = w142498 ξ := Real.sq_sqrt (w584610 ξ)

private lemma w343073 (ξ w545084 : v506607 n) {r : ℝ} (hr : 0 < r) :
    max 1 (‖ξ - w545084‖ / r) ^ (2 * 1) ≤ (1 + 2 * (1 + w142498 w545084) / r ^ 2) * (1 + w142498 ξ) := by
  have h1 := w970712 ξ
  have h2 := w970712 w545084
  have hn := w584610 ξ
  have hn₀ := w584610 w545084
  have ht : ‖ξ - w545084‖ ^ 2 ≤ 2 * w142498 ξ + 2 * w142498 w545084 := by
    have := norm_sub_le ξ w545084
    nlinarith [mul_self_le_mul_self (norm_nonneg _) this, sq_nonneg (‖ξ‖ - ‖w545084‖)]
  have hm : max 1 (‖ξ - w545084‖ / r) ^ (2 * 1) ≤ 1 + ‖ξ - w545084‖ ^ 2 / r ^ 2 := by
    rcases le_total 1 (‖ξ - w545084‖ / r) with h | h
    · rw [max_eq_right h, show 2 * 1 = 2 from rfl, div_pow]
      linarith
    · rw [max_eq_left h]
      norm_num
      positivity
  have h3 : 2 * w142498 ξ + 2 * w142498 w545084 ≤ 2 * (1 + w142498 w545084) * (1 + w142498 ξ) := by nlinarith
  have h4 : (2 * w142498 ξ + 2 * w142498 w545084) / r ^ 2 ≤ 2 * (1 + w142498 w545084) * (1 + w142498 ξ) / r ^ 2 := by gcongr
  have h5 : ‖ξ - w545084‖ ^ 2 / r ^ 2 ≤ (2 * w142498 ξ + 2 * w142498 w545084) / r ^ 2 := by gcongr
  calc _ ≤ 1 + ‖ξ - w545084‖ ^ 2 / r ^ 2 := hm
    _ ≤ 1 + 2 * (1 + w142498 w545084) * (1 + w142498 ξ) / r ^ 2 := by linarith
    _ ≤ _ := by
      rw [add_mul, one_mul, div_mul_eq_mul_div]
      linarith

private lemma w801595 {U : w166840 X n} (hU : U.w169128) {X' : Type} [TopologicalSpace X'] {π : X' → X}
    {e : ℕ} (hπ : U.v372544 π e) (ξ : v506607 n) : ((U.pull π).v288850 ξ).Finite :=
  (hU.2.2.2 ξ).preimage' fun y hy => Set.finite_of_encard_eq_coe (hπ.2 y hy.1)

private lemma w011040 (w727006 : v602443) {U V : w166840 X n} (hU : U.w169128) (hV : V.w169128)
    (w536982 : V.Ω.Nonempty) (hVU : V.Ω ⊆ U.Ω) {ι : Type} [Fintype ι] {k : ι → X → ℂ} (hk : ∀ i, V.w750543 (k i)) :
    ∃ (K : Set (v506607 n)) (C : ℝ), w465722 U.Δ K ∧ 0 ≤ C ∧ ∀ (X' : Type) [TopologicalSpace X'] (π : X' → X)
      (e : ℕ) (b : ℝ), U.v372544 π e → V.v372544 π e → 0 ≤ b → ∀ f : X' → ℂ, (V.pull π).w750543 f →
      (∃ c : ℝ, ∀ z, π z ∈ V.Ω → ‖f z‖ ^ 2 * v728589 k (π z) ≤ c * (1 + w142498 (V.p (π z)))) →
      (∀ ξ ∈ K, ∑ᶠ z ∈ (U.pull π).v288850 ξ, ‖f z‖ ^ 2 ≤ b) → ∀ x ∈ V.Ω, ∀ A : Finset X', (∀ z ∈ A, π z = x) →
        (∑ z ∈ A, ‖f z‖ ^ 2) * v728589 k x ≤ C * b * (1 + w142498 (V.p x)) := by
  classical
  obtain ⟨x₀, hx₀⟩ := w536982
  set w545084 := V.p x₀
  obtain ⟨ε, hε, hball⟩ : ∃ ε > 0, ball w545084 ε ⊆ {ξ | MvPolynomial.eval ξ V.Δ ≠ 0} :=
    Metric.isOpen_iff.1 (isOpen_ne_fun (MvPolynomial.continuous_eval _) continuous_const) w545084 (hV.2.1 x₀ hx₀)
  set r := ε / 2 with w125413
  have hr : 0 < r := by positivity
  have hrε : closedBall w545084 r ⊆ ball w545084 ε := closedBall_subset_ball (by rw [w125413]; linarith)
  obtain ⟨σ, hσ, hbij⟩ := (w727006.w793227 n X V hV).2.2.1 (ball w545084 ε) isOpen_ball (convex_ball _ _) hball
  have hUp : ContinuousOn U.p U.Ω := (w727006.w793227 n X U hU).1
  have w046466 : ∀ i, ContinuousOn (fun ξ => w705092.v728589 k (σ i ξ)) (ball w545084 ε) := fun i => by
    simp only [w705092.v728589, w142498]
    exact continuousOn_finsetSum _ fun j _ => ((hk j _ _ (hσ i)).continuousOn.norm.pow 2)
  choose M hM using fun i => (isCompact_closedBall w545084 r).exists_bound_of_continuousOn ((w046466 i).mono hrε)
  set w427199 := ∑ i, |M i|
  have w245137 : ∀ i, ∀ ξ ∈ closedBall w545084 r, w705092.v728589 k (σ i ξ) ≤ w427199 := fun i ξ hξ =>
    calc _ ≤ ‖w705092.v728589 k (σ i ξ)‖ := Real.le_norm_self _
      _ ≤ M i := hM i ξ hξ
      _ ≤ |M i| := le_abs_self _
      _ ≤ w427199 := Finset.single_le_sum (f := fun j => |M j|) (fun j _ => abs_nonneg _) (Finset.mem_univ i)
  have w968751 : 0 ≤ w427199 := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hmem : ∀ i, ∀ ξ ∈ closedBall w545084 r, σ i ξ ∈ V.Ω := fun i ξ hξ => ((hσ i).2.2 ξ (hrε hξ)).1
  set K := ⋃ i, (fun ξ => U.p (σ i ξ)) '' closedBall w545084 r
  set C₁ := 1 + 2 * (1 + w142498 w545084) / r ^ 2
  have hC₁ : 0 ≤ C₁ := by have := w584610 w545084; positivity
  refine ⟨K, V.v957260 * w427199 * C₁, ⟨isCompact_iUnion fun i => (isCompact_closedBall _ _).image_of_continuousOn
    (hUp.comp ((hσ i).2.1.mono hrε) fun ξ hξ => hVU (hmem i ξ hξ)), ?_⟩, by positivity, ?_⟩
  · intro ξ hξ
    obtain ⟨i, η, hη, rfl⟩ := mem_iUnion.1 hξ
    exact hU.2.1 _ (hVU (hmem i η hη))
  intro X' _ π e b hcU w093242 hb f hf ⟨c, hc⟩ hK x hx A hA
  have hcov := w727006.cover n X X' V π e hV w093242
  let g : ι → X' → ℂ := fun i z => if π z ∈ V.Ω then f z * k i (π z) else 0
  have w255363 : ∀ z, π z ∈ V.Ω → w705092.v728589 g z = ‖f z‖ ^ 2 * w705092.v728589 k (π z) := by
    intro z hz
    simp only [w705092.v728589, w142498, g, hz, ite_true, norm_mul, mul_pow, Finset.mul_sum]
  have w877081 : ∀ z, 0 ≤ w705092.v728589 g z := fun z => w584610 _
  have hg : ∀ i, g i ∈ (V.pull π).v832321 (((1 : ℕ) : ℝ) • (V.pull π).α) := by
    intro i
    refine ⟨w811651 (w772980 hf (hcov.2.2.1 _ (hk i))) fun z hz => ?_, fun z hz => by simp [g, show π z ∉ V.Ω from hz], |c|,
      fun z hz => ?_⟩
    · simp only [g, show π z ∈ V.Ω from hz, ite_true]
      rfl
    · have hz' : π z ∈ V.Ω := hz
      have h1 : ‖g i z‖ ^ 2 ≤ w705092.v728589 g z :=
        Finset.single_le_sum (f := fun j => ‖g j z‖ ^ 2) (fun j _ => by positivity) (Finset.mem_univ i)
      have w354342 : Real.exp ((((1 : ℕ) : ℝ) • (V.pull π).α) z) = 1 + w142498 (V.p (π z)) := by
        simp only [Nat.cast_one, one_smul, w166840.α, w166840.pull, Function.comp]
        exact Real.exp_log (by have := w584610 (V.p (π z)); positivity)
      rw [w354342]
      have := w584610 (V.p (π z))
      calc ‖g i z‖ ^ 2 ≤ w705092.v728589 g z := h1
        _ = ‖f z‖ ^ 2 * w705092.v728589 k (π z) := w255363 z hz'
        _ ≤ c * (1 + w142498 (V.p (π z))) := hc z hz'
        _ ≤ |c| * (1 + w142498 (V.p (π z))) := by gcongr; exact le_abs_self c
  have hB := w727006.bernstein n X' (V.pull π) ι g 1 w545084 r (V.v957260 * w427199 * b) hcov.1 hg hr (fun ξ hξ => by
    refine ⟨hball (hrε hξ), ?_⟩
    have w423081 : (V.pull π).v288850 ξ = ⋃ i, π ⁻¹' {σ i ξ} := by
      ext z
      simp only [w166840.v288850, w166840.pull, mem_inter_iff, mem_preimage, mem_iUnion, mem_singleton_iff,
        Function.comp]
      constructor
      · rintro ⟨hz, w596079⟩
        obtain ⟨i, -, hi⟩ := (hbij ξ (hrε hξ)).surjOn (show π z ∈ V.v288850 ξ from ⟨hz, w596079⟩)
        exact ⟨i, hi.symm⟩
      · rintro ⟨i, hi⟩
        rw [hi]
        exact (hbij ξ (hrε hξ)).mapsTo (mem_univ i)
    have hfin : ∀ i, (π ⁻¹' {σ i ξ}).Finite := fun i => Set.finite_of_encard_eq_coe (w093242.2 _ (hmem i ξ hξ))
    rw [w423081, finsum_mem_iUnion (fun i j hij => Disjoint.preimage π (disjoint_singleton.2 fun h =>
      hij ((hbij ξ (hrε hξ)).injOn (mem_univ _) (mem_univ _) h))) hfin, finsum_eq_sum_of_fintype]
    calc ∑ i, ∑ᶠ z ∈ π ⁻¹' {σ i ξ}, w705092.v728589 g z ≤ ∑ _i : Fin V.v957260, w427199 * b := by
          refine Finset.sum_le_sum fun i _ => ?_
          have hy := hmem i ξ hξ
          have hF := w801595 hU hcU (U.p (σ i ξ))
          have w285144 := hK (U.p (σ i ξ)) (mem_iUnion.2 ⟨i, mem_image_of_mem _ hξ⟩)
          rw [finsum_mem_eq_finite_toFinset_sum _ hF] at w285144
          rw [finsum_mem_eq_finite_toFinset_sum _ (hfin i)]
          have hsum : ∑ z ∈ (hfin i).toFinset, w705092.v728589 g z =
              (∑ z ∈ (hfin i).toFinset, ‖f z‖ ^ 2) * w705092.v728589 k (σ i ξ) := by
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun z hz => ?_
            have hz' : π z = σ i ξ := (hfin i).mem_toFinset.1 hz
            rw [w255363 z (hz' ▸ hy), hz']
          have hle : ∑ z ∈ (hfin i).toFinset, ‖f z‖ ^ 2 ≤ b := by
            refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg (fun z hz => ?_) fun _ _ _ => by positivity) w285144
            have hz' : π z = σ i ξ := (hfin i).mem_toFinset.1 hz
            exact hF.mem_toFinset.2 ⟨show π z ∈ U.Ω from hz' ▸ hVU hy, by show U.p (π z) = U.p (σ i ξ); rw [hz']⟩
          rw [hsum, mul_comm w427199 b]
          exact mul_le_mul hle (w245137 i ξ hξ) (w584610 _) hb
      _ = V.v957260 * w427199 * b := by simp [Finset.sum_const, mul_assoc])
  have w896599 := w801595 hV w093242 (V.p x)
  have hx' := hB (V.p x)
  rw [finsum_mem_eq_finite_toFinset_sum _ w896599] at hx'
  have hA' : ∑ z ∈ A, w705092.v728589 g z ≤ ∑ z ∈ w896599.toFinset, w705092.v728589 g z :=
    Finset.sum_le_sum_of_subset_of_nonneg (fun z hz => w896599.mem_toFinset.2
      ⟨show π z ∈ V.Ω from (hA z hz).symm ▸ hx, by simp [w166840.pull, Function.comp, hA z hz]⟩)
      fun z _ _ => w877081 z
  have w459112 : ∑ z ∈ A, w705092.v728589 g z = (∑ z ∈ A, ‖f z‖ ^ 2) * w705092.v728589 k x := by
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun z hz => by rw [w255363 z ((hA z hz).symm ▸ hx), hA z hz]
  have hMb : 0 ≤ (V.v957260 : ℝ) * w427199 * b := by positivity
  calc (∑ z ∈ A, ‖f z‖ ^ 2) * w705092.v728589 k x = ∑ z ∈ A, w705092.v728589 g z := w459112.symm
    _ ≤ V.v957260 * w427199 * b * max 1 (‖V.p x - w545084‖ / r) ^ (2 * 1) := hA'.trans hx'
    _ ≤ V.v957260 * w427199 * b * (C₁ * (1 + w142498 (V.p x))) := by gcongr; exact w343073 _ _ hr
    _ = V.v957260 * w427199 * C₁ * b * (1 + w142498 (V.p x)) := by ring

private def w749443 (ξ : v506607 n) (l : Option (Fin n)) : ℂ := l.elim 1 ξ

private lemma w766446 (ξ : v506607 n) : w142498 (w749443 ξ) = 1 + w142498 ξ := by
  simp [w142498, w749443, Fintype.sum_option]

private lemma w521052 {ι κ : Type} [Fintype ι] [Fintype κ] (u : ι → ℂ) (v : κ → ℂ) :
    w142498 (fun q : ι × κ => u q.1 * v q.2) = w142498 u * w142498 v := by
  rw [w142498, w142498, w142498, Fintype.sum_prod_type, Finset.sum_mul_sum]
  simp [mul_pow]

private lemma w447586 {ι : Type} [Fintype ι] (u : ι → ℂ) (c : ℂ) :
    w142498 (fun i => u i * c) = w142498 u * ‖c‖ ^ 2 := by
  simp [w142498, mul_pow, Finset.sum_mul]

theorem w701035 : w132509 := by
  intro w727006 n X _ U L hU hL
  obtain ⟨B, B', ⟨w365380, w700302, w712313, hA⟩, ⟨w769371, w817237, w173605, hB⟩, rfl⟩ := hL
  obtain ⟨x₀, hx₀⟩ := hU.2.nonempty
  have w245098 := w727006.w998366 n X U hU.1
  have w346977 := w727006.w793227 n X U hU.1
  obtain ⟨k₀, hk₀⟩ : ∃ k, w700302 k x₀ ≠ 0 := by
    by_contra! h0
    have := (hA x₀ hx₀).1
    simp [w705092.v728589, w142498, h0] at this
  have w724196 : ∀ l : Option (Fin n), U.w418478 fun x => w749443 (U.p x) l := by
    intro l
    refine w245098.2.2.1 _ _ (w245098.1 (l.elim 1 MvPolynomial.X)) fun x _ => ?_
    cases l <;> simp [w749443]
  set W : Fin w365380 × Option (Fin n) → X → ℂ := fun q x => w700302 q.1 x * w749443 (U.p x) q.2 with w591657
  have w232779 : ∀ q, U.w418478 (W q) := fun q => (w245098.2.1 _ _ (w712313 q.1) (w724196 q.2)).2
  have w405181 : ∀ x, w705092.v728589 W x = w705092.v728589 w700302 x * (1 + w142498 (U.p x)) := fun x => by
    simp only [w705092.v728589, W]
    rw [w521052 (fun k => w700302 k x) (w749443 (U.p x)), w766446]
  have hind : U.Indep (W ∘ fun i => (k₀, some i)) (W (k₀, none)) := by
    intro Q hQ
    obtain ⟨x, hx, hgx, hQx⟩ := w063522 w727006 hU.1 (w712313 k₀).1 hx₀ hk₀ hQ
    refine ⟨x, hx, by simpa [W, w749443] using hgx, ?_⟩
    convert hQx using 3
    funext i
    simp [W, w749443, hgx]
  obtain ⟨V, J, h, w240050, hV, w146983, w412011⟩ :=
    w727006.w265628 n X U (Fin w365380 × Option (Fin n)) W (k₀, none) (fun i => (k₀, some i)) hU w232779 hind
  obtain ⟨w197234, w536982, ⟨h', w319595, w833412, -⟩, hUV, -⟩ := id hV
  have hVU : V.Ω ⊆ U.Ω := by rw [w833412]; exact fun x hx => hx.1
  set k : Fin w769371 × Option (Fin n) → X → ℂ := fun q x => w817237 q.1 x * w749443 (U.p x) q.2 * (h x)⁻¹ with w082246
  have hk : ∀ q, V.w750543 (k q) := fun q => by
    have w159164 := w727006.w998366 n X V w197234
    have hinv : V.w418478 h⁻¹ := w159164.2.2.2.2.1 h (hUV h w146983) fun x hx => (w412011 x hx).1
    exact ((w159164.2.1 _ _ (w159164.2.1 _ _ (hUV _ (w173605 q.1)) (hUV _ (w724196 q.2))).2 hinv).2).1
  have w046466 : ∀ x, w705092.v728589 k x = w705092.v728589 w817237 x * (1 + w142498 (U.p x)) * (‖h x‖ ^ 2)⁻¹ := fun x => by
    simp only [w705092.v728589, k]
    rw [w447586 (fun q : Fin w769371 × Option (Fin n) => w817237 q.1 x * w749443 (U.p x) q.2) (h x)⁻¹,
      w521052 (fun j => w817237 j x) (w749443 (U.p x)), w766446, norm_inv, inv_pow]
  have w354342 : ∀ x ∈ U.Ω, Real.exp ((B - B') x) = w705092.v728589 w700302 x / w705092.v728589 w817237 x := fun x hx => by
    rw [Pi.sub_apply, (hA x hx).2, (hB x hx).2, Real.exp_sub, Real.exp_log (hA x hx).1, Real.exp_log (hB x hx).1]
  obtain ⟨K, C, hK, w819175, hbound⟩ := w011040 w727006 hU.1 w197234 w536982 hVU hk
  refine ⟨K, C * max w240050 0, hK, ?_⟩
  intro X' _ π e b hcov hb f hf w594884
  obtain ⟨hfhol, -, c, hc⟩ := hf
  have hch := (w727006.change n X U V J hU hV).2.2.2 X' π e hcov
  have hbdd : ∃ c' : ℝ, ∀ z, π z ∈ V.Ω → ‖f z‖ ^ 2 * w705092.v728589 k (π z) ≤ c' * (1 + w142498 (V.p (π z))) := by
    refine ⟨max c 0 * w240050, fun z hz => ?_⟩
    have w453528 := hVU hz
    obtain ⟨w767044, w974735, -⟩ := w412011 (π z) hz
    have w671926 := (hA _ w453528).1
    have hB0 := (hB _ w453528).1
    have hP : 0 < 1 + w142498 (U.p (π z)) := by linarith [w584610 (U.p (π z))]
    have hH : 0 < ‖h (π z)‖ ^ 2 := pow_pos (norm_pos_iff.2 w767044) 2
    have hf2 : ‖f z‖ ^ 2 ≤ max c 0 * (w705092.v728589 w700302 (π z) / w705092.v728589 w817237 (π z)) := by
      have := hc z w453528
      rw [Function.comp_apply, w354342 _ w453528] at this
      exact this.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
    rw [w046466, w405181] at *
    calc ‖f z‖ ^ 2 * (w705092.v728589 w817237 (π z) * (1 + w142498 (U.p (π z))) * (‖h (π z)‖ ^ 2)⁻¹)
        ≤ max c 0 * (w705092.v728589 w700302 (π z) / w705092.v728589 w817237 (π z)) *
          (w705092.v728589 w817237 (π z) * (1 + w142498 (U.p (π z))) * (‖h (π z)‖ ^ 2)⁻¹) :=
          mul_le_mul_of_nonneg_right hf2 (by positivity)
      _ = max c 0 * (w705092.v728589 w700302 (π z) * (1 + w142498 (U.p (π z)))) / ‖h (π z)‖ ^ 2 := by
          field_simp
      _ ≤ max c 0 * (w240050 * (‖h (π z)‖ ^ 2 * (1 + w142498 (V.p (π z))))) / ‖h (π z)‖ ^ 2 := by
          gcongr
      _ = max c 0 * w240050 * (1 + w142498 (V.p (π z))) := by
          field_simp
  have hV' := hbound X' π e b hcov hch.1 hb f (hch.2.1 f hfhol) hbdd w594884
  have w275348 := (w727006.cover n X X' U π e hU.1 hcov).1
  have w050315 : ∀ {r : ℕ} (Y : Fin r → X → ℂ), (∀ i, U.w418478 (Y i)) →
      ContinuousOn (w705092.v728589 Y) U.Ω := fun Y hY => by
    have : ContinuousOn (fun x => ∑ i, ‖Y i x‖ ^ 2) U.Ω :=
      continuousOn_finsetSum _ fun i _ => ((w346977.2.2.2.2.2.1 (Y i) (hY i).1).norm).pow 2
    exact this
  have w640410 : ContinuousOn (B - B') U.Ω :=
    (((w050315 w700302 w712313).log fun x hx => (hA x hx).1.ne').sub ((w050315 w817237 w173605).log fun x hx => (hB x hx).1.ne')).congr
      fun x hx => by simp [(hA x hx).2, (hB x hx).2]
  obtain ⟨y, hy⟩ := w536982
  have hy' : y ∈ {x ∈ U.Ω | h' x ≠ 0} := w833412 ▸ hy
  have w692779 : U.Ω ⊆ closure V.Ω := by
    rw [w833412]; exact (w346977.2.2.2.2.2.2.1 hU.2.isPreconnected h' w319595.1 ⟨y, hy'.1, hy'.2⟩).1
  refine w578395 hcov.1 (F := fun z => ‖f z‖ ^ 2)
    ((((w727006.w793227 n X' (U.pull π) w275348).2.2.2.2.2.1 f hfhol).norm).pow 2)
    (continuousOn_const.mul (w640410.rexp)) hVU w692779 fun x hx A hA' => ?_
  have hxU := hVU hx
  obtain ⟨w767044, -, w800715⟩ := w412011 x hx
  have hs := hV' x hx A hA'
  have w671926 := (hA _ hxU).1
  have hB0 := (hB _ hxU).1
  have hP : 0 < 1 + w142498 (U.p x) := by linarith [w584610 (U.p x)]
  have hH : 0 < ‖h x‖ ^ 2 := pow_pos (norm_pos_iff.2 w767044) 2
  rw [w046466] at hs
  rw [w405181] at w800715
  rw [w354342 x hxU]
  set s := ∑ z ∈ A, ‖f z‖ ^ 2
  have w155199 : 0 ≤ C * b := mul_nonneg w819175 hb
  have h1 : s * w705092.v728589 w817237 x * (1 + w142498 (U.p x)) ≤ C * b * ((1 + w142498 (V.p x)) * ‖h x‖ ^ 2) := by
    have := mul_le_mul_of_nonneg_right hs hH.le
    field_simp at this
    nlinarith [this]
  have h2 : s * w705092.v728589 w817237 x * (1 + w142498 (U.p x)) ≤
      C * max w240050 0 * b * (w705092.v728589 w700302 x * (1 + w142498 (U.p x))) := by
    refine h1.trans ?_
    have : (1 + w142498 (V.p x)) * ‖h x‖ ^ 2 ≤ max w240050 0 * (w705092.v728589 w700302 x * (1 + w142498 (U.p x))) := by
      rw [mul_comm]; exact w800715.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
    calc C * b * ((1 + w142498 (V.p x)) * ‖h x‖ ^ 2) ≤ C * b * (max w240050 0 * (w705092.v728589 w700302 x * (1 + w142498 (U.p x)))) :=
          mul_le_mul_of_nonneg_left this w155199
      _ = _ := by ring
  rw [mul_div_assoc', le_div_iff₀ hB0]
  have h3 : s * w705092.v728589 w817237 x * (1 + w142498 (U.p x)) ≤
      C * max w240050 0 * b * w705092.v728589 w700302 x * (1 + w142498 (U.p x)) := h2.trans_eq (by ring)
  exact le_of_mul_le_mul_right h3 hP

end w439130.w705092.Order
