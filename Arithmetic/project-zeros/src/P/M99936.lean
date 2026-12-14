module

public import P.M91504
public import P.M69489
public import P.M02706
public import P.M37888
public import P.M77904
public import P.M44097
public import P.M45391
public import P.M01355
public import P.M39126
public import P.M63577
public import P.M33346
public import P.M26684

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace w920300.w541013
open w357961 w357961.w080701 w903466 v767560 w883580 w883580.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace w053634

private theorem w877117 {X : Type*} [MetricSpace X] [w903466 X] (x y : X) : w530770 x y = w530770 y x := by
  simp only [w530770, dist_comm]
  ring

private theorem w422310 {α : Type*} (A B : w131897 → α) :
    v780494 (fun ω => A ω ≠ B ω) = v780494 (fun ω => B ω ≠ A ω) := by
  congr 1
  funext ω
  exact propext ne_comm

private theorem w851901 {α : Type*} (A B C : w131897 → α) :
    v780494 (fun ω => A ω ≠ C ω) ≤ v780494 (fun ω => A ω ≠ B ω) + v780494 (fun ω => B ω ≠ C ω) := by
  unfold v780494
  calc w682678.real {ω | A ω ≠ C ω} ≤ w682678.real ({ω | A ω ≠ B ω} ∪ {ω | B ω ≠ C ω}) := by
        refine measureReal_mono ?_ (measure_ne_top _ _)
        intro ω hω
        by_contra h'
        simp only [Set.mem_union, Set.mem_setOf_eq, not_or, not_not] at h'
        exact hω (h'.1.trans h'.2)
    _ ≤ _ := measureReal_union_le _ _

private theorem w969850 (E : w541013 L) {ι : Type} [Fintype ι] (G : Matrix ι ι ℤ) (r : ℕ)
    {q q' : ι → ℕ} (X : ∀ i, w131897 → w778835 E.w.D (q i)) (X' : ∀ i, w131897 → w778835 E.w.D (q' i)) (i : ι) :
    v780494 (fun ω => E.w943211 G r X i ω ≠ E.w943211 G r X' i ω) ≤
      ∑ l, v780494 (fun ω => E.v163401 r (X l) ω ≠ E.v163401 r (X' l) ω) := by
  unfold v780494
  calc w682678.real {ω | E.w943211 G r X i ω ≠ E.w943211 G r X' i ω} ≤
        w682678.real (⋃ l ∈ (Finset.univ : Finset ι), {ω | E.v163401 r (X l) ω ≠ E.v163401 r (X' l) ω}) := by
        refine measureReal_mono ?_ (measure_ne_top _ _)
        intro ω hω
        simp only [Set.mem_iUnion, Set.mem_setOf_eq, Finset.mem_univ, exists_prop, true_and]
        by_contra h'
        push_neg at h'
        apply hω
        simp only [w541013.w943211]
        exact Finset.sum_congr rfl fun l _ => by rw [h' l]
    _ ≤ _ := measureReal_biUnion_finset_le _ _


theorem w957348 : ∀ κ k : ℕ, ∃ k' c : ℕ, ∀ E : w541013 L, E.v364617 c →
    ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (m r : ℕ) (a c : ι → w354910 L) (s : w354910 L) (G : Matrix ι ι ℤ)
      (q q' q'' : ι → ℕ) [∀ i, NeZero (q i)] [∀ i, NeZero (q' i)] [∀ i, NeZero (q'' i)]
      (X : ∀ i, w131897 → w778835 E.w.D (q i)) (W : ∀ i, w131897 → w778835 E.w.D (q' i)) (W' : ∀ i, w131897 → w778835 E.w.D (q'' i)),
      (Fintype.card ι : ℝ) ≤ E.Z ^ κ → (r : ℝ) ≤ E.Z ^ 3 → (∀ i j, G i j = 0 ∨ G i j = 1) → G.det = 1 →
      (∀ i, E.w323743 m (a i) (q i)) → (∀ i, E.w323743 m s (q i)) → (∀ i, E.w323743 m (c i) (q' i)) →
      (∀ i, E.w323743 m (c i) (q'' i)) → (∀ i τ j μ, a i τ j μ ≤ s τ j μ) →
      (∀ i, E.w328791 m r (E.Z ^ k')⁻¹ (a i)) → E.w328791 m r (E.Z ^ k')⁻¹ s → (∀ i, E.w328791 m r (E.Z ^ k')⁻¹ (c i)) →
      (∀ i, E.v886155 m r (q i)) → (∀ i, E.v886155 m r (q' i)) → (∀ i, E.v886155 m r (q'' i)) →
      E.w295295 X → E.w295295 W → E.w295295 W' →
      (∀ i, v780494 (fun ω => E.v163401 r (W i) ω ≠ E.w943211 G r X i ω) ≤ E.sc.τ / 16) →
      (∀ i, v780494 (fun ω => E.v163401 r (W' i) ω ≠ E.w943211 G r X i ω) ≤ E.sc.τ / 16) →
      w530770 (E.S.v040221 (E.w158919 a q X)) (E.S.v040221 (E.w158919 c q' W)) ≤
        w530770 (E.S.v040221 (E.w158919 (fun _ => s) q X)) (E.S.v040221 (E.w158919 c q'' W')) + (E.Z ^ k)⁻¹ := by
  intro κ k
  obtain ⟨cS, hS⟩ := w621177.v632250 (L := L)
  obtain ⟨cF, hF⟩ := w621177.w141112 (L := L)
  obtain ⟨w609179, w617340⟩ := w621177.w945056 (L := L) κ
  obtain ⟨w500368, w929975, hA⟩ := w621177.w303619 (L := L) κ (k + 4)
  obtain ⟨w008036, w965514⟩ := w621177.w533679 (L := L) κ (k + 4 + κ + 1)
  obtain ⟨w067778, hK⟩ := w621177.w483602 (L := L) κ (k + 4)
  obtain ⟨w551646, hSt⟩ := w621177.w193385 (L := L) κ (k + 4)
  obtain ⟨w122443, w908345, hT⟩ := w621177.transfer (L := L) κ (k + 4)
  obtain ⟨w456038, c1, hR1⟩ := w722392 (L := L) κ (k + 4 + κ + 1)
  obtain ⟨w475049, c2, w043364⟩ := w722392 (L := L) κ (k + 5 + κ + 1)
  obtain ⟨w303567, w915672, w870891⟩ := w722392 (L := L) κ (k + 4 + κ + 1)
  obtain ⟨cN, hN⟩ := w696611 (L := L) κ
  refine ⟨w500368 + w122443 + w456038 + w475049 + w303567, cS + cF + w609179 + w929975 + w008036 + w067778 + w551646 + w908345 + c1 + c2 + w915672 + cN, ?_⟩
  intro E hE ι _ _ m r a c s G q q' q'' _ _ _ X W W' hcard hr w358845 w413371 hFa hFs hFc w029350 hle w533920 hRs w797648
    w641307 w909742 w469425 hX hW hW' w894875 w224209
  have w081952 : (1 : ℝ) ≤ E.Z := le_trans (by norm_num) E.w472339
  have w019127 : (0 : ℝ) < E.Z := lt_of_lt_of_le one_pos w081952
  have hτ : 0 < E.sc.τ := E.sc.w282656
  rcases isEmpty_or_nonempty ι with hι | ⟨⟨i₀⟩⟩
  · have e1 : E.w158919 a q X = E.w158919 (fun _ => s) q X := by
      unfold w541013.w158919
      congr 1
      funext i
      exact isEmptyElim i
    have e2 : E.w158919 c q' W = E.w158919 c q'' W' := by
      unfold w541013.w158919
      congr 1
      funext i
      exact isEmptyElim i
    rw [e1, e2]
    have : (0 : ℝ) < (E.Z ^ k)⁻¹ := by positivity
    linarith
  have w695223 : E.v364617 cS := hE.mono (by omega)
  have hEF : E.v364617 cF := hE.mono (by omega)
  have w231113 : E.v364617 w609179 := hE.mono (by omega)
  have w129952 : E.v364617 w929975 := hE.mono (by omega)
  have w409942 : E.v364617 w008036 := hE.mono (by omega)
  have w152082 : E.v364617 w067778 := hE.mono (by omega)
  have w687294 : E.v364617 w551646 := hE.mono (by omega)
  have w460386 : E.v364617 w908345 := hE.mono (by omega)
  have w400209 : E.v364617 c1 := hE.mono (by omega)
  have w238992 : E.v364617 c2 := hE.mono (by omega)
  have w303042 : E.v364617 w915672 := hE.mono (by omega)
  have w530810 : E.v364617 cN := hE.mono (by omega)
  have w293067 : ∀ {b : w354910 L} (j : ℕ), j ≤ w500368 + w122443 + w456038 + w475049 + w303567 →
      E.w328791 m r (E.Z ^ (w500368 + w122443 + w456038 + w475049 + w303567))⁻¹ b → E.w328791 m r (E.Z ^ j)⁻¹ b := fun j hj h =>
    w328791.mono le_rfl le_rfl (inv_anti₀ (pow_pos w019127 _) (pow_le_pow_right₀ w081952 hj)) h
  have w462571 : ∀ j : ℕ, E.Z ^ (κ + 1) * (E.Z ^ (j + κ + 1))⁻¹ = (E.Z ^ j)⁻¹ := by
    intro j
    rw [show j + κ + 1 = (κ + 1) + j by ring, pow_add E.Z (κ + 1) j, mul_inv, ← mul_assoc,
      mul_inv_cancel₀ (pow_ne_zero _ w019127.ne'), one_mul]
  have w677183 : (m : ℝ) ≤ E.Z := (hFa i₀).2.2.1
  obtain ⟨hS2, w578794, hST, w469865, w999239, -, h32, w791868, w558977, w771970, w578864⟩ := hS E w695223 m r w677183 hr
  obtain ⟨w136728, D, H, w393951, w131405, hD, w355733, w795290, w345029, w418712⟩ :=
    w617340 E w231113 r q q' X W hcard hr (fun i => (w641307 i).2.1) hX hW
  have w429788 : ∀ i, E.w323743 m (a i) (w621177.w973883 E 2) := fun i => hF E hEF m r (q i) _ (a i) (hFa i) hS2 w558977
  have w397501 : ∀ i, E.w323743 m s (w621177.w973883 E 3) := fun i => hF E hEF m r (q i) _ s (hFs i) w578794 w771970
  have w922410 : ∀ i, E.w323743 m (c i) E.top := fun i => hF E hEF m r (q' i) _ (c i) (hFc i) hST le_rfl
  obtain ⟨w244651, w041106, -, -⟩ := w621177.w294577 E G r w136728 D H w578864 (fun _ => w999239) w413371 w345029
  have w858299 : w225675 (E.S.v040221 (E.w158919 c q' W)) ≤ E.Z ^ (κ + 1) := by
    rw [w920300.w379801.w704844.w659298 (S := E.S)]
    exact hN E w530810 m c q' W hcard hFc (w928864.w613329 hW)
  have w755849 : w225675 (E.S.v040221 (E.w158919 (fun _ => s) q X)) ≤ E.Z ^ (κ + 1) := by
    rw [w920300.w379801.w704844.w659298 (S := E.S)]
    exact hN E w530810 m (fun _ => s) q X hcard hFs (w928864.w613329 hX)
  have hnα : w225675 (E.S.v040221 (E.w158919 a (fun _ => w621177.w973883 E 2) (fun i => w621177.w042137 (w136728 i) (D i)) ⊞₂
      E.w158919 (fun _ => s) (fun _ => w621177.w973883 E 3) D)) ≤ 2 * E.Z ^ (κ + 1) := by
    rw [w920300.w379801.w704844.w659298 (S := E.S)]
    refine (w920300.w379801.w704844.w156876 (h := E.w.tov166225) _ _).trans ?_
    have h1 := hN E w530810 m a (fun _ => w621177.w973883 E 2) (fun i => w621177.w042137 (w136728 i) (D i)) hcard w429788 w244651
    have h2 := hN E w530810 m (fun _ => s) (fun _ => w621177.w973883 E 3) D hcard w397501 (w928864.w613329 hD)
    linarith
  have w413504 : ∀ i, v780494 (fun ω => E.v163401 r (X i) ω ≠ E.v163401 r (w136728 i) ω) ≤ E.sc.τ / (32 * E.Z ^ κ) := fun i => by
    rw [w422310]
    exact w131405 i
  have w180398 : (1 : ℝ) ≤ E.Z ^ κ := one_le_pow₀ w081952
  have hsum : ∀ i, v780494 (fun ω => E.w943211 G r X i ω ≠ E.w943211 G r w136728 i ω) ≤ E.sc.τ / 32 := fun i => by
    refine (w969850 E G r X w136728 i).trans ?_
    calc ∑ l, v780494 (fun ω => E.v163401 r (X l) ω ≠ E.v163401 r (w136728 l) ω) ≤ ∑ _l : ι, E.sc.τ / (32 * E.Z ^ κ) :=
          Finset.sum_le_sum fun l _ => w413504 l
      _ = (Fintype.card ι : ℝ) * (E.sc.τ / (32 * E.Z ^ κ)) := by
          rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ]
      _ ≤ E.Z ^ κ * (E.sc.τ / (32 * E.Z ^ κ)) :=
          mul_le_mul_of_nonneg_right hcard (div_nonneg hτ.le (by positivity))
      _ = E.sc.τ / 32 := by field_simp
  have w423341 : E.sc.τ / (32 * E.Z ^ κ) ≤ E.sc.τ / 8 :=
    div_le_div_of_nonneg_left hτ.le (by norm_num) (by nlinarith)
  have d0 := hR1 E w400209 m r a q (fun _ => w621177.w973883 E 2) X w136728 hcard hFa w429788 (fun i => w293067 w456038 (by omega) (w533920 i))
    w641307 (fun _ => hS2) hX w393951 (fun i => (w413504 i).trans w423341)
  have w648101 : w530770 (E.S.v040221 (E.w158919 a q X)) (E.S.v040221 (E.w158919 c q' W)) ≤
      w530770 (E.S.v040221 (E.w158919 a (fun _ => w621177.w973883 E 2) w136728)) (E.S.v040221 (E.w158919 c q' W)) + (E.Z ^ (k + 4))⁻¹ := by
    have h := w366186 (E.S.v040221 (E.w158919 c q' W)) (E.S.v040221 (E.w158919 a q X))
      (E.S.v040221 (E.w158919 a (fun _ => w621177.w973883 E 2) w136728))
    rw [w877117 (E.S.v040221 (E.w158919 c q' W)), w877117 (E.S.v040221 (E.w158919 c q' W))] at h
    have hb : w225675 (E.S.v040221 (E.w158919 c q' W)) * dist (E.S.v040221 (E.w158919 a q X))
        (E.S.v040221 (E.w158919 a (fun _ => w621177.w973883 E 2) w136728)) ≤ (E.Z ^ (k + 4))⁻¹ := by
      rw [← w462571 (k + 4)]
      exact mul_le_mul w858299 d0 dist_nonneg (by positivity)
    linarith [(abs_le.mp h).2]
  have w774279 := hA E w129952 m r a c s (fun _ => w621177.w973883 E 2) q' (fun _ => w621177.w973883 E 3) w136728 W D hcard hr w429788
    hFc w397501 (w293067 w500368 (by omega) hRs) (fun i => w293067 w500368 (by omega) (w797648 i)) (fun _ => w578794) w909742 w393951 hW hD w355733 w418712
  have d2 := w965514 E w409942 m a s (fun _ => w621177.w973883 E 2) (fun _ => w621177.w973883 E 3) w136728 D hcard w429788 w397501 hle
    (fun _ => h32) w355733
  have w932084 : w530770 (E.S.v040221 (E.w158919 a (fun _ => w621177.w973883 E 2) w136728 ⊞₂
        E.w158919 (fun _ => s) (fun _ => w621177.w973883 E 3) D)) (E.S.v040221 (E.w158919 c q' W)) ≤
      w530770 (E.S.v040221 (E.w158919 a (fun _ => w621177.w973883 E 2) (fun i => w621177.w042137 (w136728 i) (D i)) ⊞₂
        E.w158919 (fun _ => s) (fun _ => w621177.w973883 E 3) D)) (E.S.v040221 (E.w158919 c q' W)) + (E.Z ^ (k + 4))⁻¹ := by
    have h := w366186 (E.S.v040221 (E.w158919 c q' W))
      (E.S.v040221 (E.w158919 a (fun _ => w621177.w973883 E 2) w136728 ⊞₂ E.w158919 (fun _ => s) (fun _ => w621177.w973883 E 3) D))
      (E.S.v040221 (E.w158919 a (fun _ => w621177.w973883 E 2) (fun i => w621177.w042137 (w136728 i) (D i)) ⊞₂
        E.w158919 (fun _ => s) (fun _ => w621177.w973883 E 3) D))
    rw [w877117 (E.S.v040221 (E.w158919 c q' W)), w877117 (E.S.v040221 (E.w158919 c q' W))] at h
    have hb : w225675 (E.S.v040221 (E.w158919 c q' W)) * dist
        (E.S.v040221 (E.w158919 a (fun _ => w621177.w973883 E 2) w136728 ⊞₂ E.w158919 (fun _ => s) (fun _ => w621177.w973883 E 3) D))
        (E.S.v040221 (E.w158919 a (fun _ => w621177.w973883 E 2) (fun i => w621177.w042137 (w136728 i) (D i)) ⊞₂
          E.w158919 (fun _ => s) (fun _ => w621177.w973883 E 3) D)) ≤ (E.Z ^ (k + 4))⁻¹ := by
      rw [← w462571 (k + 4), dist_comm]
      exact mul_le_mul w858299 d2 dist_nonneg (by positivity)
    linarith [(abs_le.mp h).2]
  have w027496 : ∀ i, v780494 (fun ω => E.v163401 r (W i) ω ≠ E.v163401 r ((w621177.w453209 E G (w621177.w073079 E G r D H) (fun l => w621177.w042137 (w136728 l) (D l))) i) ω) ≤ E.sc.τ / 8 := fun i => by
    rw [w621177.w969508 E G r w136728 D H w578864 (fun _ => w469865) (fun _ => w999239) i]
    have h := w851901 (E.v163401 r (W i)) (E.w943211 G r X i) (E.w943211 G r w136728 i)
    linarith [w894875 i, hsum i]
  have d3 := w043364 E w238992 m r c q' (fun _ => E.top) W (w621177.w453209 E G (w621177.w073079 E G r D H) (fun l => w621177.w042137 (w136728 l) (D l))) hcard hFc w922410 (fun i => w293067 w475049 (by omega) (w797648 i))
    w909742 (fun _ => hST) hW w041106 w027496
  have w662666 : w530770 (E.S.v040221 (E.w158919 a (fun _ => w621177.w973883 E 2) (fun i => w621177.w042137 (w136728 i) (D i)) ⊞₂ E.w158919 (fun _ => s) (fun _ => w621177.w973883 E 3) D)) (E.S.v040221 (E.w158919 c q' W)) ≤ w530770 (E.S.v040221 (E.w158919 a (fun _ => w621177.w973883 E 2) (fun i => w621177.w042137 (w136728 i) (D i)) ⊞₂ E.w158919 (fun _ => s) (fun _ => w621177.w973883 E 3) D)) (E.S.v040221 (E.w158919 c (fun _ => E.top) (w621177.w453209 E G (w621177.w073079 E G r D H) (fun l => w621177.w042137 (w136728 l) (D l))))) + (E.Z ^ (k + 4))⁻¹ := by
    have h := w366186 (E.S.v040221 (E.w158919 a (fun _ => w621177.w973883 E 2) (fun i => w621177.w042137 (w136728 i) (D i)) ⊞₂ E.w158919 (fun _ => s) (fun _ => w621177.w973883 E 3) D)) (E.S.v040221 (E.w158919 c q' W)) (E.S.v040221 (E.w158919 c (fun _ => E.top) (w621177.w453209 E G (w621177.w073079 E G r D H) (fun l => w621177.w042137 (w136728 l) (D l)))))
    have hb : w225675 (E.S.v040221 (E.w158919 a (fun _ => w621177.w973883 E 2) (fun i => w621177.w042137 (w136728 i) (D i)) ⊞₂ E.w158919 (fun _ => s) (fun _ => w621177.w973883 E 3) D)) * dist (E.S.v040221 (E.w158919 c q' W)) (E.S.v040221 (E.w158919 c (fun _ => E.top) (w621177.w453209 E G (w621177.w073079 E G r D H) (fun l => w621177.w042137 (w136728 l) (D l))))) ≤ (E.Z ^ (k + 4))⁻¹ := by
      have h5 : E.Z ^ (κ + 1) * (E.Z ^ (k + 5 + κ + 1))⁻¹ = (E.Z ^ (k + 5))⁻¹ := w462571 (k + 5)
      have w666177 : 2 * (E.Z ^ (k + 5))⁻¹ ≤ (E.Z ^ (k + 4))⁻¹ := by
        rw [pow_succ, mul_inv]
        have : 0 < (E.Z ^ (k + 4))⁻¹ := by positivity
        have : 2 * E.Z⁻¹ ≤ 1 := by
          rw [← div_eq_mul_inv, div_le_one w019127]
          linarith [E.w472339]
        nlinarith
      calc _ ≤ (2 * E.Z ^ (κ + 1)) * (E.Z ^ (k + 5 + κ + 1))⁻¹ :=
            mul_le_mul hnα d3 dist_nonneg (by positivity)
        _ = 2 * (E.Z ^ (k + 5))⁻¹ := by rw [mul_assoc, h5]
        _ ≤ _ := w666177
    linarith [(abs_le.mp h).2]
  have w291834 := hK E w152082 m r a c s G (fun _ => w621177.w973883 E 2) (fun _ => w621177.w973883 E 3) w136728 D H hcard hr w358845
    w413371 w429788 w397501 w922410 (fun _ => w469865) (fun _ => w999239) (fun _ => h32) (fun _ => w791868) w345029
  have w046733 := hSt E w687294 m r a c s G (fun _ => w621177.w973883 E 2) (fun _ => w621177.w973883 E 3) w136728 D H hcard hr w358845
    w413371 w429788 w397501 w922410 (fun _ => w469865) (fun _ => w999239) (fun _ => h32) (fun _ => w791868) w345029
  have w176746 := hT E w460386 m r c s G q q' (fun _ => w621177.w973883 E 3) X W D H hcard hr w358845 w413371 hFs w397501 hFc w922410
    (w293067 w122443 (by omega) hRs) (fun i => w293067 w122443 (by omega) (w797648 i)) w641307 w909742 (fun _ => w578794) (fun _ => w999239) hX hW w795290 w894875
  have w536748 : ∀ i, v780494 (fun ω => E.v163401 r (W i) ω ≠ E.v163401 r (W' i) ω) ≤ E.sc.τ / 8 := fun i => by
    have h := w851901 (E.v163401 r (W i)) (E.w943211 G r X i) (E.v163401 r (W' i))
    rw [w422310 (E.w943211 G r X i)] at h
    linarith [w894875 i, w224209 i]
  have w933416 := w870891 E w303042 m r c q' q'' W W' hcard hFc w029350 (fun i => w293067 w303567 (by omega) (w797648 i)) w909742 w469425 hW hW'
    w536748
  have w247500 : w530770 (E.S.v040221 (E.w158919 (fun _ => s) q X)) (E.S.v040221 (E.w158919 c q' W)) ≤ w530770 (E.S.v040221 (E.w158919 (fun _ => s) q X)) (E.S.v040221 (E.w158919 c q'' W')) + (E.Z ^ (k + 4))⁻¹ := by
    have h := w366186 (E.S.v040221 (E.w158919 (fun _ => s) q X)) (E.S.v040221 (E.w158919 c q' W)) (E.S.v040221 (E.w158919 c q'' W'))
    have hb : w225675 (E.S.v040221 (E.w158919 (fun _ => s) q X)) * dist (E.S.v040221 (E.w158919 c q' W)) (E.S.v040221 (E.w158919 c q'' W')) ≤ (E.Z ^ (k + 4))⁻¹ := by
      rw [← w462571 (k + 4)]
      exact mul_le_mul w755849 w933416 dist_nonneg (by positivity)
    linarith [(abs_le.mp h).2]
  have w376869 : 8 * (E.Z ^ (k + 4))⁻¹ ≤ (E.Z ^ k)⁻¹ := by
    have w532320 : 0 < (E.Z ^ k)⁻¹ := by positivity
    have w626904 : (8 : ℝ) ≤ E.Z ^ 4 :=
      le_trans (by norm_num) (le_trans E.w472339 (by simpa using pow_le_pow_right₀ w081952 (show 1 ≤ 4 by norm_num)))
    have h4 : (E.Z ^ 4)⁻¹ ≤ (8 : ℝ)⁻¹ := inv_anti₀ (by norm_num) w626904
    rw [pow_add, mul_inv]
    nlinarith
  linarith [w648101, w774279, w932084, w662666, w291834, w046733, w176746, w247500]

end w053634

end w920300.w541013

end
