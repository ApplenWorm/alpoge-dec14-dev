module
public import P.M58192
public import P.M26608

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace w920300.w541013
open w357961 w357961.w080701 w903466 v767560 w883580 w883580.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace w621177

theorem transfer : ∀ κ k : ℕ, ∃ k' c : ℕ, ∀ E : w541013 L, E.v364617 c →
    ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (m r : ℕ) (c : ι → w354910 L) (s : w354910 L) (G : Matrix ι ι ℤ)
      (q q' w989692 : ι → ℕ) [∀ i, NeZero (q i)] [∀ i, NeZero (q' i)] [∀ i, NeZero (w989692 i)]
      (X : ∀ i, w131897 → w778835 E.w.D (q i)) (W : ∀ i, w131897 → w778835 E.w.D (q' i)) (D : ∀ i, w131897 → w778835 E.w.D (w989692 i))
      (H : ι → w131897 → w778835 E.w.D (E.w430760 r)),
      (Fintype.card ι : ℝ) ≤ E.Z ^ κ → (r : ℝ) ≤ E.Z ^ 3 → (∀ i j, G i j = 0 ∨ G i j = 1) → G.det = 1 →
      (∀ i, E.w323743 m s (q i)) → (∀ i, E.w323743 m s (w989692 i)) → (∀ i, E.w323743 m (c i) (q' i)) →
      (∀ i, E.w323743 m (c i) E.top) → E.w328791 m r (E.Z ^ k')⁻¹ s → (∀ i, E.w328791 m r (E.Z ^ k')⁻¹ (c i)) →
      (∀ i, E.v886155 m r (q i)) → (∀ i, E.v886155 m r (q' i)) → (∀ i, E.v886155 m r (w989692 i)) → (∀ i, E.P ^ r ∣ w989692 i) →
      E.w295295 X → E.w295295 W → w369767 (fun ω => ((fun i => D i ω), (fun i => H i ω))) →
      (∀ i, v780494 (fun ω => E.v163401 r (W i) ω ≠ E.w943211 G r X i ω) ≤ E.sc.τ / 16) →
      w530770 (E.S.v040221 (E.w158919 (fun _ => s) w989692 D)) (E.S.v040221 (E.w158919 c (fun _ => E.top) (w073079 E G r D H))) ≤
        w530770 (E.S.v040221 (E.w158919 (fun _ => s) q X)) (E.S.v040221 (E.w158919 c q' W)) + (E.Z ^ k)⁻¹ := by
  intro κ k
  obtain ⟨k', c₁, w253493⟩ := w722392 (L := L) κ (k + κ + 2)
  obtain ⟨c₂, w093715⟩ := w857564.w719132 (L := L) κ
  obtain ⟨c₃, hN⟩ := w857564.w605811 (L := L) κ
  obtain ⟨c₄, w769049⟩ := w857564.w023475 (L := L)
  refine ⟨k', max c₁ (max c₂ (max c₃ c₄)), ?_⟩
  intro E hE ι _ _ m r c s G q q' w989692 _ _ _ X W D H hcard hr w358845 w557112 hFs w319182 hFc w578733 hRs w797648 w641307 w909742 w197596
    w157548 hX hW w795290 hres
  have w371426 : E.v364617 c₁ := hE.mono (le_max_left _ _)
  have w463963 : E.v364617 c₂ := hE.mono (le_trans (le_max_left _ _) (le_max_right _ _))
  have w530396 : E.v364617 c₃ := hE.mono (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_right _ _))
  have w486294 : E.v364617 c₄ := hE.mono (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_right _ _))
  have w512847 : (100 : ℝ) ≤ E.Z := E.w472339
  have w019127 : (0 : ℝ) < E.Z := by linarith
  have w578864 : r ≤ ⌈E.Z ^ 5⌉₊ := by
    have h3 : E.Z ^ 3 ≤ E.Z ^ 5 := pow_le_pow_right₀ (by linarith) (by norm_num)
    exact_mod_cast (le_trans hr h3).trans (Nat.le_ceil _)
  obtain ⟨w063846, w384056, w534174, w763468⟩ := w093715 E w463963 r q w989692 X D H hcard hr (fun i => (w641307 i).2.1) w157548 hX w795290
  rw [w769049 E w486294 m r G s c w989692 D w063846 H w384056 w319182 w578733 w557112 w578864 w157548 w795290 w534174]
  have w941663 : E.w295295 w063846 := w357961.w080701.w369767.v206528 w534174
  have w451196 : E.w295295 (w073079 E G r w063846 w384056) := w857564.w249209 E G r w063846 w384056 w578864 w157548 w557112 w534174
  have w169478 : (1 : ℝ) ≤ E.Z ^ κ := one_le_pow₀ (by linarith)
  have h1 : dist (E.S.v040221 (E.w158919 (fun _ => s) q X)) (E.S.v040221 (E.w158919 (fun _ => s) w989692 w063846)) ≤
      (E.Z ^ (k + κ + 2))⁻¹ := by
    refine w253493 E w371426 m r (fun _ => s) q w989692 X w063846 hcard hFs w319182 (fun _ => hRs) w641307 w197596 hX w941663 ?_
    intro i
    have hp := w763468 i
    have hτ : 0 ≤ E.sc.τ := by
      by_contra w444464
      have hneg := lt_of_not_ge w444464
      have : E.sc.τ / (32 * E.Z ^ κ) < 0 := div_neg_of_neg_of_pos hneg (by positivity)
      linarith [w357961.w080701.w063112.w814336 (fun ω => E.v163401 r (w063846 i) ω ≠ E.v163401 r (X i) ω)]
    calc v780494 (fun o => E.v163401 r (X i) o ≠ E.v163401 r (w063846 i) o)
        = v780494 (fun ω => E.v163401 r (w063846 i) ω ≠ E.v163401 r (X i) ω) := w357961.w080701.w063112.w262259 (fun ω => ne_comm)
      _ ≤ E.sc.τ / (32 * E.Z ^ κ) := hp
      _ ≤ E.sc.τ / 8 := div_le_div_of_nonneg_left hτ (by norm_num) (by nlinarith)
  have h2 : dist (E.S.v040221 (E.w158919 c q' W)) (E.S.v040221 (E.w158919 c (fun _ => E.top) (w073079 E G r w063846 w384056))) ≤
      (E.Z ^ (k + κ + 2))⁻¹ := by
    refine w253493 E w371426 m r c q' (fun _ => E.top) W (w073079 E G r w063846 w384056) hcard hFc w578733 w797648 w909742
      (fun i => w857564.w602048 E (w197596 i)) hW w451196 ?_
    intro i
    rw [w857564.w196345 E G r w063846 w384056 w578864 w157548 i]
    exact w857564.w892171 E κ G r X W w063846 hcard hres w763468 i
  have hn1 : w225675 (E.S.v040221 (E.w158919 (fun _ => s) q X)) ≤ E.Z ^ (κ + 1) := hN E w530396 m (fun _ => s) q X hcard hFs hX
  have hn2 : w225675 (E.S.v040221 (E.w158919 c (fun _ => E.top) (w073079 E G r w063846 w384056))) ≤ E.Z ^ (κ + 1) :=
    hN E w530396 m c (fun _ => E.top) (w073079 E G r w063846 w384056) hcard w578733 w451196
  have w495259 := w857564.w225979 (E.S.v040221 (E.w158919 (fun _ => s) w989692 w063846))
    (E.S.v040221 (E.w158919 (fun _ => s) q X)) (E.S.v040221 (E.w158919 c (fun _ => E.top) (w073079 E G r w063846 w384056)))
    (E.S.v040221 (E.w158919 c q' W))
  rw [dist_comm] at h1
  rw [dist_comm] at h2
  have w110546 := dist_nonneg (x := E.S.v040221 (E.w158919 (fun _ => s) w989692 w063846)) (y := E.S.v040221 (E.w158919 (fun _ => s) q X))
  have w469865 := dist_nonneg (x := E.S.v040221 (E.w158919 c (fun _ => E.top) (w073079 E G r w063846 w384056)))
    (y := E.S.v040221 (E.w158919 c q' W))
  have w132843 : 0 ≤ w225675 (E.S.v040221 (E.w158919 (fun _ => s) q X)) := dist_nonneg
  have w353706 : 0 ≤ w225675 (E.S.v040221 (E.w158919 c (fun _ => E.top) (w073079 E G r w063846 w384056))) := dist_nonneg
  have w036682 : (E.Z ^ (k + κ + 2))⁻¹ * E.Z ^ (κ + 1) * 2 ≤ (E.Z ^ k)⁻¹ := by
    have w462571 : E.Z ^ (k + κ + 2) = E.Z ^ k * E.Z ^ (κ + 1) * E.Z := by ring
    rw [w462571]
    have w532320 : 0 < E.Z ^ k := pow_pos w019127 _
    have w336326 : 0 < E.Z ^ (κ + 1) := pow_pos w019127 _
    field_simp
    nlinarith
  have e1 := mul_le_mul h1 hn2 w353706 (by positivity)
  have e2 := mul_le_mul hn1 h2 w469865 (by positivity)
  nlinarith [w495259, e1, e2, w036682]

end w621177

end w920300.w541013

end
