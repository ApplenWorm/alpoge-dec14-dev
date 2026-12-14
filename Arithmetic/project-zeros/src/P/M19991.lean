module

public import P.M91504
public import P.M09036
public import P.M22297
public import P.M82776
public import P.M26968
public import P.M15876

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace w920300.w541013
open w357961 w357961.w080701 w903466 v767560 w883580 w883580.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem w775305 (hH : v690086.w416668 L) : ∀ κ k : ℕ, ∃ c : ℕ, ∀ E : w541013 L, E.v364617 c →
    ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (m : ℕ) (f f' : w263970 L) (q : ι → ℕ) [∀ i, NeZero (q i)]
      (X : ∀ i, w131897 → w778835 E.w.D (q i)), (Fintype.card ι : ℝ) ≤ E.Z ^ κ → 1 ≤ m → (m : ℝ) ≤ E.Z → m ≤ E.sc.n →
      (∀ τ j, f τ j ≤ m) → (∀ τ j, f' τ j ≤ m) → E.w431501 f f' →
      ((E.v333875 f + E.v333875 f' : ℕ) : ℝ) ≤ E.Z ^ 3 → (∀ i, w668408 E.w E.sc m (q i)) →
      (∀ i, E.v886155 m (E.v333875 f + E.v333875 f') (q i)) → E.w295295 X →
      w530770 (E.S.v040221 (E.w158919 (fun _ => E.v500975 f) q X)) (E.S.v040221 (E.w158919 (fun _ => E.v500975 f') q X)) ≤
        (E.Z ^ k)⁻¹ := by
  intro κ k
  obtain ⟨w593578, hP⟩ := w983074.w550373 hH (κ + 4) (k + κ + 11)
  obtain ⟨w930378, hD⟩ := w983074.w815037 hH κ (k + κ + 11)
  obtain ⟨w430135, hQ⟩ := w983074.w481670 (L := L)
  obtain ⟨w929975, w057948⟩ := w983074.w644046 (L := L)
  refine ⟨max (max w593578 w930378) (max w430135 w929975), fun E hE => ?_⟩
  have w203611 : E.v364617 w593578 := v364617.mono (le_trans (le_max_left w593578 w930378) (le_max_left _ _)) hE
  have w193190 : E.v364617 w930378 := v364617.mono (le_trans (le_max_right w593578 w930378) (le_max_left _ _)) hE
  have w089491 : E.v364617 w430135 := v364617.mono (le_trans (le_max_left w430135 w929975) (le_max_right _ _)) hE
  have w129952 : E.v364617 w929975 := v364617.mono (le_trans (le_max_right w430135 w929975) (le_max_right _ _)) hE
  intro ι _ _ m f f' q _ X hcard hm1 w677183 hmn hf hf' w146135 w347094 w223311 w930558 hX
  obtain ⟨F, hF, w826622⟩ := w983074.v480167 E m f hf
  obtain ⟨F', hF', w587228⟩ := w983074.v480167 E m f' hf'
  have w978939 : w983074.w192698 E m (E.v333875 f) (E.v333875 f') F F' :=
    ⟨hm1, w677183, hmn, w347094, hF, hF', w983074.w544636 E (fun τ j hj => (w826622 τ j hj).symm)
      (fun τ j hj => (w587228 τ j hj).symm) w146135⟩
  obtain ⟨e, hs1, w344415, w122819⟩ := hQ E w089491 m (E.v333875 f + E.v333875 f') hm1 w677183 hmn (by exact_mod_cast w347094)
  haveI : NeZero (E.P ^ e) := ⟨pow_ne_zero _ (Nat.pos_iff_ne_zero.mp (lt_of_lt_of_le (by norm_num) E.w982104))⟩
  have hA1 := w057948 E w129952 m _ _ hm1 w677183 hmn (by exact_mod_cast w347094) hs1
  have hA2 := w057948 E w129952 m _ _ hm1 w677183 hmn (by exact_mod_cast w347094) w344415
  have hp : E.w039934 F F' (fun _ => (E.v333875 f, E.v333875 f')) q X =
      w530770 (E.S.v040221 (E.w158919 (fun _ => E.v500975 f) q X)) (E.S.v040221 (E.w158919 (fun _ => E.v500975 f') q X)) := by
    show w530770 (E.S.v040221 (E.w158919 (fun _ => E.v500975 (F (E.v333875 f))) q X))
      (E.S.v040221 (E.w158919 (fun _ => E.v500975 (F' (E.v333875 f'))) q X)) = _
    rw [w983074.w987675 E w826622, w983074.w987675 E w587228]
  rw [← hp]
  have w158248 : w983074.w262670 E m (E.v333875 f) (E.v333875 f') (fun _ : ι => (E.v333875 f, E.v333875 f')) q :=
    ⟨fun _ => ⟨le_rfl, le_rfl⟩, w930558, w223311⟩
  have hPQ : w983074.w262670 E m (E.v333875 f) (E.v333875 f') (fun _ : ι => (E.v333875 f, E.v333875 f'))
      (fun _ => E.P ^ e) := ⟨fun _ => ⟨le_rfl, le_rfl⟩, fun _ => hs1, fun _ => hA1⟩
  obtain ⟨X', hX', h1⟩ := hD E w193190 m _ _ F F' _ q (fun _ => E.P ^ e) X hcard w978939 w158248 hPQ hX
  have w512847 : (100 : ℝ) ≤ E.Z := E.w472339
  have hu : 1 ≤ E.Z ^ κ := one_le_pow₀ (by linarith)
  have hw : 1 ≤ E.Z ^ 3 := one_le_pow₀ (by linarith)
  have w030696 : (E.v333875 f : ℝ) + E.v333875 f' ≤ E.Z ^ 3 := by exact_mod_cast w347094
  have w055743 : (0 : ℝ) ≤ E.v333875 f := Nat.cast_nonneg _
  have hc0 : (0 : ℝ) ≤ E.v333875 f' := Nat.cast_nonneg _
  have hK : ((Fintype.card ι + E.v333875 f' + 1 : ℕ) : ℝ) ≤ E.Z ^ (κ + 4) := by
    have huw : E.Z ^ κ * E.Z ^ 3 * 100 ≤ E.Z ^ (κ + 4) := by
      rw [pow_add, show E.Z ^ 4 = E.Z ^ 3 * E.Z by ring]
      nlinarith [mul_nonneg (mul_nonneg (by linarith : (0:ℝ) ≤ E.Z ^ κ) (by linarith : (0:ℝ) ≤ E.Z ^ 3))
        (sub_nonneg.mpr w512847)]
    have w860464 : E.Z ^ κ ≤ E.Z ^ κ * E.Z ^ 3 := le_mul_of_one_le_right (by linarith) hw
    have h2' : E.Z ^ 3 ≤ E.Z ^ κ * E.Z ^ 3 := le_mul_of_one_le_left (by linarith) hu
    have w977972 : 1 ≤ E.Z ^ κ * E.Z ^ 3 := one_le_mul_of_one_le_of_one_le hu hw
    push_cast
    linarith
  have h2 := hP E w203611 m _ _ F F' (Fintype.card ι) (E.P ^ e) w978939 ⟨e, rfl⟩ hs1 w344415 w122819 hA1 hA2 hK X' rfl hX'
  have w522544 : 0 ≤ (E.Z ^ (k + κ + 11))⁻¹ := inv_nonneg.mpr (pow_nonneg (by linarith) _)
  have t1 : ((E.v333875 f : ℝ) + 1) * ((E.v333875 f' : ℝ) + 1) ^ 2 ≤ (2 * E.Z ^ 3) * (2 * E.Z ^ 3) ^ 2 := by
    gcongr <;> linarith
  have t2 : (Fintype.card ι : ℝ) * (((E.v333875 f : ℝ) + 1) * ((E.v333875 f' : ℝ) + 1) ^ 2) ≤
      E.Z ^ κ * ((2 * E.Z ^ 3) * (2 * E.Z ^ 3) ^ 2) := mul_le_mul hcard t1 (by positivity) (by positivity)
  have w823203 : 12 * ((Fintype.card ι : ℝ) * (((E.v333875 f : ℝ) + 1) * ((E.v333875 f' : ℝ) + 1) ^ 2)) + 1 ≤
      E.Z ^ (κ + 11) := by
    have w089285 : E.Z ^ κ * ((2 * E.Z ^ 3) * (2 * E.Z ^ 3) ^ 2) = 8 * E.Z ^ (κ + 9) := by ring
    have w341140 : E.Z ^ (κ + 11) = E.Z ^ (κ + 9) * E.Z ^ 2 := by ring
    have w004267 : 1 ≤ E.Z ^ (κ + 9) := one_le_pow₀ (by linarith)
    have hZ2 : (10000 : ℝ) ≤ E.Z ^ 2 := by nlinarith
    rw [w341140]
    nlinarith
  have hfin : E.Z ^ (κ + 11) * (E.Z ^ (k + κ + 11))⁻¹ = (E.Z ^ k)⁻¹ := by
    have w019127 : E.Z ≠ 0 := by linarith
    rw [show k + κ + 11 = (κ + 11) + k by ring, pow_add E.Z (κ + 11) k, mul_inv, ← mul_assoc,
      mul_inv_cancel₀ (pow_ne_zero _ w019127), one_mul]
  calc E.w039934 F F' (fun _ => (E.v333875 f, E.v333875 f')) q X
      ≤ E.w039934 F F' (fun _ => (E.v333875 f, E.v333875 f')) (fun _ => E.P ^ e) X' + (E.Z ^ (k + κ + 11))⁻¹ := h1
    _ ≤ 4 * (Fintype.card ι : ℝ) * ((E.v333875 f : ℝ) + 1) * ((E.v333875 f' : ℝ) + 1) ^ 2 *
          (3 * (E.Z ^ (k + κ + 11))⁻¹) + (E.Z ^ (k + κ + 11))⁻¹ := by linarith [h2]
    _ = (12 * ((Fintype.card ι : ℝ) * (((E.v333875 f : ℝ) + 1) * ((E.v333875 f' : ℝ) + 1) ^ 2)) + 1) *
          (E.Z ^ (k + κ + 11))⁻¹ := by ring
    _ ≤ E.Z ^ (κ + 11) * (E.Z ^ (k + κ + 11))⁻¹ := mul_le_mul_of_nonneg_right w823203 w522544
    _ = (E.Z ^ k)⁻¹ := hfin

theorem w698996 (hH : v690086.w416668 L) : ∀ κ k : ℕ, ∃ c : ℕ, ∀ E : w541013 L, E.v364617 c →
    ∀ {μ : Type} [Fintype μ] [DecidableEq μ] (m : ℕ) (f f' : w263970 L) (a c : Option μ → w354910 L)
      (G : Matrix (Option μ) (Option μ) ℤ) (q q' : Option μ → ℕ) [∀ i, NeZero (q i)] [∀ i, NeZero (q' i)]
      (X : ∀ i, w131897 → w778835 E.w.D (q i)) (W : ∀ i, w131897 → w778835 E.w.D (q' i)), G = 1 ∨ G = w818103 μ →
      (Fintype.card (Option μ) : ℝ) ≤ E.Z ^ κ → 1 ≤ m → (m : ℝ) ≤ E.Z → m ≤ E.sc.n →
      (∀ τ j, f τ j ≤ m) → (∀ τ j, f' τ j ≤ m) → E.w431501 f f' →
      ((E.v333875 f + E.v333875 f' : ℕ) : ℝ) ≤ E.Z ^ 3 → (∀ i, E.w323743 m (a i) (q i)) → (∀ i, E.w323743 m (c i) (q' i)) →
      (∀ i τ j μ', a i τ j μ' ≤ E.v500975 f τ j μ') → (∀ i τ j μ', c i τ j μ' ≤ E.v500975 f' τ j μ') →
      (∀ i, E.v886155 m (E.v333875 f + E.v333875 f') (q i)) → (∀ i, E.v886155 m (E.v333875 f + E.v333875 f') (q' i)) →
      E.w295295 X → E.w295295 W →
      (∀ i, v780494 (fun ω => E.v163401 (E.v333875 f + E.v333875 f') (W i) ω ≠
        E.w943211 G (E.v333875 f + E.v333875 f') X i ω) ≤ E.sc.τ / 16) →
      w530770 (E.S.v040221 (E.w158919 a q X)) (E.S.v040221 (E.w158919 c q' W)) ≤ (E.Z ^ k)⁻¹ :=
  w983074.w472079 hH (w775305 hH)

end w920300.w541013

end
