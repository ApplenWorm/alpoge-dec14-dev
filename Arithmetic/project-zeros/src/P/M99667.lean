module

public import P.M80458
public import P.M41504
import P.M74183

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace w920300.w192360
open w357961 w357961.w080701 w903466 v767560 w883580 w883580.Field w920300.w541013

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

private theorem w274502 {X : Type} [MetricSpace X] [w903466 X] [v767560 X] {ι : Type}
    (s : Finset ι) (u v : ι → X) : dist (w381257 s u) (w381257 s v) ≤ ∑ i ∈ s, dist (u i) (v i) := by
  unfold w381257
  rw [← Finset.sum_map_toList]
  induction s.toList with
  | nil => simp
  | cons i l ih =>
    simp only [List.map_cons, List.foldr_cons, List.sum_cons]
    exact (w933315 _ _ _ _).trans (add_le_add le_rfl ih)

theorem w722392 : ∀ κ k : ℕ, ∃ k' c : ℕ, ∀ E : w541013 L, E.v364617 c →
    ∀ {ν : Type} [Fintype ν] [DecidableEq ν] (m r : ℕ) (a : ν → w354910 L) (q q' : ν → ℕ)
      [∀ i, NeZero (q i)] [∀ i, NeZero (q' i)] (X : ∀ i, w131897 → w778835 E.w.D (q i))
      (X' : ∀ i, w131897 → w778835 E.w.D (q' i)), (Fintype.card ν : ℝ) ≤ E.Z ^ κ →
      (∀ i, E.w323743 m (a i) (q i)) → (∀ i, E.w323743 m (a i) (q' i)) → (∀ i, E.w328791 m r (E.Z ^ k')⁻¹ (a i)) →
      (∀ i, E.v886155 m r (q i)) → (∀ i, E.v886155 m r (q' i)) → E.w295295 X → E.w295295 X' →
      (∀ i, v780494 (fun o => E.v163401 r (X i) o ≠ E.v163401 r (X' i) o) ≤ E.sc.τ / 8) →
      dist (E.S.v040221 (E.w158919 a q X)) (E.S.v040221 (E.w158919 a q' X')) ≤ (E.Z ^ k)⁻¹ := by
  intro κ k
  obtain ⟨c₀, hc₀⟩ := w909278 (L := L) κ (k + 2)
  refine ⟨κ + k + 2, c₀, ?_⟩
  intro E hE ν _ _ m r a q q' _ _ X X' hν w604799 w168814 w561876 w910240 w741999 w513829 hJ' hpr
  have w247349 : 0 < E.Z := lt_of_lt_of_le (by norm_num) E.w472339
  have h1 := hc₀ E hE m a q X hν w604799 w513829
  have h2 := hc₀ E hE m a q' X' hν w168814 hJ'
  have hU : ∀ i, w369767 (X i) := ((w357961.w080701.w834876 (E := X)).mp w513829).1
  have hU' : ∀ i, w369767 (X' i) := ((w357961.w080701.w834876 (E := X')).mp hJ').1
  have hmid : dist (w381257 Finset.univ fun i => E.v153280 (a i) (q i) (X i))
      (w381257 Finset.univ fun i => E.v153280 (a i) (q' i) (X' i)) ≤
        (Fintype.card ν : ℝ) * (E.Z ^ (κ + k + 2))⁻¹ := by
    refine (w274502 _ _ _).trans ?_
    calc ∑ i, dist (E.v153280 (a i) (q i) (X i)) (E.v153280 (a i) (q' i) (X' i))
        ≤ ∑ _i : ν, (E.Z ^ (κ + k + 2))⁻¹ :=
          Finset.sum_le_sum fun i _ =>
            w561876 i (q i) (q' i) (X i) (X' i) (w910240 i) (w741999 i) (hU i) (hU' i) (hpr i)
      _ = (Fintype.card ν : ℝ) * (E.Z ^ (κ + k + 2))⁻¹ := by simp
  set t : ℝ := (E.Z ^ k)⁻¹ with ht
  have w846707 : 0 ≤ t := by positivity
  have w053627 : (E.Z ^ (k + 2))⁻¹ = t * (E.Z ^ 2)⁻¹ := by rw [ht, pow_add, mul_inv]
  have w058584 : (E.Z ^ (κ + k + 2))⁻¹ = (E.Z ^ κ)⁻¹ * (E.Z ^ (k + 2))⁻¹ := by
    rw [show κ + k + 2 = κ + (k + 2) by ring, pow_add, mul_inv]
  have hcard : (Fintype.card ν : ℝ) * (E.Z ^ κ)⁻¹ ≤ 1 := by
    rw [← div_eq_mul_inv]
    exact (div_le_one (pow_pos w247349 κ)).mpr hν
  have w621097 : (Fintype.card ν : ℝ) * (E.Z ^ (κ + k + 2))⁻¹ ≤ (E.Z ^ (k + 2))⁻¹ := by
    rw [w058584, ← mul_assoc]
    calc (Fintype.card ν : ℝ) * (E.Z ^ κ)⁻¹ * (E.Z ^ (k + 2))⁻¹ ≤ 1 * (E.Z ^ (k + 2))⁻¹ :=
          mul_le_mul_of_nonneg_right hcard (by positivity)
      _ = (E.Z ^ (k + 2))⁻¹ := one_mul _
  have hZ2 : 3 * (E.Z ^ 2)⁻¹ ≤ 1 := by
    rw [← div_eq_mul_inv, div_le_one (by positivity)]
    nlinarith [E.w472339]
  have key : 3 * (E.Z ^ (k + 2))⁻¹ ≤ t := by
    rw [w053627]
    calc 3 * (t * (E.Z ^ 2)⁻¹) = t * (3 * (E.Z ^ 2)⁻¹) := by ring
      _ ≤ t * 1 := mul_le_mul_of_nonneg_left hZ2 w846707
      _ = t := mul_one t
  rw [dist_comm] at h2
  calc dist (E.S.v040221 (E.w158919 a q X)) (E.S.v040221 (E.w158919 a q' X'))
      ≤ dist (E.S.v040221 (E.w158919 a q X)) (w381257 Finset.univ fun i => E.v153280 (a i) (q i) (X i)) +
          dist (w381257 Finset.univ fun i => E.v153280 (a i) (q i) (X i))
            (w381257 Finset.univ fun i => E.v153280 (a i) (q' i) (X' i)) +
          dist (w381257 Finset.univ fun i => E.v153280 (a i) (q' i) (X' i)) (E.S.v040221 (E.w158919 a q' X')) :=
        dist_triangle4 _ _ _ _
    _ ≤ (E.Z ^ (k + 2))⁻¹ + (E.Z ^ (k + 2))⁻¹ + (E.Z ^ (k + 2))⁻¹ := by
        gcongr
        exact hmid.trans w621097
    _ = 3 * (E.Z ^ (k + 2))⁻¹ := by ring
    _ ≤ t := key

end w920300.w192360

end
