module
public import P.M98452
public import P.M28448

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace w920300.v476373.w874615.w422878
open w357961 w357961.w080701 w903466 w883580 w883580.Field w920300.v476373

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {w : w883580.Field.v690086.w178017 L} {sc : w816080} {c : ℕ} {B : ℝ}
  (R : v476373 w sc c B)

theorem w192371 {X : Type*} [MetricSpace X] [w903466 X] {y y' z z' : X} {e N N' : ℝ}
    (h1 : dist y z ≤ e) (h2 : dist y' z' ≤ e) (hip : 0 ≤ w530770 z z') (hN : w225675 y ≤ N) (hN' : w225675 y' ≤ N') :
    dist y y' ≤ 2 * e + √((N + e) ^ 2 + (N' + e) ^ 2) := by
  have hz : w225675 z ≤ N + e := by
    have := dist_triangle z y 0
    have w333658 : w225675 z = dist z 0 := rfl
    have hy0 : w225675 y = dist y 0 := rfl
    rw [dist_comm] at h1
    linarith
  have hz' : w225675 z' ≤ N' + e := by
    have := dist_triangle z' y' 0
    have w333658 : w225675 z' = dist z' 0 := rfl
    have hy0 : w225675 y' = dist y' 0 := rfl
    rw [dist_comm] at h2
    linarith
  have w808970 : dist z z' ≤ √((N + e) ^ 2 + (N' + e) ^ 2) := by
    apply Real.le_sqrt_of_sq_le
    rw [v758105]
    have a1 := pow_le_pow_left₀ (w603083 z) hz 2
    have a2 := pow_le_pow_left₀ (w603083 z') hz' 2
    linarith
  have ht := dist_triangle4 y z z' y'
  rw [dist_comm z' y'] at ht
  linarith

theorem w154751 {m m' q q' : ℕ} [NeZero q] [NeZero q'] {a a' : w354910 L} (hc : 1 ≤ c)
    (ha : w733139 w sc c B m a) (ha' : w733139 w sc c B m' a') (hq : w668408 w sc m q) (hq' : w668408 w sc m' q')
    {X : w131897 → w778835 w.D q} {X' : w131897 → w778835 w.D q'} (hX : w369767 X) (hX' : w369767 X') :
    sc.ω.w953472 (1 / 5) fun P => dist (w.v040221 P (R.w293067 a q X)) (w.v040221 P (R.w293067 a' q' X')) ≤
      2 * sc.e + √((w225675 (R.w293067 a q X) + sc.e) ^ 2 + (w225675 (R.w293067 a' q' X') + sc.e) ^ 2) := by
  obtain ⟨-, hIn, hn⟩ := w774467.v075138 ha
  obtain ⟨-, -, hn'⟩ := w774467.v075138 ha'
  obtain ⟨-, -, g, -, -, w408410⟩ := id ha
  obtain ⟨-, -, g', -, -, w976902⟩ := id ha'
  obtain ⟨-, -, hM1⟩ := w774467.w777609 R ha hq hX
  obtain ⟨-, -, hM2⟩ := w774467.w777609 R ha' hq' hX'
  rw [hn] at hM1
  rw [hn'] at hM2
  change sc.ω.w953472 (1 / 10) _ at hM1 hM2
  have hτ : sc.τ / 4 ≤ sc.τ := by
    have := sc.w282656
    linarith
  refine v052466.w953472.mono _ (v052466.w953472.v873474 _ hM1 hM2) (by norm_num) ?_
  rintro P hP ⟨w146387, w376242⟩
  obtain ⟨E, hE⟩ := w774467.w763269 hc ha hq hX P hP
  obtain ⟨E', w745764⟩ := w774467.w763269 hc ha' hq' hX' P hP
  have hc1 := w146387 E ⟨hE.1, fun α τ' => (hE.2 α τ').trans hτ⟩
  have w009678 := w376242 E' ⟨w745764.1, fun α τ' => (w745764.2 α τ').trans hτ⟩
  have hip := w565040.w261860 w P (A := fun p : Unit × (L ≃ₐ[ℚ] L) => a p.2)
    (A' := fun p : Unit × (L ≃ₐ[ℚ] L) => a' p.2) (fun i => (w408410 i.2).1) (fun i => (w976902 i.2).1) hE w745764
  have hSp : P ∈ w.w467740 := hIn hP
  exact w192371 hc1 w009678 hip (le_of_eq (w.w986725 hSp _).2) (le_of_eq (w.w986725 hSp _).2)

end w920300.v476373.w874615.w422878
