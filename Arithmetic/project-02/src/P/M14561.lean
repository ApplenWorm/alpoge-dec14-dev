import P.M58238

noncomputable section

namespace w439130.w285463.v861911



theorem w382459 : w345314 := by
  intro _ _ hV X _ n n' c s r k _ hP E _ p a b m ha hb
  obtain ⟨φ, hφ, w018247⟩ := (hV X E p).1
  obtain ⟨u0, ⟨hs0, i0, w802658⟩, ⟨hr0, w271445, hj0⟩⟩ := hP (v586620 p)
  obtain ⟨ha0, u, hu⟩ := ha
  obtain ⟨w055743, v, w573381⟩ := hb
  obtain ⟨w674330, hi1⟩ : ∃ i, a i ≠ 0 := by
    by_contra h; exact ha0 (funext fun i => not_not.1 fun hi => h ⟨i, hi⟩)
  obtain ⟨w630743, hj1⟩ : ∃ j, b j ≠ 0 := by
    by_contra h; exact w055743 (funext fun i => not_not.1 fun hi => h ⟨i, hi⟩)
  have w491395 : ∀ f z, v230335 p f z → z ≠ 0 → w784698 (v586620 p) f := by
    intro f z hf hz
    obtain ⟨h, rfl⟩ := (hφ f z).1 hf
    exact (w018247 ⟨f, h⟩).1 hz
  have w821371 : ∀ f z, v230335 p f z → f ∈ w461946 (v586620 p) := fun f z hf => ((hφ f z).1 hf).1
  have w383021 := w491395 _ _ (hu w674330) hi1
  have w844658 := w491395 _ _ (w573381 w630743) hj1
  have hu0 : u0 ≠ 0 := left_ne_zero_of_mul w802658.1
  have w924290 : s i0 ≠ 0 := right_ne_zero_of_mul w802658.1
  have w960916 : c (v586620 p) ^ k ≠ 0 := right_ne_zero_of_mul (left_ne_zero_of_mul hj0.1)
  have w645533 : r w271445 ≠ 0 := right_ne_zero_of_mul hj0.1
  have w916552 : u ≠ 0 := left_ne_zero_of_mul w383021.1
  have w975078 : s w674330 ≠ 0 := right_ne_zero_of_mul w383021.1
  have w865778 : v ≠ 0 := left_ne_zero_of_mul w844658.1
  have w629035 : r w630743 ≠ 0 := right_ne_zero_of_mul w844658.1
  set w := u * c (v586620 p) ^ k / v with hw
  have hw1 : w = (u * s i0) * (u0 * s i0)⁻¹ * (u0 * c (v586620 p) ^ k * r w630743) * (v * r w630743)⁻¹ := by
    rw [hw]; field_simp
  have w503105 : w⁻¹ = (v * r w271445) * (u0 * c (v586620 p) ^ k * r w271445)⁻¹ * (u0 * s w674330) * (u * s w674330)⁻¹ := by
    rw [hw]; field_simp
  have w447218 : w ∈ w461946 (v586620 p) := by
    rw [hw1]
    exact mul_mem (mul_mem (mul_mem (w821371 _ _ (hu i0)) w802658.2.2) (hr0 w630743)) w844658.2.2
  have hwI : w⁻¹ ∈ w461946 (v586620 p) := by
    rw [w503105]
    exact mul_mem (mul_mem (mul_mem (w821371 _ _ (w573381 w271445)) hj0.2.2) (hs0 w674330)) w383021.2.2
  have w616946 : w784698 (v586620 p) w := ⟨div_ne_zero (mul_ne_zero w916552 w960916) w865778, w447218, hwI⟩
  have hω : φ ⟨w, w447218⟩ ≠ 0 := (w018247 ⟨w, w447218⟩).2 w616946
  refine ⟨(φ ⟨w, w447218⟩ ^ m)⁻¹, inv_ne_zero (pow_ne_zero _ hω), ?_⟩
  intro η G α G' i j hrel hG hα
  obtain ⟨w967377, rfl⟩ := (hφ _ _).1 hG
  obtain ⟨w212593, rfl⟩ := (hφ _ _).1 hα
  obtain ⟨w350021, hae⟩ := (hφ _ _).1 (hu i)
  obtain ⟨w457901, hbe⟩ := (hφ _ _).1 (w573381 j)
  rw [← hae, ← hbe]
  have w462571 : (c (v586620 p) ^ k) ^ m * (η / c (v586620 p) ^ m) ^ k = η ^ k := by
    rcases eq_or_ne (c (v586620 p)) 0 with h0 | h0
    · have hk : k = 0 := by
        by_contra hk; exact w960916 (by simp [h0, hk])
      subst hk; simp
    · rw [div_pow, ← pow_mul, ← pow_mul, mul_comm m k]
      field_simp
  have w759487 : (u * s i) ^ m = w ^ m * ((v * r j) ^ m * (η / c (v586620 p) ^ m) ^ k * G) := by
    have hwv : w * v = u * c (v586620 p) ^ k := by rw [hw]; field_simp
    calc (u * s i) ^ m = u ^ m * (G * r j ^ m * η ^ k) := by rw [mul_pow, hrel]
      _ = u ^ m * r j ^ m * ((c (v586620 p) ^ k) ^ m * (η / c (v586620 p) ^ m) ^ k) * G := by
          rw [w462571]; ring
      _ = (w * v) ^ m * r j ^ m * (η / c (v586620 p) ^ m) ^ k * G := by
          rw [hwv]; ring
      _ = _ := by ring
  have hsub : (⟨(u * s i) ^ m, pow_mem w350021 m⟩ : w461946 (v586620 p)) =
      ⟨w, w447218⟩ ^ m * (⟨v * r j, w457901⟩ ^ m * ⟨η / c (v586620 p) ^ m, w212593⟩ ^ k * ⟨G, w967377⟩) :=
    Subtype.ext (by simpa using w759487)
  have w428092 := congrArg φ hsub
  simp only [map_mul, map_pow] at w428092
  have w185056 : φ ⟨(u * s i) ^ m, pow_mem w350021 m⟩ = φ ⟨u * s i, w350021⟩ ^ m := by
    rw [← map_pow]; rfl
  rw [w185056] at w428092
  rw [w428092]
  field_simp

end w439130.w285463.v861911
