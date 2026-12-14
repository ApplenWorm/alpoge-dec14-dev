module
public import P.M17540

@[expose] public section

namespace w439130.V.w052580

open w351061

variable {P : Pair} {b : Fin (P.M + 1)} {q : PrimeSpectrum (P.w667821 b)}

private lemma w412124 : P.w317210 b q 1 :=
  ⟨1, (Ideal.ne_top_iff_one _).1 q.isPrime.ne_top, by simp⟩

private lemma w727769 {y y' : P.K} (h : P.w317210 b q y) (h' : P.w317210 b q y') :
    P.w317210 b q (y * y') := by
  obtain ⟨s, hs, hsy⟩ := h
  obtain ⟨s', hs', w516074⟩ := h'
  refine ⟨s * s', fun hm => (q.isPrime.mem_or_mem hm).elim hs hs', ?_⟩
  have hmem := (P.w667821 b).mul_mem hsy w516074
  convert hmem using 1
  push_cast
  ring

private lemma w295946 {ι : Type} [Fintype ι] {y : ι → P.K}
    (h : ∀ i, P.w317210 b q (y i)) : P.w317210 b q (∏ i, y i) :=
  Finset.prod_induction _ _ (fun _ _ => w727769) w412124 fun i _ => h i

private lemma w378434 {z : P.K} (hz : P.w317210 b q z) :
    ∃ u, P.w000290 b q u ∧ P.w317210 b q u ∧ ∀ j, P.w107538 j z = P.w107538 j u := by
  obtain ⟨s, hs, w240261⟩ := hz
  set a : P.w667821 b := ⟨s * z, w240261⟩ with w112074
  have ha : (a : P.K) = s * z := rfl
  by_cases haq : a ∈ q.asIdeal
  · have w994966 : a + s ∉ q.asIdeal := fun h => hs (by simpa using q.asIdeal.sub_mem h haq)
    have w905690 : (s : P.K) * (z + 1) = ((a + s : P.w667821 b) : P.K) := by
      rw [Subalgebra.coe_add, ha]
      ring
    have w713276 : z + 1 ≠ 0 := by
      intro h0
      have h1 : (a + s : P.w667821 b) = 0 := Subtype.ext (by rw [← w905690, h0, mul_zero]; rfl)
      exact w994966 (h1 ▸ q.asIdeal.zero_mem)
    have hreg : P.w317210 b q (z + 1) := ⟨s, hs, w905690 ▸ (a + s).2⟩
    have hinv : P.w317210 b q (z + 1)⁻¹ := by
      refine ⟨a + s, w994966, ?_⟩
      rw [← w905690, mul_inv_cancel_right₀ w713276]
      exact s.2
    refine ⟨z + 1, ⟨w713276, fun _ => ⟨0, ?_, ?_⟩⟩, hreg, fun j => ?_⟩
    · rwa [pow_zero, one_mul]
    · rwa [pow_zero, one_mul]
    · rw [map_add, Derivation.map_one_eq_zero, add_zero]
  · have w713276 : z ≠ 0 := by
      rintro rfl
      exact haq (by
        have h0 : a = 0 := Subtype.ext (by rw [ha, mul_zero]; rfl)
        exact h0 ▸ q.asIdeal.zero_mem)
    have hinv : P.w317210 b q z⁻¹ := by
      refine ⟨a, haq, ?_⟩
      rw [ha, mul_inv_cancel_right₀ w713276]
      exact s.2
    refine ⟨z, ⟨w713276, fun _ => ⟨0, ?_, ?_⟩⟩, ⟨s, hs, w240261⟩, fun _ => rfl⟩
    · rw [pow_zero, one_mul]
      exact ⟨s, hs, w240261⟩
    · rwa [pow_zero, one_mul]

private lemma w614594 (u : Fin P.n → P.K) (hu : ∀ i, u i ≠ 0) :
    (Matrix.of fun i j => P.w107538 j (u i)).det = (∏ i, u i) * P.w965591 u := by
  rw [Pair.w965591, ← Matrix.det_diagonal, ← Matrix.det_mul]
  congr 1
  ext i j
  simp [Matrix.diagonal_mul, mul_div_cancel₀ _ (hu i)]

theorem w835320 : w520654 := by
  intro P m f hf b q
  obtain ⟨t, c, z, hc, hz, hfz⟩ := hf b q
  choose u hu hreg w197245 using fun a e i => w378434 (hz a e i)
  refine ⟨t, fun a => c a * ∏ e, ∏ i, u a e i, u,
    fun a => w727769 (hc a) (w295946 fun e => w295946 fun i => hreg a e i),
    hu, ?_⟩
  rw [pow_zero, div_one, hfz]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp_rw [w197245]
  rw [mul_assoc, ← Finset.prod_mul_distrib]
  congr 1
  exact Finset.prod_congr rfl fun e _ =>
    w614594 (u a e) fun i => (hu a e i).1

end w439130.V.w052580
