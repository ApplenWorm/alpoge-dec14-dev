module
public import P.M91011

@[expose] public section

noncomputable section
namespace w387988.w430892.w630122
open w351061

namespace w698777

variable {P : Pair} {b : Fin (P.M + 1)} {q : PrimeSpectrum (P.w667821 b)}

theorem w400658 {y : P.K} (hy : y ∈ P.w667821 b) : P.w317210 b q y :=
  ⟨1, (Ideal.ne_top_iff_one _).mp q.isPrime.ne_top, by simpa using hy⟩

theorem w727769 {y z : P.K} (hy : P.w317210 b q y) (hz : P.w317210 b q z) :
    P.w317210 b q (y * z) := by
  obtain ⟨s, hs, hsy⟩ := hy
  obtain ⟨t, ht, w285409⟩ := hz
  refine ⟨s * t, q.isPrime.mul_notMem hs ht, ?_⟩
  have e : ((s * t : P.w667821 b) : P.K) * (y * z) = (s * y) * (t * z) := by push_cast; ring
  rw [e]
  exact mul_mem hsy w285409

theorem w295946 {ι : Type*} (s : Finset ι) (f : ι → P.K) (hf : ∀ i ∈ s, P.w317210 b q (f i)) :
    P.w317210 b q (∏ i ∈ s, f i) :=
  Finset.prod_induction f _ (fun _ _ => w727769) (w400658 (one_mem _)) hf

theorem w265768 (x : P.w667821 b) :
    ∃ w : P.w667821 b, w ∉ q.asIdeal ∧ ∀ D : Derivation ℚ P.K P.K, D w = D x := by
  by_cases hx : x ∈ q.asIdeal
  · refine ⟨1 + x, fun h => ?_, fun D => by simp⟩
    have h1 : (1 : P.w667821 b) ∈ q.asIdeal := by simpa using q.asIdeal.sub_mem h hx
    exact (Ideal.ne_top_iff_one _).mp q.isPrime.ne_top h1
  · exact ⟨x, hx, fun _ => rfl⟩

theorem w047212 {w : P.w667821 b} (hw : w ∉ q.asIdeal) : P.w000290 b q w := by
  have h0 : (w : P.K) ≠ 0 := fun h => hw (by rw [show w = 0 from Subtype.ext h]; exact q.asIdeal.zero_mem)
  refine ⟨h0, fun j => ⟨0, ?_, ⟨w, hw, ?_⟩⟩⟩
  · simpa using w400658 (q := q) w.2
  · rw [pow_zero, one_mul, mul_inv_cancel₀ h0]
    exact one_mem _

end w698777

open w698777 in
theorem w902682 (P : Pair) (h : Fin P.n → Derivation ℚ P.K P.K → P.K)
    (hloc : ∀ b (q : PrimeSpectrum (P.w667821 b)) i, ∃ (t : ℕ) (R s : Fin t → P.K),
      (∀ a, P.w317210 b q (R a)) ∧ (∀ a, s a ∈ P.w667821 b) ∧ ∀ D, h i D = ∑ a, R a * D (s a)) :
    P.w248041 1 0 (Matrix.of fun i j => h i (P.w107538 j)).det := by
  intro b q
  choose t R s hR hs hD using hloc b q
  choose w hw w669210 using fun i a => w265768 (q := q) (⟨s i a, hs i a⟩ : P.w667821 b)
  have h0 : ∀ i a, (w i a : P.K) ≠ 0 := fun i a h =>
    hw i a (by rw [show w i a = 0 from Subtype.ext h]; exact q.asIdeal.zero_mem)
  let c : (i : Fin P.n) → Fin (t i) → P.K := fun i a => R i a * w i a
  let l : (i : Fin P.n) → Fin (t i) → Fin P.n → P.K := fun i a j => P.w107538 j (w i a) / w i a
  have w908846 : (fun i j => h i (P.w107538 j)) = fun i => ∑ a, c i a • l i a := by
    funext i j
    rw [hD, Finset.sum_apply]
    refine Finset.sum_congr rfl fun a _ => ?_
    simp only [Pi.smul_apply, smul_eq_mul, c, l]
    rw [← w669210 i a, mul_assoc, mul_div_cancel₀ _ (h0 i a)]
  have w557112 : (Matrix.of fun i j => h i (P.w107538 j)).det =
      ∑ τ : (i : Fin P.n) → Fin (t i), (∏ i, c i (τ i)) * P.w965591 fun i => (w i (τ i) : P.K) := by
    change (Matrix.detRowAlternating (n := Fin P.n) (R := P.K)).toMultilinearMap (fun i j => h i (P.w107538 j)) = _
    rw [w908846, MultilinearMap.map_sum]
    refine Finset.sum_congr rfl fun τ _ => ?_
    rw [MultilinearMap.map_smul_univ, smul_eq_mul]
    rfl
  let e := Fintype.equivFin ((i : Fin P.n) → Fin (t i))
  refine ⟨_, fun a => ∏ i, c i (e.symm a i), fun a _ i => (w i (e.symm a i) : P.K), fun a => ?_,
    fun a _ i => w047212 (hw _ _), ?_⟩
  · exact w295946 _ _ fun i _ => w727769 (hR i _) (w400658 (w i _).2)
  · rw [pow_zero, div_one, w557112, ← e.symm.sum_comp]
    simp

end w387988.w430892.w630122
