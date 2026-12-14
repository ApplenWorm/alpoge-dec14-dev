module

public import P.M80111

@[expose] public section

open Finset Filter Topology

namespace w357961

namespace v407128

theorem w214083 {ι : Type} (S : Finset ι) (q : ι → ℕ) (hq : ∀ i ∈ S, 0 < q i)
    (w734129 : (S : Set ι).Pairwise fun i j => (q i).Coprime (q j)) (c : ℤ) :
    ∃ (k : ι → ℤ) (n : ℤ), (∀ i ∈ S, |k i| ≤ q i) ∧ (c : ℚ) / ∏ i ∈ S, (q i : ℚ) = ∑ i ∈ S, (k i : ℚ) / q i + n := by
  classical
  induction S using Finset.induction_on generalizing c with
  | empty => exact ⟨0, c, by simp, by simp⟩
  | insert j S hj ih =>
    have w226671 : 0 < q j := hq j (mem_insert_self ..)
    have w569101 : ∀ i ∈ S, 0 < q i := fun i hi => hq i (mem_insert_of_mem hi)
    have hcop : (q j).Coprime (∏ i ∈ S, q i) := Nat.Coprime.prod_right fun i hi =>
      w734129 (by simp) (by simp [hi]) (ne_of_mem_of_not_mem hi hj).symm
    obtain ⟨u, v, huv⟩ := Nat.isCoprime_iff_coprime.2 hcop
    obtain ⟨k, n, hk, hsum⟩ := ih w569101 (w734129.mono (by simp)) (c * u)
    refine ⟨Function.update k j (c * v % q j), n + c * v / q j, fun i hi => ?_, ?_⟩
    · rcases mem_insert.1 hi with rfl | hi
      · rw [Function.update_self, abs_of_nonneg (Int.emod_nonneg _ (by positivity))]
        exact (Int.emod_lt_of_pos _ (by positivity)).le
      · rw [Function.update_of_ne (ne_of_mem_of_not_mem hi hj)]
        exact hk i hi
    · have w220781 : ∑ i ∈ S, (Function.update k j (c * v % q j) i : ℚ) / q i = ∑ i ∈ S, (k i : ℚ) / q i :=
        sum_congr rfl fun i hi => by rw [Function.update_of_ne (ne_of_mem_of_not_mem hi hj)]
      have hQ : ∏ i ∈ S, (q i : ℚ) ≠ 0 := prod_ne_zero_iff.2 fun i hi => Nat.cast_ne_zero.2 (w569101 i hi).ne'
      have w152984 : (q j : ℚ) ≠ 0 := Nat.cast_ne_zero.2 w226671.ne'
      have huv' : (u : ℚ) * q j + v * ∏ i ∈ S, (q i : ℚ) = 1 := by exact_mod_cast huv
      have w157548 : ((c * v % q j : ℤ) : ℚ) + q j * (c * v / q j : ℤ) = c * v := by
        exact_mod_cast Int.emod_add_mul_ediv (c * v) (q j)
      rw [prod_insert hj, sum_insert hj, w220781, Function.update_self, Int.cast_add, ← add_assoc, add_assoc _ _ (n : ℚ),
        ← hsum, eq_sub_of_add_eq w157548, Int.cast_mul]
      field_simp
      linear_combination -c * huv'

theorem w721633 {ι : Type} (S : Finset ι) (q : ι → ℕ) (hq : ∀ i ∈ S, 0 < q i)
    (w734129 : (S : Set ι).Pairwise fun i j => (q i).Coprime (q j)) (θ : ℝ) :
    ∃ (k : ι → ℤ) (n : ℤ), (∀ i ∈ S, |k i| ≤ q i) ∧
      |θ - ∑ i ∈ S, (k i : ℝ) / q i - n| * ∏ i ∈ S, (q i : ℝ) ≤ 1 := by
  have hQ : 0 < ∏ i ∈ S, (q i : ℝ) := prod_pos fun i hi => Nat.cast_pos.2 (hq i hi)
  obtain ⟨k, n, hk, hsum⟩ := w214083 S q hq w734129 ⌊θ * ∏ i ∈ S, (q i : ℝ)⌋
  refine ⟨k, n, hk, ?_⟩
  have hsum' : (⌊θ * ∏ i ∈ S, (q i : ℝ)⌋ : ℝ) / ∏ i ∈ S, (q i : ℝ) = ∑ i ∈ S, (k i : ℝ) / q i + n := by
    exact_mod_cast congrArg (Rat.cast : ℚ → ℝ) hsum
  rw [sub_sub, ← hsum', ← abs_of_pos hQ, ← abs_mul, abs_of_pos hQ, sub_mul, div_mul_cancel₀ _ hQ.ne',
    Int.self_sub_floor, abs_of_nonneg (Int.fract_nonneg _)]
  exact (Int.fract_lt_one _).le

end v407128

variable {P V : Type} {X : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] {F : v412880 P}
  {x : (∀ v, X v) → ℚ} {y : V → P} {δ h s : ℝ}

theorem v412880.w623087.w135566 {w : (∀ v, X v) → ℚ} {q : ℕ} (hq : 0 < q) (hw : ∀ z, ∃ n : ℤ, x z - w z = q * n)
    (hh : ∀ z, |(w z : ℝ)| ≤ h) (hs : F.val (w156992 w y) ≤ s) {k : ℤ} (hk : |k| ≤ q) : F.w623087 x y (k / q) 0 h s := by
  choose n hn using hw
  have hq' : (0 : ℝ) < q := Nat.cast_pos.2 hq
  refine ⟨((k : ℚ) / q) • w, fun z => k * n z, fun z => ?_, fun z => ?_, le_trans ?_ hs⟩
  · have : (x z : ℝ) = w z + q * n z := by exact_mod_cast eq_add_of_sub_eq' (hn z)
    rw [abs_nonpos_iff, this, Pi.smul_apply, smul_eq_mul]
    push_cast
    field_simp
    ring
  · rw [Pi.smul_apply, smul_eq_mul, Rat.cast_mul, abs_mul]
    refine (mul_le_of_le_one_left (abs_nonneg _) ?_).trans (hh z)
    push_cast
    rw [abs_div, abs_of_pos hq', div_le_one hq']
    exact_mod_cast hk
  · by_cases h0 : (k : ℚ) / q = 0
    · rw [h0, zero_smul, F.zero]
      exact F.v479103 _
    · exact (F.smul h0 w y).le

theorem v412880.w623087.w848518 {ι : Type} (S : Finset ι) {q : ι → ℕ} (hq : ∀ i ∈ S, 0 < q i)
    (w734129 : (S : Set ι).Pairwise fun i j => (q i).Coprime (q j)) {w : ι → (∀ v, X v) → ℚ} (hx : Integral x)
    (hw : ∀ i ∈ S, ∀ z, ∃ n : ℤ, x z - w i z = q i * n) (hh : ∀ i ∈ S, ∀ z, |(w i z : ℝ)| ≤ h) (hs0 : 0 ≤ s)
    (hs : ∀ i ∈ S, F.val (w156992 (w i) y) ≤ s) (hδ : ∀ z, |(x z : ℝ)| ≤ δ * ∏ i ∈ S, (q i : ℝ)) (θ : ℝ) :
    F.w623087 x y θ δ (#S * h) (s + F.g y * Real.log #S) := by
  obtain ⟨k, n, hk, hθ⟩ := v407128.w721633 S q hq w734129 θ
  choose m hm using hx
  have hQ : 0 < ∏ i ∈ S, (q i : ℝ) := prod_pos fun i hi => Nat.cast_pos.2 (hq i hi)
  have key := v412880.w623087.v078602 (F := F) (x := x) (θ := θ) (acc := δ) (Z₀ := fun z => n * m z)
    (fun i : S => v412880.w623087.w135566 (hq i i.2) (hw i i.2) (hh i i.2) (hs i i.2) (hk i i.2)) hs0 fun z => by
      have w522544 : 0 ≤ δ := nonneg_of_mul_nonneg_left ((abs_nonneg _).trans (hδ z)) hQ
      rw [← sum_mul, sum_coe_sort S fun i => (k i : ℝ) / q i, Int.cast_mul, ← Rat.cast_intCast (m z), ← hm,
        ← sub_mul, ← sub_mul, abs_mul]
      refine (mul_le_mul_of_nonneg_left (hδ z) (abs_nonneg _)).trans ?_
      rw [mul_left_comm]
      exact mul_le_of_le_one_right w522544 hθ
  simpa using key

end w357961
