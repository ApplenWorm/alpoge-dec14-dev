import P.M50334
section

namespace w403962.w560503
open w439130 w439130.v447140 w439130.v447140.v804606
theorem w909972 {N : ℕ} {r : ℕ} (hr : 2 ≤ r) (a : Fin N → ℕ) : 1 ≤ w119130 r a := by
  unfold w119130
  split_ifs with h
  · exact le_rfl
  · rw [not_le] at h
    exact Nat.div_pos (by nlinarith) (by omega)

theorem w028306 {N : ℕ} (r : ℕ) (a : Fin N → ℕ) :
    (w119130 r a - 1) * r ≤ Finset.univ.sup a := by
  unfold w119130
  split_ifs with h
  · simp
  · calc (Finset.univ.sup a / r - 1) * r ≤ Finset.univ.sup a / r * r :=
          Nat.mul_le_mul_right _ (Nat.sub_le _ _)
      _ ≤ Finset.univ.sup a := Nat.div_mul_le_self _ _

theorem w258417 {N : ℕ} (a : Fin N → ℕ) : Finset.univ.sup a ≤ ∑ i, a i :=
  Finset.sup_le fun i _ => Finset.single_le_sum (fun j _ => Nat.zero_le (a j)) (Finset.mem_univ i)

theorem w589349 {N : ℕ} {r : ℕ} (hr : 2 ≤ r) (a : Fin N → ℕ) (i : Fin N) :
    w709325 r a i ≤ r ^ 2 := by
  have hai : a i ≤ Finset.univ.sup a := Finset.le_sup (Finset.mem_univ i)
  unfold w709325 w119130
  split_ifs with h
  · simpa using hai.trans h
  · rw [not_le] at h
    set M := Finset.univ.sup a
    have hr0 : 0 < r := by omega
    have hk : 1 ≤ M / r := Nat.div_pos (by nlinarith) hr0
    have hlt : M < M / r * r + r := Nat.lt_div_mul_add hr0
    have hM : M ≤ M / r * r ^ 2 := by nlinarith
    calc a i / (M / r) ≤ M / (M / r) := Nat.div_le_div_right hai
      _ ≤ r ^ 2 := Nat.div_le_of_le_mul (by linarith)

theorem w719712 {N : ℕ} {r : ℕ} (hr : 2 ≤ r) (a : Fin N → ℕ) (i : Fin N) :
    a i + 1 ≤ w119130 r a * w709325 r a i + w119130 r a := by
  have hk := w909972 hr a
  have h1 := Nat.div_add_mod (a i) (w119130 r a)
  have h2 := Nat.mod_lt (a i) (show 0 < w119130 r a by omega)
  unfold w709325
  omega

theorem w022040 : w401051 := by
  intro N r a hr
  have hk := w909972 hr a
  have hsum : (∑ i, a i) + N ≤ w119130 r a * (∑ i, w709325 r a i) + N * w119130 r a := by
    have := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => w719712 hr a i
    simpa [Finset.sum_add_distrib, Finset.mul_sum] using this
  have w370123 : (w119130 r a - 1) * r ≤ ∑ i, a i :=
    (w028306 r a).trans (w258417 a)
  refine ⟨w589349 hr a, ?_, hk, fun h1 => ?_⟩
  · set A := ∑ i, a i
    set E := ∑ i, w709325 r a i
    set k := w119130 r a
    have w393272 : ((k : ℝ) - 1) * r ≤ A := by
      have : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by push_cast [Nat.cast_sub hk]; ring
      rw [← this]; exact_mod_cast w370123
    have hsum' : (A : ℝ) + N ≤ k * E + N * k := by exact_mod_cast hsum
    have w967578 : (0 : ℝ) < r := by exact_mod_cast (show 0 < r by omega)
    have w157548 : (k : ℝ) - 1 ≤ A / r := by rw [le_div_iff₀ w967578]; exact w393272
    have hN : (0 : ℝ) ≤ (N : ℝ) + 1 := by positivity
    have := mul_le_mul_of_nonneg_left w157548 hN
    rw [mul_div_assoc]
    nlinarith
  · unfold w119130
    split_ifs with h
    · exact h1
    · exact (Nat.div_le_self _ _).trans (w258417 a)

end w403962.w560503
