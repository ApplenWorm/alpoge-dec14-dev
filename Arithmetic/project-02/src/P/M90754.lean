import P.M50454

noncomputable section

namespace w439130.w705092.v028199

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal
open w772194 (v506607 w142498)

namespace w828275

theorem v791119 (l : v602443) (sc : w232178) (pc : w689394) {X : Type} [TopologicalSpace X]
    (C : w166840 X 1) (B : X → ℝ) (m : ℕ) (hC : C.w169128) (hB : C.w026923 B) (hm : 1 ≤ m) :
    dim (C.v179057 (B + ((m + 1 : ℕ) : ℝ) • C.α)) = dim (C.v179057 (B + (m : ℝ) • C.α)) + C.v957260 := by
  have h1 := sc 0 X C B m hC hB hm
  have h2 := (l.slice 0 X C hC).1
  obtain ⟨a, w350689, w158765⟩ := (h1.and h2).exists
  obtain ⟨hs, hd, -⟩ := (l.slice 0 X C hC).2 a w158765
  rw [w350689, pc X _ _ hs, hd]

theorem v017624 {k : ℕ} (β : Fin k → Option ℂ) (e : Fin k → ℕ) (a : Fin k → ℤ) :
    ∑ i, (2 * (a i - w746342 (β i) (e i)) + e i - 1) =
      2 * ∑ i, a i - ∑ i, w746342 (β i) (e i) + 2 * ∑ i with β i = none, (e i : ℤ) := by
  have key : ∀ i, 2 * (a i - w746342 (β i) (e i)) + e i - 1 =
      2 * a i - w746342 (β i) (e i) + 2 * if β i = none then (e i : ℤ) else 0 := by
    intro i
    cases β i <;> simp [w746342] <;> ring
  simp only [key, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    Finset.sum_filter]

end w828275

theorem w828275 : w907308 := by
  intro l sc pc om lc X _ C k β e σ r B m hC hE hB hm
  obtain ⟨-, -, -, -, -, w022101, -, -, w123776⟩ := l.w998366 1 X C hC
  obtain ⟨-, -, w472461, -, w795580, hsum, -⟩ := l.w446309 X C k β e σ r hC hE
  have hInt : C.v414791 B := ⟨B, 0, hB, w022101, by simp⟩
  choose a ha using fun i => w472461 B i hInt
  have hcont : ContinuousOn B C.Ω := (w123776 B (Submodule.subset_span hB)).1
  have w391557 : C.v838020 B = -∑ i, (a i : ℝ) :=
    (l.degree X C hC).1 _ _ (w795580 B (fun i => (a i : ℝ)) hcont ha)
  have hnone : ∑ i with β i = none, e i = C.v957260 := hsum none (by simp)
  have w924556 := (om X C k β e σ r B hC hE hcont).2 a
  have w657095 := lc X C k β e σ r (fun i => a i - w746342 (β i) (e i)) hC hE
  have w000881 : ∀ᶠ M : ℕ in atTop, 2 * (dim (C.v179057 (B + (M : ℝ) • C.α)) : ℤ) =
      2 * M * C.v957260 - 2 * ∑ i, a i + ∑ i, w746342 (β i) (e i) := by
    filter_upwards [w657095] with M hM
    rw [w924556 M ha, hM, w828275.v017624]
    have : (∑ i with β i = none, (e i : ℤ)) = C.v957260 := by exact_mod_cast hnone
    rw [this]
    ring
  set g : ℕ → ℤ := fun j => 2 * (dim (C.v179057 (B + (j : ℝ) • C.α)) : ℤ) - 2 * j * C.v957260 with hg
  have w424931 : ∀ j, g (m + j) = g m := by
    intro j
    induction j with
    | zero => rfl
    | succ j ih =>
      rw [← ih, ← add_assoc]
      simp only [hg]
      rw [w828275.v791119 l sc pc C B (m + j) hC hB (by omega)]
      push_cast
      ring
  obtain ⟨M, hM, w426712⟩ := (w000881.and (eventually_ge_atTop m)).exists
  have w998494 : g M = g m := by
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le w426712
    exact w424931 j
  have w512847 : 2 * (dim (C.v179057 (B + (m : ℝ) • C.α)) : ℤ) =
      2 * m * C.v957260 - 2 * ∑ i, a i + ∑ i, w746342 (β i) (e i) := by
    simp only [hg] at w998494
    linarith
  have hR := congrArg (fun z : ℤ => (z : ℝ)) w512847
  push_cast at hR
  rw [w391557]
  linarith

end w439130.w705092.v028199
