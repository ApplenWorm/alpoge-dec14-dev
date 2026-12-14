import P.M66415

open MeasureTheory Set Filter Topology

namespace w439130.w705092.Core

section
variable {X : Type} [TopologicalSpace X] {n : ℕ}

private lemma w467798 {U : w166840 X n} {f : X → ℂ} {x : X} {m : ℕ} (hx : x ∈ U.Ω)
    (hm : 0 < m) (h : U.w593040 f x m) : f x = 0 := by
  obtain ⟨C, hC⟩ := h
  have hle := hC.self_of_nhdsWithin hx
  rw [sub_self, norm_zero, zero_pow hm.ne', mul_zero] at hle
  exact norm_le_zero_iff.mp hle

private lemma w436500 (w727006 : v602443) {U : w166840 X n} (hU : U.w712291)
    {φ : X → ℝ} {σ : X → ℂ} (hσ : σ ∈ U.v832321 φ) (w732630 : σ ≠ 0) {S : Set X} (hS : S ⊆ U.Ω)
    (hvol : volume (U.p '' S) ≠ 0) : ∃ w ∈ S, σ w ≠ 0 := by
  by_contra hcon
  push Not at hcon
  have hx : ∃ x ∈ U.Ω, σ x ≠ 0 := by
    by_contra h
    push Not at h
    apply w732630
    funext x
    by_cases hx : x ∈ U.Ω
    · exact h x hx
    · exact hσ.2.1 x hx
  have w532567 := ((w727006.w793227 n X U hU.1).2.2.2.2.2.2.1 hU.2.isPreconnected σ hσ.1 hx).2
  exact hvol (measure_mono_null (image_mono (t := {x ∈ U.Ω | σ x = 0}) fun w hw => ⟨hS hw, hcon w hw⟩) w532567)

end

theorem w953900 : w933543 := by
  classical
  intro w727006 _ hbound n c μ t X _ U Λ hU hΛ hμ ht hvol
  let Chain : ℕ → Prop := fun r => ∃ x : Fin r → X, ∀ i, x i ∈ U.Ω ∧ U.w090445 c (x i) (t * μ) ∧
    ∃ k : ℕ, 0 < k ∧ ∃ σ ∈ U.v832321 ((k : ℝ) • Λ), σ (x i) ≠ 0 ∧ ∀ j < i, U.w593040 σ (x j) (k * μ)
  set N := ⌈U.w907786 (Λ + (c / t : ℝ) • U.α)⌉₊
  have hle : ∀ r, Chain r → r ≤ N := by
    rintro r ⟨x, hx⟩
    have hb := hbound n c μ t r X U Λ x hU hΛ ht hx
    have w462571 : (1 : ℝ) ≤ (μ : ℝ) ^ (n + 1) := one_le_pow₀ (by exact_mod_cast hμ)
    have hr : (r : ℝ) ≤ N :=
      le_trans (le_mul_of_one_le_right (Nat.cast_nonneg r) w462571) (hb.trans (Nat.le_ceil _))
    exact_mod_cast hr
  have h0 : Chain 0 := ⟨Fin.elim0, fun i => i.elim0⟩
  obtain ⟨r, w350856⟩ : ∃ r, r = Nat.findGreatest Chain N := ⟨_, rfl⟩
  have hr : Chain r := w350856 ▸ Nat.findGreatest_spec (Nat.zero_le N) h0
  obtain ⟨x, hx⟩ := hr
  refine ⟨r, x, ?_, fun i => (hx i).1, hbound n c μ t r X U Λ x hU hΛ ht hx, ?_⟩
  · intro i j hij
    by_contra w713276
    have key : ∀ a b : Fin r, a < b → x a ≠ x b := by
      intro a b hab heq
      obtain ⟨-, -, k, hk, σ, -, w359668, w307406⟩ := hx b
      have := w467798 (hx a).1 (Nat.mul_pos hk hμ) (w307406 a hab)
      exact w359668 (heq ▸ this)
    rcases lt_or_gt_of_ne w713276 with h | h
    · exact key i j h hij
    · exact key j i h hij.symm
  · intro k hk σ hσ w264725
    by_contra w732630
    obtain ⟨w, ⟨w810307, w976717⟩, hw⟩ :=
      w436500 w727006 hU hσ w732630 (fun w hw => hw.1) hvol
    have hnext : Chain (r + 1) := by
      refine ⟨fun i => if h : (i : ℕ) < r then x ⟨i, h⟩ else w, fun i => ?_⟩
      by_cases hi : (i : ℕ) < r
      · obtain ⟨hm, hj, k', hk', σ', hσ', w713276, w307406⟩ := hx ⟨i, hi⟩
        simp only [hi, ↓reduceDIte]
        refine ⟨hm, hj, k', hk', σ', hσ', w713276, fun j hj => ?_⟩
        have hji : (j : ℕ) < i := hj
        have w693883 : (j : ℕ) < r := hji.trans hi
        simp only [w693883, ↓reduceDIte]
        exact w307406 ⟨j, w693883⟩ hji
      · simp only [hi, ↓reduceDIte]
        refine ⟨w810307, w976717, k, hk, σ, hσ, hw, fun j hj => ?_⟩
        have w693883 : (j : ℕ) < r := lt_of_lt_of_le hj (Nat.lt_succ_iff.mp i.isLt)
        simp only [w693883, ↓reduceDIte]
        exact w264725 ⟨j, w693883⟩
    exact Nat.findGreatest_is_greatest (w350856 ▸ Nat.lt_succ_self r) (hle _ hnext) hnext

end w439130.w705092.Core
