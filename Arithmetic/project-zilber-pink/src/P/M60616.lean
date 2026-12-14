module
public import P.M26352
public import P.M11369

@[expose] public section

noncomputable section
open scoped BigOperators ENNReal
namespace w883580.Field.w682013
open w357961 w357961.w904492

variable {𝔽 : Type} [Field 𝔽] {M : w322504.{0} 𝔽} {T : v556251}

theorem w465843 (b : w621864 M T) (G : v897839 M) {P : ℕ} (hP : P.Prime) (w552858 : T.v001542 P) {K : ℕ}
    (hK : 1 ≤ K) {x : T.Sub Unit} (hx : x ∈ T.L Unit) {φ : ℝ} (hxb : T.v992012 x φ)
    (hφ : 2 * φ ≤ 2 ^ (K + 1)) (v₀ v₁ : ℤ) :
    ∑ j ∈ Finset.range (2 ^ (K - 1)), T.w605439 (b.w199037 (G.fib (v₀ + P * j))) x ≤
      ∑ j ∈ Finset.range (2 ^ (K - 1)), T.w605439 (b.w199037 (G.fib (v₁ + P * j))) x +
        2 ^ (K - 1) * (4 * (K + 1) * G.dg) := by
  classical
  have hE : (0 : ℝ) ≤ 2 ^ (K + 1) := by positivity
  have w563586 : T.o ∈ T.L Unit := by
    have := T.w217317 Unit
    rwa [v556251.w972527] at this
  have w189081 : T.o ∈ T.C Unit := T.w455080 Unit w563586
  have hxC : x ∈ T.C Unit := T.w455080 Unit hx
  have w607361 : T.w857491 (-φ) x ∈ T.L Unit := v556251.w366062 _ hx
  have hon : T.o ≤ T.w857491 (-φ) x := by
    have h1 : T.w857491 (-φ) (T.w857491 φ T.o) ≤ T.w857491 (-φ) x :=
      (v556251.w369498 (-φ) (T.w647272 _ _ w189081) hxC).2 hxb.1
    rwa [← v556251.w571527 _ _ w189081, neg_add_cancel, v556251.w033000 w189081] at h1
  have w425667 : T.w857491 (-φ) x ≤ T.w857491 (-(2 ^ (K + 1))) T.o := by
    have h2 : T.w857491 (-φ) x ≤ T.w857491 (-φ) (T.w857491 (-φ) T.o) :=
      (v556251.w369498 (-φ) hxC (T.w647272 _ _ w189081)).2 hxb.2
    rw [← v556251.w571527 _ _ w189081] at h2
    exact h2.trans (v556251.w884251 (by linarith) w189081)
  have w882716 : T.o ≤ T.w857491 (-(2 ^ (K + 1))) T.o := by
    have h3 := v556251.w884251 (show -(2 : ℝ) ^ (K + 1) ≤ 0 by linarith) w189081
    rwa [v556251.w033000 w189081] at h3
  have key : ∀ j : ℕ, T.w605439 (b.w199037 (G.fib (v₀ + P * j))) x ≤
      T.w605439 (b.w199037 (G.fib (v₁ + P * j))) x +
        v918804 b (T.w857491 (-φ) x) (2 ^ (K + 1)) G (2 ^ (K - 1) + 1) (v₀ + P * j) (2 ^ (K + 1)) +
        v918804 b T.o (2 ^ (K + 1)) G (2 ^ (K - 1) + 1) (v₁ + P * j) (2 ^ (K + 1)) := by
    intro j
    have s₀ := (w599500 b hE w607361 hon w425667 G (2 ^ (K - 1)) (v₀ + P * j)).2
    have s₁ := (w599500 b hE w607361 hon w425667 G (2 ^ (K - 1)) (v₁ + P * j)).1
    have p₀ := v556251.w933950 (b.pure (G.fib (v₀ + P * j))).1 hx φ
    have p₁ := v556251.w933950 (b.pure (G.fib (v₁ + P * j))).1 hx φ
    have r₀ := (b.pure (G.fib (v₀ + P * j))).2
    have r₁ := (b.pure (G.fib (v₁ + P * j))).2
    rw [G.w453610] at r₀ r₁
    rw [r₀] at p₀
    rw [r₁] at p₁
    linarith
  have a₀ := w099672 b hP w552858 hE w607361 hon w425667 G v₀ hK (N := 2 ^ (K - 1) + 1) (Nat.le_succ _)
  have a₁ := w099672 b hP w552858 hE w563586 le_rfl w882716 G v₁ hK (N := 2 ^ (K - 1) + 1) (Nat.le_succ _)
  have hsum := Finset.sum_le_sum fun j (_ : j ∈ Finset.range (2 ^ (K - 1))) => key j
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib] at hsum
  have hsplit : (2 : ℝ) ^ (K - 1) * (4 * (K + 1) * G.dg) =
      2 ^ (K - 1) * (2 * (K + 1) * G.dg) + 2 ^ (K - 1) * (2 * (K + 1) * G.dg) := by ring
  linarith

end w883580.Field.w682013
