module

public import P.M66966
public import P.M86220

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace w357961.w080701.w564828
open w903466 v767560 w904492 v287062
variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime]
variable {M : w322504.{0} K} {a : w696799 (w921064 p) M}

theorem w612760 : Fintype.card (OnePoint (ZMod p)) = p + 1 := by
  have h : Fintype.card (Option (ZMod p)) = p + 1 := by rw [Fintype.card_option, ZMod.card p]
  exact h

theorem w513454 : (2 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).two_le

theorem w112494 (s t : OnePoint (ZMod p)) : ∃ u, s ≠ u ∧ t ≠ u := by
  classical
  have h : ({s, t} : Finset (OnePoint (ZMod p))).card < (Finset.univ : Finset (OnePoint (ZMod p))).card := by
    have := (Fact.out : p.Prime).two_le
    have := Finset.card_le_two (a := s) (b := t)
    rw [Finset.card_univ, w612760]
    omega
  obtain ⟨u, -, hu⟩ := Finset.exists_mem_notMem_of_card_lt_card h
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hu
  exact ⟨u, Ne.symm hu.1, Ne.symm hu.2⟩

theorem w367020 (s : OnePoint (ZMod p)) : ∃ t u, s ≠ t ∧ s ≠ u ∧ t ≠ u := by
  obtain ⟨t, ht, -⟩ := w112494 s s
  obtain ⟨u, hu, hu'⟩ := w112494 s t
  exact ⟨t, u, ht, hu, hu'⟩

theorem w572821 (x : ℝ) : ∑ _s : OnePoint (ZMod p), x = (p + 1) * x := by
  rw [Finset.sum_const, Finset.card_univ, w612760, nsmul_eq_mul]
  push_cast
  rfl

variable {X Y Z L : v287062 a}

theorem w902473 (X Y : v287062 a) : w087324 X Y = w087324 Y X := w044525 _ _

theorem w642132 (s t : ℝ≥0) (X Y : v287062 a) : w087324 (s • X) (t • Y) = s * t * w087324 X Y := w335579 _ _ _ _

theorem w286814 (s : ℝ≥0) (X Y : v287062 a) : w087324 (s • X) Y = s * w087324 X Y := w126598 _ _ _

theorem w659325 (t : ℝ≥0) (X Y : v287062 a) : w087324 X (t • Y) = t * w087324 X Y := w659468 _ _ _

theorem w946482 (X : v287062 a) : w087324 X X = w225675 (X.f 0) ^ 2 := w206583 _

theorem w277874 (h : v874542 X Y) (s) : w530770 (X.w803705 s) (Y.w803705 s) = w087324 X Y / 2 := by
  classical
  rw [h.w320822, ite_eq_left rfl]

theorem w973705 (h : v874542 X Y) {s t} (hst : s ≠ t) : w530770 (X.w803705 s) (Y.w803705 t) = -w087324 X Y / 2 := by
  classical
  rw [h.w320822, ite_eq_right hst]

theorem w220196 (X : v287062 a) (s) : w225675 (X.w803705 s) ^ 2 = w087324 X X / 2 := by
  rw [← w206583, w277874 X.w863753]

theorem w623530 (h : v874542 X Y) {s t} (hst : s ≠ t) : w478944 (Y.w803705 s) (Y.w803705 t) (X.w803705 s) :=
  ((Y.w447189 hst).w584887 _).1 (h.w781298 hst).1

theorem w387022 (h : v874542 X Y) (s) :
    dist (X.w803705 s) (Y.w803705 s) ^ 2 = (w087324 X X + w087324 Y Y - 2 * w087324 X Y) / 2 := by
  rw [v758105, w220196, w220196, w277874 h]
  ring

theorem w523684 (h : v874542 X Y) (s t) : dist (X.w803705 s) (Y.w803705 s) = dist (X.w803705 t) (Y.w803705 t) := by
  rw [← sq_eq_sq₀ dist_nonneg dist_nonneg, w387022 h, w387022 h]

variable [Algebra (ZMod p) K]

def w501155 (X : v287062 a) (v : OnePoint K) : M.F := X.w803705 (Function.invFun (v343061 p) v)

theorem w495023 (X : v287062 a) (s) : w501155 X (v343061 p s) = X.w803705 s := by
  rw [w501155, Function.leftInverse_invFun (v343061 p).injective]

variable [Infinite K] [CharP K p] [PerfectRing K p]

def w482450 (X : v287062 a) : w250134 p M := v090231 p (Finset.univ.map (v343061 p)) (w501155 X)

def v957260 (X : v287062 a) (η : w250134 p M) : ℝ := w628217.w943908 (Finset.univ.map (v343061 p)) (w501155 X) η

theorem w445574 (X : v287062 a) (η : w250134 p M) : v957260 X η = ∑ s, w628217.v748064 (v343061 p s) (X.w803705 s) η - η.v201174 := by
  simp only [v957260, w628217.w943908, Finset.sum_map, w495023]

theorem w406790 (X : v287062 a) (t) : (w482450 X).v892529 t = X.star 1 t := by
  simp only [w482450, w865830, v287062.star, w590955, _root_.one_smul]
  rfl

theorem w496714 (X : v287062 a) : w225675 (w482450 X) = X.S := by
  rw [S, ← w406790, w628217.w528274]

theorem w580493 (X : v287062 a) : w628217.w421156 (Finset.univ.map (v343061 p)) (w501155 X) (w482450 X) := w518792 p _ _

theorem w242273 (X : v287062 a) {η : w250134 p M} (h : η.w106031) : v957260 X η ≤ w530770 η (w482450 X) := (w580493 X).le η h

theorem w367379 (X : v287062 a) : v957260 X (w482450 X) = X.S ^ 2 := by
  rw [← w496714]; exact (w580493 X).eq

theorem v888235 {R : v287062 a} (h : v874542 X R) : X.S ^ 2 - R.S ^ 2 - 2 * (v957260 X (w482450 R) - v957260 R (w482450 R)) ≤
    2 * ((p + 1) * dist (X.w803705 OnePoint.infty) (R.w803705 OnePoint.infty)) ^ 2 := by
  have h₁ := ((w580493 R).v888235 (w580493 X)).2
  have h₂ : ∑ v ∈ Finset.univ.map (v343061 p), dist (w501155 R v) (w501155 X v) =
      (p + 1) * dist (X.w803705 OnePoint.infty) (R.w803705 OnePoint.infty) := by
    simp only [Finset.sum_map, w495023]
    rw [← w572821]
    exact Finset.sum_congr rfl fun s _ => by rw [dist_comm, w523684 h]
  rwa [h₂, w496714, w496714] at h₁

end w357961.w080701.w564828
