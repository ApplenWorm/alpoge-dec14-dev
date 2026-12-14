module
public import P.M04735
public import P.M15416
public import P.M30952
import P.M09124

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace w883580
open w357961 w357961.w080701 w903466

section Field
variable {K : Type} [Field K] {W : w058570 K} (c : Core W)

theorem w238167 (u : ℕ → c.W'.M.F) (N : ℕ) :
    c.v133105 (w080701.w502595 u N) = w080701.w502595 (fun i => c.v133105 (u i)) N := by
  induction N with
  | zero => exact c.w272226
  | succ n ih =>
    show c.v133105 (w080701.w502595 u n ⊞₂ u n) = w080701.w502595 (fun i => c.v133105 (u i)) n ⊞₂ c.v133105 (u n)
    rw [c.w046540, ih]

theorem w055006 {σ : Type} (l : List σ) (u : σ → c.W'.M.F) :
    c.v133105 ((l.map u).foldr (· ⊞₂ ·) 0) = (l.map fun i => c.v133105 (u i)).foldr (· ⊞₂ ·) 0 := by
  induction l with
  | nil => exact c.w272226
  | cons a l ih =>
    simp only [List.map_cons, List.foldr_cons]
    rw [c.w046540, ih]

theorem w629060 (u : ℕ → c.W'.M.F) (N : ℕ) : c.v133105 (w080701.w114542 u N) = w114542 (fun i => c.v133105 (u i)) N := by
  unfold w080701.w114542
  rw [c.w460046, w238167]

theorem w544622 {σ : Type} (s : Finset σ) (u : σ → c.W'.M.F) : c.v133105 (w381257 s u) = w381257 s fun i => c.v133105 (u i) := w055006 c s.toList u

theorem w569021 {S : Subgroup w328301} {N : ℕ} (θ : Fin N → S) (u : c.W'.M.F) (i : ℕ) :
    c.v133105 (Lift.w341542 θ u i) = Lift.w341542 θ (c.v133105 u) i := by
  unfold Lift.w341542
  by_cases h : i < N <;> simp [h, c.w436187]

theorem w723287 (S : Subgroup w328301) [Finite S] (u : c.W'.M.F) : c.v133105 (Lift.w123375 S u) = Lift.w123375 S (c.v133105 u) := by
  haveI : Fintype S := Fintype.ofFinite S
  refine eq_of_forall_dist_le fun ε hε => ?_
  obtain ⟨N, hN⟩ := exists_nat_gt (4 * w225675 u ^ 2 / ε ^ 2)
  have w595136 : 0 < N := by
    have : (0 : ℝ) < N := lt_of_le_of_lt (by positivity) hN
    exact_mod_cast this
  have h1 := Lift.w791886 S (u := u) (R := w225675 u) le_rfl w595136
  have h2 := Lift.w791886 S (u := c.v133105 u) (R := w225675 u) (le_of_eq (c.w870966 u u).2) w595136
  have h3 := add_le_add h1 h2
  rw [← Finset.expect_add_distrib] at h3
  obtain ⟨θ, -, hθ⟩ := Finset.exists_le_of_expect_le Finset.univ_nonempty h3
  have hm : c.v133105 (w080701.w114542 (Lift.w341542 θ u) N) = w080701.w114542 (Lift.w341542 θ (c.v133105 u)) N := by
    rw [w629060]
    congr 1
    funext i
    exact w569021 c θ u i
  have hd : dist (c.v133105 (Lift.w123375 S u)) (Lift.w123375 S (c.v133105 u)) ≤
      dist (w080701.w114542 (Lift.w341542 θ u) N) (Lift.w123375 S u) +
        dist (w080701.w114542 (Lift.w341542 θ (c.v133105 u)) N) (Lift.w123375 S (c.v133105 u)) := by
    calc _ ≤ dist (c.v133105 (Lift.w123375 S u)) (c.v133105 (w080701.w114542 (Lift.w341542 θ u) N)) +
          dist (c.v133105 (w080701.w114542 (Lift.w341542 θ u) N)) (Lift.w123375 S (c.v133105 u)) := dist_triangle _ _ _
      _ = _ := by rw [c.w188693.dist_eq, dist_comm, hm]
  have w128625 : (0 : ℝ) < N := by exact_mod_cast w595136
  have hb : 4 * w225675 u ^ 2 / N < ε ^ 2 := by
    rw [div_lt_iff₀ w128625]
    rw [div_lt_iff₀ (by positivity)] at hN
    linarith
  have e : 4 * w225675 u ^ 2 / N = 2 * (w225675 u ^ 2 / N + w225675 u ^ 2 / N) := by ring
  set a := dist (w080701.w114542 (Lift.w341542 θ u) N) (Lift.w123375 S u)
  set b := dist (w080701.w114542 (Lift.w341542 θ (c.v133105 u)) N) (Lift.w123375 S (c.v133105 u))
  have ha : 0 ≤ a := dist_nonneg
  have hb' : 0 ≤ b := dist_nonneg
  have hab : a ^ 2 + b ^ 2 ≤ w225675 u ^ 2 / N + w225675 u ^ 2 / N := hθ
  have hsq : (a + b) ^ 2 < ε ^ 2 := by nlinarith [sq_nonneg (a - b)]
  have hle : a + b ≤ ε := by nlinarith
  linarith

theorem w857538 {Γ : Type} {Z : w131897 → Γ} (w512847 : Loc Z) (u : c.W'.M.F) : c.v133105 (w831599 Z u) = w831599 Z (c.v133105 u) := by
  refine eq_of_forall_dist_le fun ε hε => ?_
  obtain ⟨I, h1, h2⟩ :=
    ((Lift.w933342 w512847 u (half_pos hε)).and (Lift.w933342 w512847 (c.v133105 u) (half_pos hε))).exists
  haveI := Lift.w107745 Z I
  calc dist (c.v133105 (w831599 Z u)) (w831599 Z (c.v133105 u))
      ≤ dist (c.v133105 (w831599 Z u)) (c.v133105 (Lift.w123375 (Lift.w790105 Z I) u)) +
          dist (c.v133105 (Lift.w123375 (Lift.w790105 Z I) u)) (w831599 Z (c.v133105 u)) := dist_triangle _ _ _
    _ = dist (Lift.w123375 (Lift.w790105 Z I) u) (w831599 Z u) +
          dist (Lift.w123375 (Lift.w790105 Z I) (c.v133105 u)) (w831599 Z (c.v133105 u)) := by
        rw [c.w188693.dist_eq, dist_comm, w723287]
    _ ≤ ε / 2 + ε / 2 := add_le_add h1 h2
    _ = ε := by ring

theorem w286544 (u : c.W'.M.F) : c.v133105 (w962033 u) = w962033 (c.v133105 u) := by
  have w512847 : Loc (fun _ : w131897 => ()) := ⟨∅, fun _ _ _ => rfl⟩
  rw [← w487753 () u, ← w487753 () (c.v133105 u)]
  exact w857538 c w512847 u

theorem w847150 (I : Finset v642603) : c.v133105 (w457746 c.W' I) = w457746 W I := by
  show w322504.w842033 c.φ (c.w553964 Unit) (c.W'.F (w142571.w747705 ⊤ I)) = W.F (w142571.w747705 ⊤ I)
  exact c.F _ (w497121 I)

end Field

section Char
variable {p : ℕ} [Fact p.Prime] {W : w630197 p} (c : Core W)

theorem w233226 {k : ℕ} (e : Fin k → ℤ) (he : Function.Injective fun i => (e i : AlgebraicClosure (ZMod p)))
    (z : Fin k → c.W'.M.F) (s : ℤ) : c.v133105 (w512847 p e z s) = w512847 p e (fun v => c.v133105 (z v)) s := (w342852 p he c.φ (c.w553964 Unit) z s).symm

end Char

end w883580
