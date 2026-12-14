module

public import P.M57972
public import P.M81604
public import P.M74278
public import P.M34042
import P.M93192
import P.M65763

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w357961.w080701
open w903466 v767560 w904492 Matrix
variable {K : Type} [Field K] {M : w322504.{0} K} (p : ℕ) [Fact p.Prime] [CharP K p] [Algebra (ZMod p) K]
  [IsAlgClosed K]

theorem w182691.w178421 {L : OnePoint K → w559729 M} (hL : w182691 p L) (ha : w471880 p L) (j : ℕ) :
    ∃ S : w366606 M, (∀ y, w105516 L y → ∀ a, S.v240138 (y.step a)) ∧
      ∀ s, dist (((p : ℝ≥0) ^ j)⁻¹ • S.w132972 (v343061 p s)) (L (v343061 p s)) ≤ 3 / 2 * √M.v296260 / p ^ j :=
  w280853.w178421 p hL ha j

private theorem w663057 (S : w366606 M) : w280853.w648293 p S.w132972 {y | ∀ a, S.v240138 (y.step a)} :=
  ⟨S.w133974 p, fun _ hy _ _ ne => have ne' := (v343061 p).injective.ne ne
    (S.w851543 ne').w083920.1 fun a => S.w392548 (hy a) ne'⟩

private theorem w135942 {L : OnePoint K → w559729 M} (hL : w182691 p L) (ha : w471880 p L) :
    w280853.w648293 p L {y | w105516 L y} := by
  refine .w425068 fun ε hε => ?_
  have one_lt : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have lim := (tendsto_pow_atTop_atTop_of_one_lt one_lt).const_div_atTop (3 / 2 * √M.v296260)
  obtain ⟨j, hj⟩ := (lim.eventually_le_const hε).exists
  obtain ⟨S, w050415, w305471⟩ := hL.w178421 p ha j
  exact (((w663057 p S).mono w050415).v327982 j).approx fun s => (w305471 s).trans hj

private theorem w430727 (hM : M.v296260 = 1) {L : OnePoint K → w559729 M} (hL : w182691 p L) :
    w280853.w648293 p L {y | w105516 L y} := by
  refine .w425068 fun ε hε => ?_
  obtain ⟨M', φ, hφ, L', hL', ha, w305471, w403448⟩ := hL.w044003 p hM hε
  have w261164 : w280853.w648293 p L' (w322504.w842033 φ hφ '' {y | w105516 L y}) :=
    (w135942 p hL' ha).mono (Set.forall_mem_image.2 w403448)
  exact (w261164.approx (L := fun v => w322504.w842033 φ hφ (L v)) w305471).w212012

theorem w332306 (hM : M.v296260 = 1) {L : OnePoint K → w559729 M} (hL : w182691 p L) (C : Finset (OnePoint (ZMod p)))
    (y : OnePoint K → w559729 M) (hy : ∀ v ∈ C, w105516 L (y (v343061 p v))) (ω : OnePoint (ZMod p) → ℝ≥0)
    (w : OnePoint K → ℝ≥0) (hw : ∀ v ∈ C, w (v343061 p v) = ω v) (s : OnePoint (ZMod p)) :
    w926984 p (C.map (v343061 p)) (fun v => w v • L v ⊞₂ y v) (v343061 p s) =
      w322081 C ω • L (v343061 p (w827764 C ω s)) ⊞₂ w926984 p (C.map (v343061 p)) y (v343061 p s) :=
  (w430727 p hM hL).fibre C y hy ω w hw s
end w357961.w080701
