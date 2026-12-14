module

public import P.M69292
public import P.M95857
import P.M31861

namespace w357961.w534253.w357961.w080701
export _root_.w357961.w080701 (w831518 w550239 w269580)
end w357961.w534253.w357961.w080701
namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace w357961.w534253.w357961.w080701
open _root_.w357961 _root_.w357961.w080701
open w903466 v767560
variable {p : ℕ} [Fact p.Prime] {W : w630197 p} {j : ℕ}
variable [W.IsDense] {D : v873289 W} {η l : ℝ} {G : w583508 W j}

namespace w151609
omit [W.IsDense] in
theorem w516692 {M : w322504.{0} (w702044 p)} (C : Finset (OnePoint (ZMod p)))
    (z : OnePoint (ZMod p) → M.F) (s) (u : M.F) : ∑ v ∈ C, w530770 (z v) u ≤ w530770 (v812354 p C z s) u := by
  simpa only [v812354, Finset.sum_map, Function.leftInverse_invFun (v343061 (K := w702044 p) p).injective _] using
    w269580 p (C.map (v343061 p)) (fun v => z (Function.invFun (v343061 p) v)) (v343061 p s) u
omit [W.IsDense] in
theorem w222595 (v : OnePoint (ZMod p)) :
    w990774 p (Finsupp.single 0 1) (Finsupp.single 1 1) v ≠ 0 := by
  intro e
  cases v with
  | infty => simpa [w990774] using DFunLike.congr_fun e 1
  | coe s => simpa [w990774] using DFunLike.congr_fun e 0
omit [W.IsDense] in
theorem w577341 {M : w322504.{0} (w702044 p)} (B : w052702 p M) (c : ℝ≥0) :
    B.w822224 c = w225675 (v812354 p Finset.univ
      (fun v => B.F (c • 1) (w990774 p (Finsupp.single 0 1) (Finsupp.single 1 1) v))
      OnePoint.infty) ^ 2 := by
  rw [w052702.w822224, w191077.w996528 _ fun v _ =>
    (B.w306921 (show w485894 p 1 from w485894.const 1) c (w222595 v)).symm]
omit [W.IsDense] in
theorem w988908 : w369767 (v908891 (w864189 (v663444 0 : w617383 p j)) (w864189 (v663444 1 : w617383 p j))) :=
  w063112.w523873 (w407738 (1 : w234091 p j) Fin.valEmbedding)
    (piFinTwoEquiv fun _ => ZMod (p ^ (j + 1)))
theorem w503833 (c : ℝ≥0) {γ : ℝ → ℝ≥0} (hγ : w485894 p γ) {L : w131897 → ZMod (p ^ (j + 1))}
    (hL : w369767 L) :
    v201174 D η l j c (c • γ) L = c • v201174 D η l j 1 γ L := by
  have hp := w935758 (η := η) (l := l) (j := j) (ϱ := 1) hγ
  rw [v201174, v201174, ← (w625531 hp hp c hL).2.1]
  congr 1
  funext i μ
  simp only [w662315, Pi.add_apply, Pi.smul_apply, Pi.mul_apply, smul_eq_mul]
  split_ifs <;> simp [mul_add, mul_assoc]
def w181664 (G : w583508 W j) (c : ℝ≥0) : OnePoint (ZMod p) → W.M.F :=
  w501155 (fun L => c • w419586 G L) (fun L => c • G.up (j + 1) L) (w864189 (v663444 0)) (w864189 (v663444 1))

omit [W.IsDense] in
theorem w545895 (c : ℝ≥0) (v : OnePoint (ZMod p)) :
    w181664 G c v = c • w419586 G (w864189 (w028630 j v)) ⊞₂ c • G.up (j + 1) (w864189 (w050773 j v)) := by
  rw [w072521, w876780]
  rfl
variable (h : w478944 p η l) (hG : w767388 D η l j G)
include h hG

theorem w709763 (c : ℝ≥0) : w225675 (v812354 p Finset.univ (w181664 G c) OnePoint.infty) ^ 2 ≤
    2 * ((Finset.univ : Finset (OnePoint (ZMod p))).card * c) ^ 2 * (j * v489123 η) +
      (D.B w509575).w822224 c := by
  have one : w485894 p (1 : ℝ → ℝ≥0) := w485894.const 1
  have w131407 : ∀ {Ξ x y : W.M.F}, w623087 Ξ x y → w623087 Ξ (c • x) (c • y) := fun e => by
    rw [w623087, w550239, show w831518 _ _ _ = 0 from e, mul_zero]
  refine (w497352 h (one.smul c)
    (fun g E hE => by beta_reduce; rw [smul_comm, (hG.w628497 h).eqv g E hE])
    (fun g E hE => by beta_reduce; rw [smul_comm, (w907751 h hG).eqv g E hE])
    (fun L hL => by rw [w503833 c one hL]; exact w131407 (hG.w368337 h hL).1) (fun L hL => by
      have e := w503833 (D := D) (η := η) (l := l) c (show w485894 p 0 from w485894.const 0) hL
      rw [_root_.smul_zero] at e
      exact e ▸ w131407 (hG.w368337 h hL).2) w988908 _ _).1.trans (add_le_add le_rfl (le_of_eq ?_))
  rw [w577341,
    (w047797 _).choose_spec.2.2 _ (D.B w509575) _ _ (w598981 zero_ne_one) _ (one.smul c),
    D.w470404, D.w288990 (le_trans (by norm_num) h.w868376)]
theorem w083457 (g : w234091 p j) (i : ℕ) (c : ℝ≥0) :
    w160238 G g (Finsupp.single i c) (c • w419586 G (w864189 (v099498 g i))) ∧
    w160238 G g (Finsupp.single i c) (c • G.up (j + 1) (w864189 (v099498 g i))) := by
  rw [← (by simp : (c : ℝ) • Finsupp.single i (1 : ℝ) = Finsupp.single i (c : ℝ))]
  constructor <;> refine w160238.smul h hG ?_ c
  · simpa using w800500 h hG g i (hG.w628497 h).eqv (ϱ := 1) (by simpa using hG.w310133 h)
      (by simpa using fun _ hL => (hG.w351929 h hL).1)
  · simpa using w800500 h hG g i (w907751 h hG).eqv (ϱ := 1)
      (by simpa using (hG.w649889 h j.le_succ).2.2.1)
      (by simpa [w206583] using fun L (hL : w369767 L) =>
        hG.w803044 h (hL.comp (w884073 j.le_succ)))
theorem w880290 (c : ℝ≥0) (v : OnePoint (ZMod p)) :
    w160238 G 1 (Finsupp.single 0 (c : ℝ) + Finsupp.single 1 (c : ℝ)) (w181664 G c v) := by
  obtain ⟨g, h0, h1, hs⟩ := w463154 (j := j) v
  have hu := (w083457 h hG g 0 c).1.box h hG (w083457 h hG g 1 c).2
  rw [h0, h1, ← w545895] at hu
  refine hu.congr h hG (w302057 h hG g 1 {0, 1} {0, 1} hs c _ _ ?_ ?_) <;>
    intro i <;> rcases i with _ | _ | i <;> simp [Finsupp.single_apply] <;> omega
end w151609

namespace w787681
variable (O : w787681 D η l G) (h : w478944 p η l) (hG : w767388 D η l j G)
open w151609
include h hG

omit h hG [W.IsDense] in
def w620349 (c : ℝ≥0) (v : OnePoint (ZMod p)) : O.T.N.F := c • (O.G' (w050773 j v) ⊞₂ O.G' (w028630 j v))

private theorem w426515 (c : ℝ≥0) (v : OnePoint (ZMod p)) : O.w620349 c v = c • O.w779923 (w071100 G 2) := by
  obtain ⟨g, h0, h1, hs⟩ := w463154 (j := j) v
  rw [w620349, ← h0, ← h1, w658576, ← O.T.w827884, ← O.T.w827884, ← (w526243 h hG O.T
      (subset_closure ⟨_, (w083457 h hG g 1 c).2⟩)
      (subset_closure ⟨_, (w083457 h hG g 0 c).2⟩)).2.1,
    ← w658576, O.T.w827884, w661912, w071100, (by decide : Finset.range 2 = {0, 1}),
    w019895 h hG 1 g _ _ hs.symm, w151294,
    w158449 g (i := 0) (by simp) fun l => w891702 h hG (w479567 g l),
    Finset.erase_insert (by simp), w703576.w068635]

theorem w648531 (c : ℝ≥0) (v : OnePoint (ZMod p)) : O.Z.w543273 (O.w620349 c v) ∧ O.w779923 (w181664 G c v) =
    O.Z.F (c • 1) (w990774 p (Finsupp.single 0 1) (Finsupp.single 1 1) v) ⊞₂ O.w620349 c v := by
  obtain ⟨g, h0, h1, -⟩ := w463154 (j := j) v
  have k := fun i => O.w223809 h hG (w479567 g i)
  have one : w485894 p (1 : ℝ → ℝ≥0) := w485894.const 1
  obtain ⟨φ, hφ, w366310⟩ := w261796 (w479567 g 0)
  have cone := O.Z.w338977.cone
  rw [w620349, w545895, ← w197170 (j := j), ← h0, ← h1]
  refine ⟨cone.smul c _ (cone.box _ (k 1) _ (k 0)), ?_⟩
  simp only [(w526243 h hG O.T (subset_closure ⟨_, (w083457 h hG g 0 c).1⟩)
    (subset_closure ⟨_, (w083457 h hG g 1 c).2⟩)).2.1, O.T.w827884, O.w586834 h hG (w479567 g 0),
    O.Z.w306921 one c (w479567 g 0)]
  rw [← w658576, ← w658576]
  exact congrArg _ ((w661912 _ _).trans (((O.Z.w224517 one hφ w366310).w184614 (k 1 _ φ hφ w366310)
    (k 0 _ φ hφ w366310)).symm.trans (w661912 _ _)))
theorem w107413 (c : ℝ≥0) (C : Finset (OnePoint (ZMod p))) (s) :
    2 * (C.card * c) ^ 2 * (j * v489123 η) ≤ w225675 (v812354 p C (O.w620349 c) s) ^ 2 := by
  have hP : j * v489123 η = w225675 (O.w779923 (w071100 G 2)) ^ 2 / 2 := by
    rw [O.w864227, ← w206583, w810805 h hG]
    norm_num
  have lo := w516692 C (O.w620349 c) s (O.w779923 (w071100 G 2))
  simp only [O.w426515 h hG, w126598, w206583, Finset.sum_const, nsmul_eq_mul] at lo
  rw [hP]
  nlinarith [mul_nonneg (mul_nonneg (Nat.cast_nonneg C.card) c.coe_nonneg)
    (sub_nonneg.2 (lo.trans ((le_abs_self _).trans (w248048 _ _)))),
    sq_nonneg (w225675 (v812354 p C (O.w620349 c) s) - C.card * c * w225675 (O.w779923 (w071100 G 2)))]
theorem w169394 (c : ℝ≥0) : O.Z.w822224 c ≤ (D.B w509575).w822224 c := by
  have one : w485894 p (1 : ℝ → ℝ≥0) := w485894.const 1
  have sp := O.Z.w075728 (w598981 zero_ne_one) (one.smul c) Finset.univ
    (O.w620349 c) (fun v _ => (O.w648531 h hG c v).1) OnePoint.infty
  have up := w709763 h hG c
  have e := w687943 h hG O.T Finset.univ (fun v _ => w880290 h hG c v) OnePoint.infty
  rw [← O.w864227] at up
  rw [show O.w779923 (v812354 p Finset.univ (w181664 G c) OnePoint.infty) = _ from e,
    w191077.w996528 _ (fun v _ => (O.w648531 h hG c v).2), sp.1, w909958, sp.2] at up
  rw [w577341]
  linarith [O.w107413 h hG c Finset.univ OnePoint.infty]
theorem v008408 : O.Z.m = w099946 p := by
  rw [← D.w288990 (le_trans (by norm_num) h.w868376), ← D.w470404 w509575]
  refine O.Z.w652058 (D.B w509575) ?_ (O.w169394 h hG)
  have w066881 : (D.B w509575).m.real Set.univ = Real.log p := by
    rw [D.w470404]
    exact D.w550038.2.2
  exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).1
    ((O.w023170 h hG).trans w066881.symm)
end w787681

end w357961.w534253.w357961.w080701
