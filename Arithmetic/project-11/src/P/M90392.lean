module

public import P.M62245
public import P.M12329
import P.M91656

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace w357961.w080701
open w903466 v767560
variable {p : ℕ} [Fact p.Prime] {W : w630197 p} {j : ℕ}
variable [W.IsDense] {D : v873289 W} {η l : ℝ} {G : w583508 W j}

namespace w151609
omit [W.IsDense] in
theorem w516692 {M : w322504.{0} (w702044 p)} (C : Finset (OnePoint (ZMod p))) (z : OnePoint (ZMod p) → M.F) (s) (u : M.F) :
    ∑ v ∈ C, w530770 (z v) u ≤ w530770 (v812354 p C z s) u := by
  refine le_trans (le_of_eq ?_) (w269580 p _ _ _ u)
  rw [Finset.sum_map]
  exact Finset.sum_congr rfl fun v _ => by rw [Function.leftInverse_invFun (v343061 p).injective v]

omit [W.IsDense] in
theorem w222595 (v : OnePoint (ZMod p)) : w990774 p (Finsupp.single 0 1) (Finsupp.single 1 1) v ≠ 0 := by
  obtain ⟨g, hg, -⟩ := w463154 (j := 0) v
  rw [← w197170 (j := 0), ← hg]
  exact w479567 g 0

omit [W.IsDense] in
theorem w577341 {M : w322504.{0} (w702044 p)} (B : w052702 p M) (c : ℝ≥0) : B.w822224 c = w225675 (v812354 p Finset.univ
    (fun v => B.F (c • 1) (w990774 p (Finsupp.single 0 1) (Finsupp.single 1 1) v)) OnePoint.infty) ^ 2 := by
  have one : w485894 p 1 := w485894.const 1
  simp only [B.w306921 one c (w222595 _), w052702.w822224]

omit [W.IsDense] in
theorem w988908 : w369767 (v908891 (w864189 (v663444 0 : w617383 p j)) (w864189 (v663444 1 : w617383 p j))) :=
  (w407738 (1 : w234091 p j) (Fin.valEmbedding (n := 2))).comp (w546029 (piFinTwoEquiv fun _ => _))

theorem w503833 (c : ℝ≥0) {γ : ℝ → ℝ≥0} (hγ : w485894 p γ) {L : w131897 → ZMod (p ^ (j + 1))} (hL : w369767 L) :
    v201174 D η l j c (c • γ) L = c • v201174 D η l j 1 γ L := by
  have e : w662315 η l j c (c • γ) = c • w662315 η l j 1 γ := by
    funext i μ
    simp only [w662315, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    split_ifs <;> simp [mul_add, mul_assoc]
  rw [v201174, e]
  have w740982 := w935758 (η := η) (l := l) (j := j) (ϱ := 1) hγ
  exact (w625531 w740982 w740982 c hL).2.1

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
    2 * ((Finset.univ : Finset (OnePoint (ZMod p))).card * c) ^ 2 * (j * v489123 η) + (D.B w509575).w822224 c := by
  have one : w485894 p 1 := w485894.const 1
  have eqv : ∀ {x : w583508 W (j + 1)}, Eqv x → Eqv fun L => c • x L := fun hx g L hL => by
    rw [smul_comm, hx g L hL]
  have w305471 : ∀ {Ξ x y : W.M.F}, w623087 Ξ x y → w623087 Ξ (c • x) (c • y) := fun hn => by
    rw [w623087, w550239, hn, mul_zero]
  have zero : ∀ L, w369767 L → v201174 D η l j c 0 L = c • v201174 D η l j 1 0 L := fun L hL => by
    rw [← w503833 (γ := 0) c (w485894.const 0) hL, _root_.smul_zero]
  have := (w497352 (D := D) h (one.smul c) (eqv (hG.w628497 h).eqv) (eqv (w907751 h hG).eqv)
    (fun L hL => w503833 (D := D) c one hL ▸ w305471 (hG.w368337 h hL).1)
    (fun L hL => zero L hL ▸ w305471 (hG.w368337 h hL).2)
    w988908 Finset.univ OnePoint.infty).1
  rwa [w577341, (w047797 _).choose_spec.2.2 _ _ _ _ (w598981 zero_ne_one) _ (one.smul c), D.w470404,
    D.w288990 (by linarith [h.w868376])]

theorem w083457 (g : w234091 p j) (i : ℕ) (c : ℝ≥0) : w160238 G g (Finsupp.single i c) (c • w419586 G (w864189 (v099498 g i))) ∧
    w160238 G g (Finsupp.single i c) (c • G.up (j + 1) (w864189 (v099498 g i))) := by
  have eqv : ∀ {x : w583508 W (j + 1)}, Eqv x → Eqv fun L => c • x L := fun hx g L hL => by
    rw [smul_comm, hx g L hL]
  refine ⟨w800500 h hG g i (eqv (hG.w628497 h).eqv) ((hG.w310133 h).smul c) fun L hL => ?_,
    w800500 h hG g i (eqv (w907751 h hG).eqv) ((hG.w649889 h j.le_succ).2.2.1.smul c) fun L hL => ?_⟩
  · rw [w126598, (hG.w351929 h hL).1]
  · rw [w126598, w206583, w583508.up, hG.w803044 h (hL.comp (w884073 j.le_succ))]

theorem w880290 (c : ℝ≥0) (v : OnePoint (ZMod p)) :
    w160238 G 1 (Finsupp.single 0 (c : ℝ) + Finsupp.single 1 (c : ℝ)) (w181664 G c v) := by
  obtain ⟨g, h₀, h₁, span⟩ := w463154 (j := j) v
  have β : ∀ i, (Finsupp.single 0 (c : ℝ) + Finsupp.single 1 (c : ℝ) : ℕ →₀ ℝ) i =
      if i ∈ ({0, 1} : Finset ℕ) then (c : ℝ) else 0 := fun i => by
    rcases i with _ | _ | i <;> simp
  rw [w545895, ← h₀, ← h₁]
  exact ((w083457 h hG g 0 c).1.box h hG (w083457 h hG g 1 c).2).congr h hG
    (w302057 h hG g 1 _ _ span c _ _ β β)
end w151609

namespace w787681
variable (O : w787681 D η l G) (h : w478944 p η l) (hG : w767388 D η l j G)
open w151609
include h hG

omit h hG [W.IsDense] in
def w620349 (c : ℝ≥0) (v : OnePoint (ZMod p)) : O.T.N.F := c • (O.G' (w050773 j v) ⊞₂ O.G' (w028630 j v))

theorem w648531 (c : ℝ≥0) (v : OnePoint (ZMod p)) : O.Z.w543273 (O.w620349 c v) ∧ O.w779923 (w181664 G c v) =
    O.Z.F (c • 1) (w990774 p (Finsupp.single 0 1) (Finsupp.single 1 1) v) ⊞₂ O.w620349 c v := by
  obtain ⟨g, h₀, h₁, -⟩ := w463154 (j := j) v
  have one : w485894 p 1 := w485894.const 1
  have k₀ := O.w223809 h hG (w479567 g 0)
  have k₁ := O.w223809 h hG (w479567 g 1)
  have cone := O.Z.w338977.cone
  rw [O.Z.w306921 one c (w222595 v), ← w197170 (j := j), w620349, w545895, ← h₀, ← h₁]
  refine ⟨cone.smul c _ (cone.box _ k₁ _ k₀), ?_⟩
  obtain ⟨φ, hφ, hd⟩ := w261796 (w479567 g 0)
  have w224517 := O.Z.w224517 one hφ hd
  rw [w779923, (w526243 h hG O.T (subset_closure ⟨_, (w083457 h hG g 0 c).1⟩)
    (subset_closure ⟨_, (w083457 h hG g 1 c).2⟩)).2.1, O.T.w827884, O.T.w827884, ← w658576, ← w658576]
  congr 1
  rw [w661912, w661912 (O.Z.F _ _),
    w478944.v084743 w224517 ((w224517.w584887 _).1 (k₁ _ φ hφ hd)) ((w224517.w584887 _).1 (k₀ _ φ hφ hd)),
    ← O.w586834 h hG (w479567 g 0)]

theorem w107413 (c : ℝ≥0) (C : Finset (OnePoint (ZMod p))) (s) :
    2 * (C.card * c) ^ 2 * (j * v489123 η) ≤ w225675 (v812354 p C (O.w620349 c) s) ^ 2 := by
  have w899990 : w225675 (O.w779923 (w071100 G 2)) ^ 2 = 2 * (j * v489123 η) := by
    rw [O.w864227, ← w206583, w810805 h hG, Nat.cast_ofNat]
  have w167193 : ∀ a : w617383 p j, w135277 a ≠ 0 → a.support ⊆ Finset.range 2 → j * v489123 η ≤ w530770 (O.w779923 (w071100 G 2)) (O.G' a) :=
    fun a ha ha' => by
      refine le_trans (ge_of_eq ?_) (O.w492002 _ _)
      rw [← w710765 h hG, w145789 h hG bot_le ha ha']
  have w501155 : ∀ v, c * w225675 (O.w779923 (w071100 G 2)) ^ 2 ≤ w530770 (O.w620349 c v) (O.w779923 (w071100 G 2)) := fun v => by
    obtain ⟨g, h₀, h₁, -⟩ := w463154 (j := j) v
    have := w828581 (O.w779923 (w071100 G 2)) (O.G' (w050773 j v)) (O.G' (w028630 j v))
    have := w167193 _ (h₀ ▸ w479567 g 0) (w035451 v).1
    have := w167193 _ (h₁ ▸ w479567 g 1) (w035451 v).2
    rw [w620349, w126598, w044525, w899990]
    exact mul_le_mul_of_nonneg_left (by linarith) c.2
  have pos := (Finset.card_nsmul_le_sum C _ _ fun v _ => w501155 v).trans ((w516692 C _ s _).trans
    ((le_abs_self _).trans (w248048 _ _)))
  rw [mul_right_comm, mul_assoc 2, mul_comm (j * v489123 η), ← mul_assoc, mul_right_comm, ← w899990, mul_comm, ← mul_pow]
  refine pow_le_pow_left₀ (mul_nonneg (by positivity) (w603083 _)) ?_ 2
  rcases (w603083 (O.w779923 (w071100 G 2))).eq_or_lt with e | e
  · rw [← e, mul_zero]
    exact w603083 _
  · refine le_of_mul_le_mul_right ?_ e
    rw [nsmul_eq_mul] at pos
    linarith

theorem w169394 (c : ℝ≥0) : O.Z.w822224 c ≤ (D.B w509575).w822224 c := by
  have one : w485894 p 1 := w485894.const 1
  have le := w709763 h hG c
  obtain ⟨split, w775305⟩ := O.Z.w075728 (w598981 zero_ne_one) (one.smul c) Finset.univ (O.w620349 c)
    (fun v _ => (O.w648531 h hG c v).1) OnePoint.infty
  rw [← O.w864227, w779923, w687943 h hG O.T _ fun v _ => w880290 h hG c v, funext fun v => (O.w648531 h hG c v).2, split,
    w909958, w775305, ← w577341] at le
  linarith [O.w107413 h hG c Finset.univ OnePoint.infty]

theorem v008408 : O.Z.m = w099946 p := by
  rw [← D.w288990 (by linarith [h.w868376]), ← D.w470404 w509575]
  refine O.Z.w652058 _ ?_ (O.w169394 h hG)
  rw [← measureReal_eq_measureReal_iff, O.w023170 h hG, D.w470404, D.w550038.2.2]
end w787681

end w357961.w080701
