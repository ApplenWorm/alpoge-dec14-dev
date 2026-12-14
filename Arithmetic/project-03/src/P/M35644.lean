module

public import P.M17294
public import P.M53727
public import P.M69452
public import P.M09732
public import P.M19020
import P.M78255
import P.M01681
import P.M88122
import P.M26432

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w357961
open w903466 v767560
set_option warn.classDefReducibility false
universe u

structure w058570 (K : Type) [Field K] where
  M : w322504.{0} K
  mass : M.v296260 = 1
  F : w142571 v642603 → M.F
  act : v747052.w696799 (w354531 v642603) M.tov747052
  w610832 : ∀ g ι [Fintype ι] (S : M.Sub ι), w322504.w553964 (M := M) ((act.hom g).app ι S) = w322504.w553964 S
  w844495 : ∀ (g : w354531 v642603) (x : w142571 v642603) a, x.v818032 → (act.hom g).app Unit ((F x).step a) = (F (x.move g.1)).step a
  chain : w159699 w142571.v818032 F
  normal : ∀ x x' : w142571 v642603, x.v818032 → x'.v818032 → ∃ p q r, ∀ a b,
    w322504.w553964 (M := M) ((F x).step a ⊓ (F x').step b) = w585380 p q r a b
  scale : ∀ (ξ : ℝ≥0) (x : w142571 v642603), ξ ≠ 0 → x.v818032 → F (x.v563462 ξ) = ξ • F x
  add : ∀ I I' (x x' : w142571 v642603), x.w892331 I → x'.w892331 I' → Disjoint I I' → F (x.add x') = F x ⊞₂ F x'
  lift : ∀ (ϱ : ℝ≥0) I (x : w142571 v642603), x.w892331 I → F (x.lift ϱ I) = (ϱ • F (w142571.F (w253013 I))) ⊞₂ F x
  w453896 : ∀ (ϱ : ℝ≥0) I (x x' : w142571 v642603), x.w892331 I → x'.w892331 I →
    dist (F (x.lift ϱ I)) (F (x'.lift ϱ I)) = dist (F x) (F x')
  power : ∀ {m} (c : w895936 m) {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ K)
    (x : κ → Fin m → w142571 v642603) (a : κ → ℝ), (∀ i j, (x i j).w892331 (c.I j)) →
    w322504.w553964 (M := M) (⨆ i, v747052.Sub.v345744 (fun r => v r i) ((F (c.pow (x i))).step (a i))) =
      w322504.w553964 (M := M) (⨆ i, v747052.Sub.v345744 (fun r => v r i)
        ((F (w142571.w849374 (List.ofFn (x i)))).step (a i)))

namespace w058570
variable {K : Type} [Field K] (A : w058570 K)
def v481252 (g : w354531 v642603) (y : A.M.F) : A.M.F := w322504.w842033 (A.act.hom g) (A.w610832 g Unit) y
theorem w372066 (g : w354531 v642603) (y : A.M.F) (a : ℝ) : (A.v481252 g y).step a = (A.act.hom g).app Unit (y.step a) := rfl
theorem w129485 (y : A.M.F) : A.v481252 1 y = y := w560912.ext (funext fun _ => A.act.one Unit _)
theorem w873907 (g h : w354531 v642603) (y : A.M.F) : A.v481252 (g * h) y = A.v481252 g (A.v481252 h y) :=
  w560912.ext (funext fun _ => A.act.mul g h Unit _)
instance : MulAction (w354531 v642603) A.M.F where
  smul := A.v481252
  one_smul := A.w129485
  mul_smul := A.w873907
theorem v050755 (g : w354531 v642603) (y : A.M.F) : g • y = A.v481252 g y := rfl
theorem w342734 (g : w354531 v642603) : Isometry (A.v481252 g) := w322504.w483992 _ _
instance : IsIsometricSMul (w354531 v642603) A.M.F := ⟨A.w342734⟩
theorem w692932 (g : w354531 v642603) {x : w142571 v642603} (h : x.v818032) : A.v481252 g (A.F x) = A.F (x.move g.1) :=
  w560912.ext (funext fun a => A.w844495 g x a h)
theorem w396783 (g : w354531 v642603) : A.v481252 g 0 = 0 := w322504.w608777 _ _
theorem w648701 (g : w354531 v642603) (y z : A.M.F) : A.v481252 g (y ⊞₂ z) = A.v481252 g y ⊞₂ A.v481252 g z :=
  w322504.w127528 _ _ y z
theorem w527087 (g : w354531 v642603) (ξ : ℝ≥0) (y : A.M.F) : A.v481252 g (ξ • y) = ξ • A.v481252 g y :=
  w322504.w919229 _ _ ξ y
theorem w136304 (g : w354531 v642603) (y : A.M.F) (c : ℝ) : A.v481252 g (y.v933416 c) = (A.v481252 g y).v933416 c := rfl
theorem w882102 (g : w354531 v642603) (y : A.M.F) : (A.v481252 g y).v463997 = y.v463997 := by
  rw [w560912.v463997, v481252, w322504.w186187, w560912.v463997]
theorem w808764 (g : w354531 v642603) (y z : A.M.F) : w530770 (A.v481252 g y) (A.v481252 g z) = w530770 y z := w322504.w948989 _ _ y z
def v160903 : Set (A.M.Sub Unit) := {U | ∃ x a, w142571.v818032 x ∧ U = (A.F x).step a}
def v968609 {ι : Type} [Fintype ι] (S : A.M.Sub ι) : Prop := v747052.v968609 A.v160903 ι S
theorem w646749 : A.F w142571.v665726 = 0 := (w159699.v075138 A.mass w982588 A.chain).1
theorem w558743 : ⊤ ∈ A.v160903 :=
  ⟨.v665726, 0, w982588.zero, by rw [A.w646749, w560912.w767154, ite_eq_left le_rfl]⟩
theorem w440099 : ⊥ ∈ A.v160903 :=
  ⟨.v665726, 1, w982588.zero, by rw [A.w646749, w560912.w767154, ite_eq_right one_pos.not_ge]⟩
theorem v968609.v089970 {A : w058570 K} {ι : Type} [Fintype ι] {S : A.M.Sub ι} (h : A.v968609 S) (g : w354531 v642603) :
    A.v968609 ((A.act.hom g).app ι S) :=
  (A.act.hom g).v333374 (𝒰 := A.v160903) (𝒱 := A.v160903)
    (fun _ ⟨x, a, hx, e⟩ => .gen ⟨_, a, hx.move g.2, e ▸ A.w844495 g x a hx⟩) h
theorem w292090 {x : w142571 v642603} (h : x.v818032) : (A.F x).v463997 = 0 ∧ w225675 (A.F x) = x.norm :=
  have facts := (w159699.v075138 A.mass w982588 A.chain).2.1 x h
  ⟨facts.1, facts.2.1⟩
theorem w818045 {x : w142571 v642603} (h : x.v818032) (b : ℝ) : w322504.w553964 ((A.F x).step b) = w228818 x.norm b :=
  ((w159699.v075138 A.mass w982588 A.chain).2.1 x h).2.2.1 b
theorem w478081 {I : Finset v642603} {x x' : w142571 v642603} (h : w142571.w882850 I x x') :
    w530770 (A.F x) (A.F x') = w142571.w401833 I x x' :=
  ((w159699.v075138 A.mass w982588 A.chain).2.2 I x x' ⟨I, h.1⟩ ⟨I, h.2.1⟩ h).1
theorem w914592 {I I' : Finset v642603} {x x' : w142571 v642603} (h : x.w892331 I) (h' : x'.w892331 I')
    (hd : Disjoint I I') : w530770 (A.F x) (A.F x') = 0 := by
  have sum := w909958 (A.F x) (A.F x')
  rw [← A.add I I' x x' h h' hd, (A.w292090 ⟨_, h.add h' hd⟩).2, (A.w292090 ⟨I, h⟩).2, (A.w292090 ⟨I', h'⟩).2,
    w142571.v057921 h h' hd] at sum
  linarith
theorem w562655 (I : Finset v642603) : w560912.w880964 (A.F (w142571.F (w253013 I))) (A.F (w142571.w747705 ⊤ I)) := by
  have lift := A.lift 1 I _ (w142571.w566887 le_top)
  rw [NNReal.coe_one, w142571.w892483, A.w646749, one_smul] at lift
  exact lift.symm
theorem w096182 {I I' : Finset v642603} {x x' : w142571 v642603} (h : x.w892331 I) (h' : x'.w892331 I')
    (hd : Disjoint I I') : w560912.w746031 (A.F (w142571.F (w253013 I))) (A.F (w142571.w747705 ⊤ I)) (A.F (x.add x')) := by
  have top : (w142571.F (w253013 I)).w892331 I := w142571.w861120 le_rfl
  have top' : (w142571.w747705 ⊤ I).w892331 I := w142571.w566887 le_top
  have chain := (h.w628933 le_rfl le_rfl).2
  rw [h.v038501] at chain
  have par : w478944 (A.F (w142571.F (w253013 I))) (A.F (w142571.w747705 ⊤ I)) (A.F x) := by
    rw [w478944, A.w478081 chain.1, A.w478081 chain.2, w142571.w367426 I x (.w747705 ⊤ I), w142571.w074446 h,
      w142571.w367426 I x, add_neg_cancel]
  have par' : w478944 (A.F (w142571.F (w253013 I))) (A.F (w142571.w747705 ⊤ I)) (A.F x') := by
    rw [w478944, A.w914592 h' top hd.symm, A.w914592 h' top' hd.symm, add_zero]
  rw [(A.w562655 I).w083920, A.add I I' x x' h h' hd]
  exact par.box (A.w562655 I) par'
private theorem w967088 {I : Finset v642603} {Y : v973332 v642603} (h : Y.w662836 I) : w225675 (A.F (w142571.F Y)) ^ 2 = w536605 I Y := by
  rw [(A.w292090 ⟨I, w142571.w861120 h⟩).2, (w142571.w861120 h).v118927, (w142571.w617725 h le_rfl).2]
private theorem w850420 {I : Finset v642603} {Y Y' : v973332 v642603} (h : Y.w662836 I) (le : Y ≤ Y') :
    dist (A.F (w142571.F Y)) (A.F (w142571.F Y')) ^ 2 = w536605 I Y - w536605 I Y' := by
  rw [v758105, A.w967088 h, A.w967088 (h.trans le), A.w478081 (w142571.w617725 h le).1,
    (w142571.w617725 h le).2]
  ring
private theorem w150490 {I : Finset v642603} {Y Y' : v973332 v642603} (h : Y.w662836 I) (h' : Y'.w662836 I)
    (e : w536605 I (Y ⊓ Y') = w536605 I Y + w536605 I Y') : w530770 (A.F (w142571.F Y)) (A.F (w142571.F Y')) = 0 := by
  obtain ⟨g, I', hd, keep, on⟩ := w946979.w344678 h h' e
  rw [← A.w808764 g, A.w692932 g ⟨I, w142571.w861120 h⟩, A.w692932 g ⟨I, w142571.w861120 h'⟩, w142571.w838187, w142571.w838187, keep,
    A.w914592 (w142571.w861120 h) (w142571.w861120 on) hd]
theorem w153329 {I : Finset v642603} {Y Y' : v973332 v642603} (h : Y.w662836 I) (h' : Y'.w662836 I) :
    dist (A.F (w142571.F Y)) (A.F (w142571.F Y')) ≤
      √(w536605 I (Y ⊓ Y') - w536605 I Y') + √(w536605 I (Y ⊓ Y') - w536605 I Y) := by
  rw [← A.w850420 (le_inf h h') inf_le_left, ← A.w850420 (le_inf h h') inf_le_right,
    Real.sqrt_sq dist_nonneg, Real.sqrt_sq dist_nonneg, add_comm]
  exact dist_triangle_left _ _ _
theorem w619944 {I : Finset v642603} {Y Y' : v973332 v642603} (h : Y.w662836 I) (h' : Y'.w662836 I)
    (hc : Y ≤ Y' ∨ Y' ≤ Y ∨ w536605 I (Y ⊓ Y') = w536605 I Y + w536605 I Y') :
    dist (A.F (w142571.F Y)) (A.F (w142571.F Y')) ^ 2 = 2 * w536605 I (Y ⊓ Y') - w536605 I Y - w536605 I Y' := by
  rcases hc with le | ge | e
  · rw [A.w850420 h le, inf_eq_left.2 le]
    ring
  · rw [dist_comm, A.w850420 h' ge, inf_eq_right.2 ge]
    ring
  · rw [v758105, A.w967088 h, A.w967088 h', A.w150490 h h' e, e]
    ring
private def w215091 (I : Finset v642603) {ι : Type} [Fintype ι] (S : A.M.Sub ι) : Prop :=
  v747052.v968609 (w127576 w142571.v818032 A.F I) ι S
private theorem w215091.mono {A : w058570 K} {I J : Finset v642603} {ι : Type} [Fintype ι] {S : A.M.Sub ι}
    (h : A.w215091 I S) (le : I ⊆ J) : A.w215091 J S :=
  v747052.v968609.mono (𝒰 := w127576 w142571.v818032 A.F I) (𝒱 := w127576 w142571.v818032 A.F J)
    (fun _ ⟨x, a, hx, on, e⟩ => .gen ⟨x, a, hx, on.v426630 le, e⟩) h
private theorem v968609.w086469 {A : w058570 K} {ι : Type} [Fintype ι] {S : A.M.Sub ι} (h : A.v968609 S) :
    ∃ I, A.w215091 I S := by
  have both : ∀ {ι : Type} [Fintype ι] {S T : A.M.Sub ι}, (∃ I, A.w215091 I S) → (∃ I, A.w215091 I T) →
      ∃ I, A.w215091 I S ∧ A.w215091 I T := fun ⟨I, a⟩ ⟨J, b⟩ =>
    ⟨I ∪ J, a.mono Finset.subset_union_left, b.mono Finset.subset_union_right⟩
  induction h with
  | gen hU =>
    obtain ⟨x, a, ⟨I, on⟩, e⟩ := hU
    exact ⟨I, .gen ⟨x, a, ⟨I, on⟩, on, e⟩⟩
  | bot => exact ⟨∅, .bot _⟩
  | inf _ _ a b => exact (both a b).imp fun _ c => .inf c.1 c.2
  | sup _ _ a b => exact (both a b).imp fun _ c => .sup c.1 c.2
  | map t _ a => exact a.imp fun _ a => .map t a
  | comap t _ a => exact a.imp fun _ a => .comap t a
private theorem w084357 (prod : w313321 w142571.v818032 A.F) {y : A.M.F} (fin : (Set.range y.step).Finite)
    (w395860 : ∀ a, A.v968609 (y.step a)) (mean : y.v463997 = 0) : ∃ g, dist y (A.v481252 g y) ^ 2 = 2 * w225675 y ^ 2 := by
  choose! J w513829 using fun (S : A.M.Sub Unit) (hS : A.v968609 S) => hS.w086469
  obtain ⟨I', g, hd, -, w746456, w566051⟩ := w946979.w596407 (fin.toFinset.biUnion J)
  have on : ∀ a, A.w215091 (fin.toFinset.biUnion J) (y.step a) := fun a =>
    (w513829 _ (w395860 a)).mono (Finset.subset_biUnion_of_mem J (fin.mem_toFinset.2 ⟨a, rfl⟩))
  have w937026 : ∀ a, A.w215091 I' ((A.v481252 g y).step a) := fun a =>
    (A.act.hom g).v333374 (𝒰 := w127576 w142571.v818032 A.F _) (fun _ ⟨x, b, hx, hI, e⟩ =>
      .gen ⟨_, b, hx.move g.2, hI.move w746456 w566051, e ▸ A.w844495 g x b hx⟩) (on a)
  have zero : ∀ I a, A.w215091 I ((0 : A.M.F).step a) := fun I a => by
    rw [w560912.w767154]
    split_ifs
    exacts [v747052.v968609.top _, v747052.v968609.bot _]
  have w278090 := w322504.Indep.w274476 (prod.v255836 hd) (v747052.w192405 _) (v747052.w192405 _) A.mass on (zero _)
    (zero _) w937026 (mean.trans w560912.w745794.symm)
  rw [w360789, w305512, dist_comm 0, ← w225675, ← w225675, ← w206583 (A.v481252 g y), A.w808764, w206583] at w278090
  exact ⟨g, w278090.trans (two_mul _).symm⟩
theorem w197363 (prod : w313321 w142571.v818032 A.F)
    (dense : ∀ S : A.M.Sub Unit, ∀ ε > 0, ∃ S', A.v968609 S' ∧ w919496.v560712 S S' < ε)
    (y : A.M.F) (h : ∀ g : w354531 v642603, A.v481252 g y = y) : y.w219048 = 0 := by
  have mass : w357961.v296260 (A.M.Sub Unit) = 1 := A.mass
  have fix : ∀ g, A.v481252 g y.w219048 = y.w219048 := fun g => by rw [w560912.w219048, A.w136304, h]
  refine w196176.1 (le_antisymm (le_of_forall_pos_le_add fun ε hε => ?_) (w603083 _))
  obtain ⟨z, w305471, fin, w395860⟩ := Metric.dense_iff.1 (w560912.w564720 (𝒟 := {S | v747052.v968609 A.v160903 Unit S})
    (.top _) (.bot _) (fun _ a _ b => a.sup b) dense) y (ε / 3) (by positivity)
  have w040689 : dist z.w219048 y.w219048 ≤ ε / 3 := (w560912.w473092 mass z y).trans (Metric.mem_ball.1 w305471).le
  obtain ⟨g, w278090⟩ := A.w084357 prod (y := z.w219048) (fin.subset fun _ ⟨_, e⟩ => ⟨_, e⟩)
    (fun _ => w395860 _) (w560912.w432460 mass z)
  have close : dist z.w219048 (A.v481252 g z.w219048) ≤ 2 * (ε / 3) := by
    have w043798 : dist (A.v481252 g z.w219048) y.w219048 = dist z.w219048 y.w219048 := by rw [← (A.w342734 g).dist_eq z.w219048, fix]
    linarith [dist_triangle_right z.w219048 (A.v481252 g z.w219048) y.w219048]
  have small : w225675 z.w219048 ≤ dist z.w219048 (A.v481252 g z.w219048) :=
    (abs_le_of_sq_le_sq' (by linarith [sq_nonneg (w225675 z.w219048)]) dist_nonneg).2
  have w395753 := dist_triangle_left y.w219048 0 z.w219048
  simp only [w225675] at small ⊢
  linarith
end w058570

end w357961
