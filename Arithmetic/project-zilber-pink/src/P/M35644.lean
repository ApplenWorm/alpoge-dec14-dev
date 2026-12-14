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
theorem w372066 (g : w354531 v642603) (y : A.M.F) (a : ℝ) : (A.v481252 g y).step a = (A.act.hom g).app Unit (y.step a) :=
  rfl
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
theorem w136304 (g : w354531 v642603) (y : A.M.F) (c : ℝ) : A.v481252 g (y.v933416 c) = (A.v481252 g y).v933416 c :=
  w560912.ext rfl
theorem w882102 (g : w354531 v642603) (y : A.M.F) : (A.v481252 g y).v463997 = y.v463997 := by
  unfold v481252 w322504.w842033; exact w560912.w274516 _ _ _ y
theorem w808764 (g : w354531 v642603) (y z : A.M.F) : w530770 (A.v481252 g y) (A.v481252 g z) = w530770 y z :=
  w322504.w948989 _ _ y z
def v160903 : Set (A.M.Sub Unit) := {U | ∃ x a, w142571.v818032 x ∧ U = (A.F x).step a}
def v968609 {ι : Type} [Fintype ι] (S : A.M.Sub ι) : Prop := v747052.v968609 A.v160903 ι S
theorem w646749 : A.F w142571.v665726 = 0 := (w159699.v075138 A.mass w982588 A.chain).1
theorem w558743 : ⊤ ∈ A.v160903 :=
  ⟨_, 0, ⟨∅, w142571.w413883⟩, by simp [A.w646749, w560912.w767154]⟩
theorem w440099 : ⊥ ∈ A.v160903 :=
  ⟨_, 1, ⟨∅, w142571.w413883⟩, by simp [A.w646749, w560912.w767154]⟩
private theorem w365908 {𝒰 𝒰' : Set (A.M.Sub Unit)} (φ : A.M.tov747052.Hom A.M.tov747052)
    (h : ∀ U ∈ 𝒰, φ.app Unit U ∈ 𝒰')
    {ι : Type} [Fintype ι] {S : A.M.Sub ι} (hS : v747052.v968609 𝒰 ι S) : v747052.v968609 𝒰' ι (φ.app ι S) := by
  induction hS with
  | gen hU => exact .gen (h _ hU)
  | bot => rw [v747052.Hom.w696044]; exact .bot _
  | inf _ _ a b => rw [v747052.Hom.w102243]; exact a.inf b
  | sup _ _ a b => rw [v747052.Hom.w107827]; exact a.sup b
  | map t _ a => rw [v747052.Hom.w169061]; exact a.map t
  | comap t _ a => rw [v747052.Hom.w884161]; exact a.comap t
theorem v968609.v089970 {A : w058570 K} {ι : Type} [Fintype ι] {S : A.M.Sub ι} (h : A.v968609 S) (g : w354531 v642603) :
    A.v968609 ((A.act.hom g).app ι S) :=
  w365908 A (𝒰 := A.v160903) (𝒰' := A.v160903) _
    (fun _ ⟨x, a, hx, e⟩ => ⟨_, a, hx.move g.2, by rw [e]; exact A.w844495 g x a hx⟩) h
private abbrev w215091 (I : Finset v642603) {ι : Type} [Fintype ι] (S : A.M.Sub ι) : Prop :=
  v747052.v968609 (w127576 w142571.v818032 A.F I) ι S
private theorem w215091.mono {A : w058570 K} {I J : Finset v642603} {ι : Type} [Fintype ι] {S : A.M.Sub ι}
    (h : A.w215091 I S) (le : I ⊆ J) : A.w215091 J S :=
  w365908 A (𝒰 := w127576 w142571.v818032 A.F I) (𝒰' := w127576 w142571.v818032 A.F J) (v747052.Hom.v011996 _)
     (fun _ ⟨x, a, hx, hxI, e⟩ => ⟨x, a, hx, hxI.v426630 le, e⟩) h
private theorem v968609.w086469 {A : w058570 K} {ι : Type} [Fintype ι] {S : A.M.Sub ι} (h : A.v968609 S) :
    ∃ I, A.w215091 I S := by
  unfold v968609 at h
  induction h with
  | gen hU => obtain ⟨x, a, ⟨I, hI⟩, e⟩ := hU; exact ⟨I, .gen ⟨x, a, ⟨I, hI⟩, hI, e⟩⟩
  | bot => exact ⟨∅, .bot _⟩
  | inf _ _ a b =>
    obtain ⟨I, a⟩ := a; obtain ⟨J, b⟩ := b
    exact ⟨I ∪ J, v747052.v968609.inf (a.mono Finset.subset_union_left) (b.mono Finset.subset_union_right)⟩
  | sup _ _ a b =>
    obtain ⟨I, a⟩ := a; obtain ⟨J, b⟩ := b
    exact ⟨I ∪ J, v747052.v968609.sup (a.mono Finset.subset_union_left) (b.mono Finset.subset_union_right)⟩
  | map t _ a => obtain ⟨I, a⟩ := a; exact ⟨I, v747052.v968609.map t a⟩
  | comap t _ a => obtain ⟨I, a⟩ := a; exact ⟨I, v747052.v968609.comap t a⟩
theorem w292090 {x : w142571 v642603} (h : x.v818032) : (A.F x).v463997 = 0 ∧ w225675 (A.F x) = x.norm :=
  ((w159699.v075138 A.mass w982588 A.chain).2.1 x h).imp_right And.left
theorem w818045 {x : w142571 v642603} (h : x.v818032) (b : ℝ) : w322504.w553964 ((A.F x).step b) = w228818 x.norm b :=
  ((w159699.v075138 A.mass w982588 A.chain).2.1 x h).2.2.1 b
theorem w478081 {I : Finset v642603} {x x' : w142571 v642603} (h : w142571.w882850 I x x') :
    w530770 (A.F x) (A.F x') = w142571.w401833 I x x' :=
  ((w159699.v075138 A.mass w982588 A.chain).2.2 I x x' ⟨I, h.1⟩ ⟨I, h.2.1⟩ h).1
theorem w914592 {I I' : Finset v642603} {x x' : w142571 v642603} (h : x.w892331 I) (h' : x'.w892331 I')
    (hd : Disjoint I I') : w530770 (A.F x) (A.F x') = 0 := by
  have e := congrArg (w225675 · ^ 2) (A.add I I' x x' h h' hd)
  simp only [w909958, (A.w292090 ⟨_, h.add h' hd⟩).2, (A.w292090 ⟨I, h⟩).2, (A.w292090 ⟨I', h'⟩).2,
    w142571.v057921 h h' hd] at e
  linarith
theorem w562655 (I : Finset v642603) : w560912.w880964 (A.F (w142571.F (w253013 I))) (A.F (w142571.w747705 ⊤ I)) := by
  have e := A.lift 1 I _ (w142571.w566887 le_top)
  rw [NNReal.coe_one, w142571.w892483, A.w646749, one_smul] at e
  exact e.symm
theorem w096182 {I I' : Finset v642603} {x x' : w142571 v642603} (h : x.w892331 I) (h' : x'.w892331 I')
    (hd : Disjoint I I') : w560912.w746031 (A.F (w142571.F (w253013 I))) (A.F (w142571.w747705 ⊤ I)) (A.F (x.add x')) := by
  rw [(A.w562655 I).w083920, A.add I I' x x' h h' hd]
  have c := h.w628933 (ϱ := 0) (w457498 := 0) le_rfl le_rfl
  rw [h.v038501] at c
  refine w478944.box (A.w562655 I) ?_ ?_
  · show w530770 _ _ + w530770 _ _ = 0
    rw [A.w478081 c.2.1, A.w478081 c.2.2, w142571.w367426 I x, w142571.w367426 I x,
      w142571.w074446 h, add_neg_cancel]
  · show w530770 _ _ + w530770 _ _ = 0
    rw [A.w914592 h' c.2.1.2.1 hd.symm, A.w914592 h' c.2.2.2.1 hd.symm, add_zero]
private theorem w850420 {I : Finset v642603} {Y Y' : v973332 v642603} (h : Y.w662836 I) (le : Y ≤ Y') :
    dist (A.F (w142571.F Y)) (A.F (w142571.F Y')) ^ 2 = w536605 I Y - w536605 I Y' := by
  have c := w142571.w617725 h le
  have c₁ := w142571.w617725 h le_rfl
  have c₂ := w142571.w617725 (h.trans le) le_rfl
  rw [v758105, ← w206583, ← w206583, A.w478081 c.1, A.w478081 c₁.1, A.w478081 c₂.1, c.2, c₁.2, c₂.2]
  ring
private theorem w150490 {I : Finset v642603} {Y Y' : v973332 v642603} (h : Y.w662836 I) (h' : Y'.w662836 I)
    (e : w536605 I (Y ⊓ Y') = w536605 I Y + w536605 I Y') : w530770 (A.F (w142571.F Y)) (A.F (w142571.F Y')) = 0 := by
  obtain ⟨k, I', hd, e, on⟩ := w946979.w344678 h h' e
  rw [← A.w808764 k, A.w692932 k ⟨I, w142571.w861120 h⟩, A.w692932 k ⟨I, w142571.w861120 h'⟩, w142571.w838187, w142571.w838187, e]
  exact A.w914592 (w142571.w861120 h) (w142571.w861120 on) hd
theorem w153329 {I : Finset v642603} {Y Y' : v973332 v642603} (h : Y.w662836 I) (h' : Y'.w662836 I) :
    dist (A.F (w142571.F Y)) (A.F (w142571.F Y')) ≤
      √(w536605 I (Y ⊓ Y') - w536605 I Y') + √(w536605 I (Y ⊓ Y') - w536605 I Y) := by
  have w512847 : (Y ⊓ Y').w662836 I := le_inf h h'
  calc _ ≤ dist (A.F (w142571.F (Y ⊓ Y'))) (A.F (w142571.F Y)) +
        dist (A.F (w142571.F (Y ⊓ Y'))) (A.F (w142571.F Y')) := dist_triangle_left _ _ _
    _ = _ := by
      rw [← A.w850420 w512847 inf_le_left, ← A.w850420 w512847 inf_le_right, Real.sqrt_sq dist_nonneg,
        Real.sqrt_sq dist_nonneg, add_comm]
theorem w619944 {I : Finset v642603} {Y Y' : v973332 v642603} (h : Y.w662836 I) (h' : Y'.w662836 I)
    (hc : Y ≤ Y' ∨ Y' ≤ Y ∨ w536605 I (Y ⊓ Y') = w536605 I Y + w536605 I Y') :
    dist (A.F (w142571.F Y)) (A.F (w142571.F Y')) ^ 2 = 2 * w536605 I (Y ⊓ Y') - w536605 I Y - w536605 I Y' := by
  rcases hc with le | le | e
  · rw [inf_eq_left.2 le, A.w850420 h le]; ring
  · rw [inf_eq_right.2 le, dist_comm, A.w850420 h' le]; ring
  · rw [v758105, A.w150490 h h' e, e, (A.w292090 ⟨I, w142571.w861120 h⟩).2,
      (A.w292090 ⟨I, w142571.w861120 h'⟩).2, (w142571.w861120 h).v118927,
      (w142571.w861120 h').v118927, (w142571.w617725 h le_rfl).2, (w142571.w617725 h' le_rfl).2]
    ring
private theorem w084357 (prod : w313321 w142571.v818032 A.F) {y : A.M.F} (fin : (Set.range y.step).Finite)
    (w395860 : ∀ a, A.v968609 (y.step a)) (mean : y.v463997 = 0) : ∃ g, dist y (A.v481252 g y) ^ 2 = 2 * w225675 y ^ 2 := by
  have : ∀ U : Set.range y.step, ∃ I, A.w215091 I U.1 := fun ⟨_, a, e⟩ => by subst e; exact (w395860 a).w086469
  choose J w513829 using this
  have := fin.fintype
  obtain ⟨I', g, hd, -, h₁, h₂⟩ := w946979.w596407 (Finset.univ.sup J)
  have hy (a : ℝ) : A.w215091 (Finset.univ.sup J) (y.step a) :=
    (w513829 ⟨_, a, rfl⟩).mono (Finset.le_sup (Finset.mem_univ _))
  have zero (I : Finset v642603) (a : ℝ) : A.w215091 I ((0 : A.M.F).step a) := by
    rw [← A.w646749]; exact .gen ⟨_, a, ⟨∅, w142571.w413883⟩, w142571.w413883, rfl⟩
  have hz' (a : ℝ) : A.w215091 I' ((A.v481252 g y).step a) :=
    A.w365908 (𝒰 := w127576 w142571.v818032 A.F (Finset.univ.sup J)) (𝒰' := w127576 w142571.v818032 A.F I') (A.act.hom g)
      (fun _ ⟨x, b, hx, hxI, e⟩ => ⟨_, b, hx.move g.2, hxI.move h₁ h₂,
      by rw [e]; exact A.w844495 g x b hx⟩) (hy a)
  have := w322504.Indep.w274476 (z := 0) (y' := 0) (w313321.v255836 prod hd) (v747052.w192405 _)
    (v747052.w192405 _) A.mass hy (zero _) (zero _) hz' (by rw [mean, w560912.w745794])
  rw [w360789, w305512] at this
  refine ⟨g, this.trans ?_⟩
  have e : dist 0 (A.v481252 g y) = w225675 y := by rw [dist_comm, ← A.w396783 g]; exact (A.w342734 g).dist_eq y 0
  rw [e]; show w225675 y ^ 2 + w225675 y ^ 2 = _; ring
theorem w197363 (prod : w313321 w142571.v818032 A.F)
    (dense : ∀ S : A.M.Sub Unit, ∀ ε > 0, ∃ S', A.v968609 S' ∧ w919496.v560712 S S' < ε)
    (y : A.M.F) (h : ∀ g : w354531 v642603, A.v481252 g y = y) : y.w219048 = 0 := by
  have hm : w357961.v296260 (A.M.Sub Unit) = 1 := A.mass
  have fix (g : w354531 v642603) : A.v481252 g y.w219048 = y.w219048 := by
    show A.v481252 g (y.v933416 _) = y.v933416 _; rw [w136304, h]
  have D := w560912.w564720 (𝒟 := {S | A.v968609 S}) (.gen A.w558743) (.bot _) (fun _ a _ b => a.sup b) dense
  have key (ε : ℝ) (hε : 0 < ε) : w225675 y.w219048 < 3 * ε := by
    obtain ⟨z, hz, fin, w395860⟩ := Metric.dense_iff.1 D y ε hε
    obtain ⟨g, hg⟩ := A.w084357 (y := z.w219048) prod
      (fin.subset (Set.range_subset_iff.2 fun a => Set.mem_range_self _)) (fun a => w395860 _) (w560912.w432460 hm z)
    have d : dist z.w219048 y.w219048 < ε := (w560912.w473092 hm z y).trans_lt hz
    have e := (A.w342734 g).dist_eq y.w219048 z.w219048
    rw [fix] at e
    have t := dist_triangle z.w219048 y.w219048 (A.v481252 g z.w219048)
    have t' := dist_triangle y.w219048 z.w219048 0
    have n : w225675 z.w219048 ≤ 2 * dist z.w219048 y.w219048 := by
      nlinarith [dist_nonneg (x := z.w219048) (y := A.v481252 g z.w219048), dist_comm y.w219048 z.w219048,
        dist_nonneg (x := z.w219048) (y := 0)]
    linarith [dist_comm y.w219048 z.w219048, (show dist z.w219048 0 = w225675 z.w219048 from rfl),
      (show dist y.w219048 0 = w225675 y.w219048 from rfl)]
  refine w196176.1 (le_antisymm (le_of_forall_pos_lt_add fun ε hε => ?_) dist_nonneg)
  linarith [key (ε / 3) (by positivity)]
end w058570

end w357961
