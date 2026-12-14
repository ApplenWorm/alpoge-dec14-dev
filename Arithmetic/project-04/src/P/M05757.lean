module

public import P.M37070
public import P.M29062
import P.M65867
import P.M33384
import P.M58294

@[expose] public section

open Filter Topology
open scoped NNReal
noncomputable section
namespace w357961.w080701.w771964
open w903466 v287062
variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] {M N : w322504.{0} K}
variable {a : w696799 (w921064 p) M} {b : w696799 (w921064 p) N} {X Y : v287062 a}

theorem w547964 {G : Type} [Group G] (a : w696799 G M) (g : G) (t : ℝ≥0) (x : M.F) :
    a.w392085 g (t • x) = t • a.w392085 g x := w919229 _ _ t x
theorem w939713 {G : Type} [Group G] (a : w696799 G M) (g : G) (x y : M.F) :
    a.w392085 g (x ⊞₂ y) = a.w392085 g x ⊞₂ a.w392085 g y := w127528 _ _ x y
theorem w499045 {G : Type} [Group G] (a : w696799 G M) (g : G) : Continuous (a.w392085 g) :=
  (w673103 _ _).continuous

theorem w501296 {v : v954643 p} {φ : w042895 p} (hφ : w736061 p φ) (h : φ v ≠ 0) :
    ∃ g : w921064 p, ∀ X : v287062 a, X.F v = a.w392085 g (X.f 0) ∧ X.H φ = a.w392085 g (X.h 0) := by
  obtain ⟨g, w573381, hg⟩ := w763920 hφ h
  refine ⟨g, fun X => ⟨by rw [X.w062493 g _ (v107074 0), w573381], ?_⟩⟩
  rw [X.w985462 g _ (w689043 0), ← X.w524043 _ φ (inv_ne_zero h), ← hg]

theorem w551227 (i : ℕ) : w864331 p i (e p i) ≠ 0 := by simp
theorem w646004 (X : v287062 a) (i : ℕ) : w560912.w880964 (X.f i) (X.h i) := X.w066619 (w689043 i) (w551227 i)
theorem w053063 (h : v874542 X Y) (i j : ℕ) : Y.w628572 i (X.f j) :=
  h.w381038 (w689043 i) (w551227 i) (v107074 j) <|
    (eq_or_ne i j).elim (fun e => .inr ⟨1, by simp [e]⟩) fun e => .inl (by simp [e])
theorem w285221 (h : v874542 X Y) (i j : ℕ) : Y.w628572 i (X.h j) :=
  h.w569088 (w689043 i) (w551227 i) (w689043 j) <|
    (eq_or_ne j i).elim (fun e => .inr ⟨1, by simp [e]⟩) fun e => .inl (by simp [e])
theorem w405275 (h : v874542 X Y) {i j : ℕ} (hij : i ≠ j) : w530770 (X.f i) (Y.h j) = 0 := by
  rw [h.w959880 (w689043 j) (v107074 i), ite_eq_left (by simp [hij.symm])]
theorem w526027 (h : v874542 X Y) {i j : ℕ} (hij : i ≠ j) : w530770 (X.h i) (Y.f j) = 0 := by
  rw [w044525, w405275 h.symm hij.symm]
theorem w167991 (h : v874542 X Y) {i j : ℕ} (hij : i ≠ j) : w530770 (X.f i) (Y.f j) = 0 := by
  have := (w646004 Y j).w860340 (w053063 h j i)
  rw [w405275 h hij] at this
  exact neg_eq_zero.1 this.symm
theorem w708799 (h : v874542 X Y) {i j : ℕ} (hij : i ≠ j) : w530770 (X.h i) (Y.h j) = 0 := by
  rw [(w646004 Y j).w860340 (w285221 h j i), w526027 h hij, neg_zero]

section Two
variable {L : Type*} [w694147 L] {n n' m m' x y : w560912 L} (hn : w560912.w880964 n n') (hm : w560912.w880964 m m')
  (w544947 : w560912.w746031 m m' n) (w733626 : w560912.w746031 n n' x) (ny : w560912.w746031 n n' y) (w382937 : w560912.w746031 m m' x)
  (my : w560912.w746031 m m' y)
include hn hm w544947 w733626 ny w382937 my
theorem w717638 : (n ⊞₂ m) ⊞₂ (x ⊞₂ y) = (n ⊞₂ x) ⊞₂ (m ⊞₂ y) := by
  rw [w661912 n x, w661912 m y, w661912 (n ⊞₂ m),
    w478944.w593003 hn hm (hn.v477196 w733626) (hn.v477196 ny) (hm.v477196 w382937) (hm.v477196 my) (hm.v477196 w544947)]
theorem w156306 (h₁ : w530770 n x = 0) (h₂ : w530770 n y = 0) (h₃ : w530770 m x = 0) (h₄ : w530770 m y = 0) :
    w530770 (n ⊞₂ m) (x ⊞₂ y) = 0 := by
  rw [w044525, hm.w828581 w544947 (hm.w867545 w382937 my), w044525 _ n, w044525 _ m, hn.w772878 w733626 ny,
    hm.w772878 w382937 my, h₁, h₂, h₃, h₄]
  simp
end Two

theorem w087571 (h : v874542 X Y) {u v : v954643 p} {φ : w042895 p} (hφ : w736061 p φ) (hu : φ u ≠ 0) (w573381 : v ≠ 0)
    (h₀ : φ v = 0) : (X.F u ⊞₂ Y.F u) ⊞₂ (X.F v ⊞₂ Y.F v) = (X.F u ⊞₂ X.F v) ⊞₂ (Y.F u ⊞₂ Y.F v) :=
  w717638 (X.w066619 hφ hu) (Y.w066619 hφ hu)
    (h.w381038 hφ hu (fun e => hu (by simp [e])) (.inr ⟨1, (one_smul _ _).symm⟩))
    (X.w863753.w381038 hφ hu w573381 (.inl h₀)) (h.symm.w381038 hφ hu w573381 (.inl h₀)) (h.w381038 hφ hu w573381 (.inl h₀))
    (Y.w863753.w381038 hφ hu w573381 (.inl h₀))
theorem w318015 (h : v874542 X Y) {u : v954643 p} {φ ψ : w042895 p} (hφ : w736061 p φ) (hu : φ u ≠ 0)
    (hψ : w736061 p ψ) (h₀ : ψ u = 0) :
    (X.H φ ⊞₂ Y.H φ) ⊞₂ (X.H ψ ⊞₂ Y.H ψ) = (X.H φ ⊞₂ X.H ψ) ⊞₂ (Y.H φ ⊞₂ Y.H ψ) :=
  w717638 (X.w066619 hφ hu).symm (Y.w066619 hφ hu).symm
    (h.w569088 hφ hu hφ (.inr ⟨1, (one_smul _ _).symm⟩)).symm
    (X.w863753.w569088 hφ hu hψ (.inl h₀)).symm (h.symm.w569088 hφ hu hψ (.inl h₀)).symm
    (h.w569088 hφ hu hψ (.inl h₀)).symm (Y.w863753.w569088 hφ hu hψ (.inl h₀)).symm
theorem w526589 (h : v874542 X Y) {u : v954643 p} {ψ : w042895 p} (hu : u ≠ 0) (hψ : w736061 p ψ) (h₀ : ψ u = 0) :
    (X.F u ⊞₂ Y.F u) ⊞₂ (X.H ψ ⊞₂ Y.H ψ) = (X.F u ⊞₂ X.H ψ) ⊞₂ (Y.F u ⊞₂ Y.H ψ) := by
  obtain ⟨i, hi⟩ := w189006 hu
  have hφ := w689043 (p := p) i
  exact w717638 (X.w066619 hφ hi) (Y.w066619 hφ hi) (h.w381038 hφ hi hu (.inr ⟨1, (one_smul _ _).symm⟩))
    (X.w863753.w569088 hφ hi hψ (.inl h₀)) (h.symm.w569088 hφ hi hψ (.inl h₀)) (h.w569088 hφ hi hψ (.inl h₀))
    (Y.w863753.w569088 hφ hi hψ (.inl h₀))

theorem w991341 (h : v874542 X Y) : dist (X.h 0) (Y.h 0) = dist (X.f 0) (Y.f 0) :=
  X.w224517.v930172 Y.w224517 (w285221 h 0 0) (w053063 h.symm 0 0)

section w976979
variable (d : w202324 a b) (hX : w560912.w880964 (d.w392085 (X.f 0)) (d.w392085 (X.h 0)))
include hX
theorem w958563 {v : v954643 p} {φ : w042895 p} (hφ : w736061 p φ) (h : φ v ≠ 0) :
    w560912.w880964 (d.w392085 (X.F v)) (d.w392085 (X.H φ)) := by
  obtain ⟨g, hg⟩ := w501296 (a := a) hφ h
  rw [(hg X).1, (hg X).2, d.w861383, d.w861383]
  exact (w253856 _ _).2 hX
theorem w814937 {v : v954643 p} {φ : w042895 p} (hφ : w736061 p φ) (h : φ v ≠ 0) {z : M.F}
    (hz : w560912.w746031 (X.F v) (X.H φ) z) : d.w392085 (z ⊞₂ X.F v) = d.w392085 z ⊞₂ d.w392085 (X.F v) :=
  w739792 d.tow976979 (w033369 d.tow976979 (w958563 d hX hφ h) hz).2.1.le
theorem w898253 {v : v954643 p} {φ : w042895 p} (hφ : w736061 p φ) (h : φ v ≠ 0) {z : M.F}
    (hz : w560912.w746031 (X.F v) (X.H φ) z) : d.w392085 (z ⊞₂ X.H φ) = d.w392085 z ⊞₂ d.w392085 (X.H φ) :=
  w739792 d.tow976979 (w033369 d.tow976979 (w958563 d hX hφ h) hz).2.2.le
end w976979

section w977758
variable {S : ℕ → v287062 a}
theorem w521667 {x : M.F} (h : Tendsto (fun n => (S n).f 0) atTop (𝓝 x)) {v : v954643 p} (w573381 : v ≠ 0) :
    ∃ y, Tendsto (fun n => (S n).F v) atTop (𝓝 y) ∧ ∀ X : v287062 a, X.f 0 = x → X.F v = y := by
  obtain ⟨i, hi⟩ := w189006 w573381
  obtain ⟨g, hg⟩ := w501296 (a := a) (w689043 i) hi
  refine ⟨a.w392085 g x, ?_, fun X e => by rw [(hg X).1, e]⟩
  simpa only [(hg _).1, Function.comp_def] using ((w499045 a g).tendsto x).comp h
theorem w648823 {x : M.F} (h : Tendsto (fun n => (S n).h 0) atTop (𝓝 x)) {φ : w042895 p} (hφ : w736061 p φ) :
    ∃ y, Tendsto (fun n => (S n).H φ) atTop (𝓝 y) ∧ ∀ X : v287062 a, X.h 0 = x → X.H φ = y := by
  obtain ⟨v, w573381⟩ := w945369 hφ
  obtain ⟨g, hg⟩ := w501296 (a := a) hφ w573381
  refine ⟨a.w392085 g x, ?_, fun X e => by rw [(hg X).2, e]⟩
  simpa only [(hg _).2, Function.comp_def] using ((w499045 a g).tendsto x).comp h
theorem w225872 (hf : Tendsto (fun n => (S n).f 0) atTop (𝓝 (X.f 0)))
    (hh : Tendsto (fun n => (S n).h 0) atTop (𝓝 (X.h 0))) (h : ∀ n, v874542 (S n) Y) : v874542 X Y := by
  obtain ⟨y, hy, w445233⟩ := w521667 hf (v107074 1)
  obtain ⟨z, hz, w337609⟩ := w648823 hh (w689043 1)
  rw [← w445233 X rfl] at hy
  rw [← w337609 X rfl] at hz
  have cl := Y.w224517.w651856.closed
  exact ⟨cl.mem_of_tendsto hf (.of_forall fun n => (h n).1), cl.mem_of_tendsto hh (.of_forall fun n => (h n).2.1),
    cl.mem_of_tendsto hy (.of_forall fun n => (h n).2.2.1), cl.mem_of_tendsto hz (.of_forall fun n => (h n).2.2.2)⟩
end w977758
section Cont
variable {E : Type*} [MetricSpace E] [w903466 E] {x y : ℕ → E} {x' y' : E}
theorem w826453 (hx : Tendsto x atTop (𝓝 x')) (hy : Tendsto y atTop (𝓝 y')) :
    Tendsto (fun n => w530770 (x n) (y n)) atTop (𝓝 (w530770 x' y')) := by
  simpa only [Function.comp_def] using (w491093.tendsto (x', y')).comp (hx.prodMk_nhds hy)
theorem w588220 (hx : Tendsto x atTop (𝓝 x')) (hy : Tendsto y atTop (𝓝 y')) (h : ∀ n, w530770 (x n) (y n) = 0) :
    w530770 x' y' = 0 := tendsto_nhds_unique (w826453 hx hy) (by simpa only [h] using tendsto_const_nhds)
theorem w369078 [v767560 E] (hx : Tendsto x atTop (𝓝 x')) (hy : Tendsto y atTop (𝓝 y')) :
    Tendsto (fun n => x n ⊞₂ y n) atTop (𝓝 (x' ⊞₂ y')) := by
  simpa only [Function.comp_def] using (w327532.tendsto (x', y')).comp (hx.prodMk_nhds hy)
end Cont

end w357961.w080701.w771964
