module

public import P.M12880
public import P.M99404
public import P.M89896
public import P.M76592
import P.M12280

@[expose] public section

open Finset Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace w357961.v174784

variable {I I' : Finset w656522} {x : w142571 w656522} {j : ℕ}

theorem w034672 (hx : x.v818032) : w947874 x (w162415 x) :=
  w765066.w034672 hx
theorem w377283 {E : Finset ℝ} (h : w947874 x E) : w162415 x ⊆ E :=
  w765066.w377283 h
theorem w328008 : (w928243 I j w142571.v665726).w712604 :=
  w765066.w328008
theorem w810723 (hx : x.v818032) {y : ℝ} (hy : 0 ≤ y) :
    (w928243 I j (w745815 x y)).Eqv ((w928243 I j x).v563462 y) :=
  w765066.w810723 hx hy
theorem w602821 : (w928243 I j x).v388146.Eqv (w928243 I j x) :=
  w765066.w602821
theorem w957591 (I : Finset w656522) (x : w142571 w656522) :
    Tendsto (fun j => (w928243 I j x).w570589) atTop (𝓝 0) :=
  w765066.w957591 I x
theorem w024411 (F : Flat) {x y : w142571 w656522} (hx : w338030 I x) (hy : w338030 I y)
    {s : ℝ} (hs : 0 < s) :
    ∃ B, ∀ᶠ j in atTop, (v908891 s (w928243 I j y) (w928243 I j x)).ex F s ≤ B :=
  w765066.w024411 F hx hy hs

theorem w111686 (F : Flat) (hd : Disjoint I I') {ι κ : Type} [Fintype ι] [Fintype κ]
    (b : κ → Tag (w142571 w656522 × w142571 w656522)) (a : ι → Tag (w142571 w656522 × w142571 w656522)) (m : Matrix κ ι ℚ)
    (hb : ∀ k, w338030 I (b k).c.1 ∧ w338030 I' (b k).c.2)
    (ha : ∀ i, w338030 I (a i).c.1 ∧ w338030 I' (a i).c.2) {η : ℝ} (hη : 1 < η) : ∀ᶠ j in atTop,
    let P := (w482381 1 (fun k => (w928243 (I ∪ I') j ((b k).c.1.add (b k).c.2)).up (-(b k).h))
      (fun i => (w928243 (I ∪ I') j ((a i).c.1.add (a i).c.2)).up (a i).h) m).ex F 1
    let Q := (w482381 1 (fun k => ((w928243 I j (b k).c.1).mul (w928243 I' j (b k).c.2)).up (-(b k).h))
      (fun i => ((w928243 I j (a i).c.1).mul (w928243 I' j (a i).c.2)).up (a i).h) m).ex F 1
    P ≤ η * Q ∧ Q ≤ η * P :=
  w765066.w111686 F hd b a m hb ha hη

theorem w728565 (F : Flat) : ∃ r, w375746 F r ∧ r.w633124 :=
  w765066.w728565 F

theorem w375746.v388146 {F F' : Flat} (hm : w012116 F F') {r} (h : w375746 F r) :
    w375746 F' r.v388146 :=
  w765066.w504200 hm h

end w357961.v174784
