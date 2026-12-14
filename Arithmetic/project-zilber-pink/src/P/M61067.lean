module

public import P.M08952
public import P.M26432
public import P.M99878

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

noncomputable section
open scoped NNReal
namespace w883580.w454377
open w357961 Filter Topology

def w179162 (A : v746865) (y : A.M.F) : Prop := ∀ c, y.step c ∈ A.v160903

theorem w383517 {A : v746865} {x : w142571 v642603} (hx : x.v818032) : w179162 A (A.F x) :=
  fun c => ⟨x, c, hx, rfl⟩

theorem w179162.v933416 {A : v746865} {y : A.M.F} (h : w179162 A y) (c : ℝ) :
    w179162 A (y.v933416 c) :=
  fun a => h (a - c)

theorem w179162.v189190 {A : v746865} {y : A.M.F} (h : w179162 A y) (δ θ : ℝ) (hδ : 0 < δ) :
    w179162 A (y.v189190 δ θ hδ) :=
  fun a => h _

theorem w179162.v311397 {A : v746865} {y : A.M.F} (h : w179162 A y) (R : ℝ≥0) : w179162 A (y.v311397 R) := by
  intro a
  show (if a ≤ -(R : ℝ) then ⊤ else if a ≤ (R : ℝ) then y.step a else ⊥) ∈ A.v160903
  split_ifs
  · exact A.w558743
  · exact h a
  · exact A.w440099

theorem w020530 {A : v746865} (hm : v296260 (A.M.Sub Unit) = 1) {y : A.M.F} (h : w179162 A y) {ε : ℝ}
    (hε : 0 < ε) : ∃ y' : A.M.F, (Set.range y'.step).Finite ∧ w179162 A y' ∧ dist y y' < ε := by
  have hδ : 0 < ε / 2 := by positivity
  obtain ⟨n, hn⟩ := ((tendsto_order.1 (w560912.w829514 (y.v189190 (ε / 2) 0 hδ))).2 (ε / 2) hδ).exists
  refine ⟨(y.v189190 (ε / 2) 0 hδ).v311397 n, w560912.w884666 y 0 hδ n, (h.v189190 _ _ _).v311397 _, ?_⟩
  have h1 : dist y (y.v189190 (ε / 2) 0 hδ) ≤ ε / 2 := by
    simpa [hm] using w560912.w756577 (θ := 0) hδ y
  calc dist y ((y.v189190 (ε / 2) 0 hδ).v311397 n)
      ≤ dist y (y.v189190 (ε / 2) 0 hδ) + dist (y.v189190 (ε / 2) 0 hδ) ((y.v189190 (ε / 2) 0 hδ).v311397 n) :=
        dist_triangle _ _ _
    _ < ε := by linarith

end w883580.w454377
