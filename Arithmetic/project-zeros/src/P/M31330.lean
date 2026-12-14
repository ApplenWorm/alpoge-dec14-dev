module

public import P.M68708
public import P.M24769
import P.M65924
import P.M34025
import P.M62702
import P.M28002

@[expose] public section

open Finset Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace w357961.v174784.w670103

variable {C R J : Type}

def w505255 (p : J → ℝ → C) : Tag (J × ℝ≥0) →o Tag C :=
  ⟨Tag.map fun t => p t.1 t.2, fun _ _ h => ⟨congrArg (fun t : J × ℝ≥0 => p t.1 t.2) h.1, h.2⟩⟩

theorem w257017 (p : J → ℝ → C) (j : J) (y : ℝ≥0) (c : ℝ) :
    w505255 p ⟨(j, y), c⟩ = ⟨p j y, c⟩ := rfl

theorem w609453 {r : w879198 C R} (ρ : w256928 r) (pc : J → ℝ → C) (pr : J → ℝ → R) (j₀ j : J)
    (c b : ℝ) :
    (ρ.pull (w505255 pc) (w505255 pr)).v036057 ⟨(j₀, 0), 0⟩ (fun y => (j, y.toNNReal)) c b =
      ρ.v036057 ⟨pr j₀ 0, 0⟩ (pc j) c b := by
  refine ((ρ.pull _ _).w048140 _ _ c b).unique ?_
  convert ρ.w048140 ⟨pr j₀ 0, 0⟩ (pc j) c b using 1
  refine Eq.to_iff (congrArg (IsGLB · _) (Set.ext fun A => exists_congr fun y =>
    and_congr_right fun hy => ?_))
  simp [w256928.pull, w257017, Real.coe_toNNReal y hy]
  exact Iff.rfl

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def w989166 (ξ : J → E) (j : J) (y : ℝ) : E := y • ξ j

structure w289150 (r : w879198 C R) (pc : J → ℝ → C) (pr : J → ℝ → R) (c₀ : C) (r₀ : R) (r' : w879198 E E)
    (ξ : J → E) :
    Prop where
  w667054 : w461013 r'
  hc : ∀ j, pc j 0 = c₀
  hr : ∀ j, pr j 0 = r₀
  agree : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (b : κ → Tag (J × ℝ≥0)) (a : ι → Tag (J × ℝ≥0))
    (m : Matrix κ ι ℚ), r.N (w505255 pr ∘ b) (w505255 pc ∘ a) m =
      r'.N (w505255 (w989166 ξ) ∘ b) (w505255 (w989166 ξ) ∘ a) m

variable {r : w879198 C R} {pc : J → ℝ → C} {pr : J → ℝ → R} {c₀ : C} {r₀ : R} {r' : w879198 E E} {ξ : J → E}

def w694117 (pc : J → ℝ → C) (pr : J → ℝ → R) (ξ : J → E) (j₀ : J) (ρ : w256928 r) (ρ' : w256928 r')
    (A : ρ.Sub Unit) (A' : ρ'.Sub Unit) : Prop :=
  w256928.w003027 (ρ.pull (w505255 pc) (w505255 pr)) (ρ'.pull (w505255 (w989166 ξ)) (w505255 (w989166 ξ)))
    (fun _ : Unit => ⟨(j₀, 0), 0⟩) Unit A A'

namespace w289150
variable (h : w289150 r pc pr c₀ r₀ r' ξ)
include h

theorem v433296 (j j' : J) {y y' : ℝ} (hy : 0 ≤ y) (hy' : 0 ≤ y') (c d : ℝ) :
    r.v122109 ⟨pr j' y', d⟩ ⟨pc j y, c⟩ = Real.exp (c - d + ‖y • ξ j - y' • ξ j'‖ ^ 2 / 2) :=
  (congrArg NNReal.toReal (h.agree (fun _ : Unit => ⟨(j', ⟨y', hy'⟩), d⟩)
    (fun _ : Unit => ⟨(j, ⟨y, hy⟩), c⟩) 1)).trans
    (h.w667054.v433296 (y • ξ j) (y' • ξ j') c d)

theorem w649708 (j : J) {y : ℝ} (hy : 0 ≤ y) (β β' : ℝ) :
    r.v832052 (fun _ : Unit => ⟨r₀, 0⟩) (fun o : Bool => if o then ⟨pc j y, β⟩ else ⟨c₀, β'⟩) =
      w761973 ‖y • ξ j‖ β β' := by
  have e := h.agree (fun _ : Unit => ⟨(j, 0), 0⟩)
    (fun o : Bool => if o then ⟨(j, ⟨y, hy⟩), β⟩ else ⟨(j, 0), β'⟩) fun _ _ => 1
  simp only [Function.comp_def, apply_ite, w257017, w989166, NNReal.coe_mk, NNReal.coe_zero,
    zero_smul, h.hc, h.hr] at e
  exact (congrArg NNReal.toReal e).trans (h.w667054.w649708 (y • ξ j) β β')

theorem w898106 (j : J) {y : ℝ} (hy : 0 ≤ y) (β β' : ℝ) :
    r.v832052 (fun o : Bool => if o then ⟨pr j y, -β⟩ else ⟨r₀, -β'⟩) (fun _ : Unit => ⟨c₀, 0⟩) =
      w761973 ‖y • ξ j‖ β β' := by
  have e := h.agree (fun o : Bool => if o then ⟨(j, ⟨y, hy⟩), -β⟩ else ⟨(j, 0), -β'⟩)
    (fun _ : Unit => ⟨(j, 0), 0⟩) fun _ _ => 1
  simp only [Function.comp_def, apply_ite, w257017, w989166, NNReal.coe_mk, NNReal.coe_zero,
    zero_smul, h.hc, h.hr] at e
  exact (congrArg NNReal.toReal e).trans (h.w667054.w898106 (y • ξ j) β β')

variable (j₀ : J) (ρ : w256928 r) (ρ' : w256928 r')

theorem v557380 {j₀ : J} {ρ : w256928 r} {ρ' : w256928 r'} {A B : ρ.Sub Unit} {A' B' : ρ'.Sub Unit}
    (hA : w694117 pc pr ξ j₀ ρ ρ' A A') (hB : w694117 pc pr ξ j₀ ρ ρ' B B') :
    ρ.M.rel A B = ρ'.M.rel A' B' := by
  simpa [w256928.pull] using (w256928.w003027.v557380 (c := 1)
    (fun b a m => (h.agree b a m).symm.trans (one_mul _).symm) hA hB).symm

private theorem w601630 {ι κ : Type} [Fintype ι] [Fintype κ] (a : ι → Tag (J × ℝ≥0))
    (b : κ → Tag (J × ℝ≥0)) :
    w694117 pc pr ξ j₀ ρ ρ' (ρ.high (w505255 pc ∘ a) ⊓ ρ.low (w505255 pr ∘ b) ⊔ ρ.K ⟨r₀, 0⟩)
      (ρ'.high (w505255 (w989166 ξ) ∘ a) ⊓ ρ'.low (w505255 (w989166 ξ) ∘ b) ⊔ ρ'.K ⟨0, 0⟩) := by
  rw [show ρ.K ⟨r₀, 0⟩ = (ρ.pull (w505255 pc) (w505255 pr)).low fun _ : Unit => ⟨(j₀, 0), 0⟩ by
      simp [w229177.w741103, w256928.pull, w257017, h.hr],
    show ρ'.K ⟨0, 0⟩ = (ρ'.pull (w505255 (w989166 ξ)) (w505255 (w989166 ξ))).low
      fun _ : Unit => ⟨(j₀, 0), 0⟩ by
      simp [w229177.w741103, w256928.pull, w257017, w989166]]
  exact w054954.w099302 _ _ _ a b

theorem w693461 : w694117 pc pr ξ j₀ ρ ρ' (ρ.K ⟨r₀, 0⟩) (ρ'.K ⟨0, 0⟩) := by
  simpa [w256928.high, w256928.low] using
    h.w601630 j₀ ρ ρ' Empty.elim Empty.elim

theorem w656570 (j : J) {y : ℝ} (hy : 0 ≤ y) (c : ℝ) :
    w694117 pc pr ξ j₀ ρ ρ' (ρ.U ⟨pc j y, c⟩ ⊔ ρ.K ⟨r₀, 0⟩) (ρ'.U ⟨y • ξ j, c⟩ ⊔ ρ'.K ⟨0, 0⟩) := by
  have e := h.w601630 j₀ ρ ρ' (fun _ : Unit => ⟨(j, ⟨y, hy⟩), c⟩)
    Empty.elim
  simp [w256928.high, w256928.low] at e
  exact e

theorem w420595 (j : J) {y : ℝ} (hy : 0 ≤ y) (c d : ℝ) :
    w694117 pc pr ξ j₀ ρ ρ' (ρ.U ⟨c₀, c⟩ ⊓ ρ.K ⟨pr j y, d⟩ ⊔ ρ.K ⟨r₀, 0⟩)
      (ρ'.U ⟨0, c⟩ ⊓ ρ'.K ⟨y • ξ j, d⟩ ⊔ ρ'.K ⟨0, 0⟩) := by
  have e := h.w601630 j₀ ρ ρ' (fun _ : Unit => ⟨(j, 0), c⟩)
    (fun _ : Unit => ⟨(j, ⟨y, hy⟩), d⟩)
  simp [w256928.high, w256928.low] at e
  nth_rw 1 [← h.hc j, ← zero_smul ℝ (ξ j)]
  exact e

theorem w581747 (j : J) (c b : ℝ) :
    w694117 pc pr ξ j₀ ρ ρ' (ρ.v036057 ⟨r₀, 0⟩ (pc j) c b) (ρ'.v804236 (ξ j) b ⟨0, c⟩) := by
  have e := w256928.w741517 (ρ.pull (w505255 pc) (w505255 pr))
    (ρ'.pull (w505255 (w989166 ξ)) (w505255 (w989166 ξ))) ⟨(j₀, 0), 0⟩ (fun y => (j, y.toNNReal))
    c b
  rw [w609453, w609453, h.hr] at e
  have w815496 : w617739 0 (ξ j) = w989166 ξ j := funext fun y => zero_add _
  simpa [w694117, w989166, w256928.v804236, w815496] using e

theorem w597027 {α : Type} (B : Finset α) {A : α → ρ.Sub Unit} {A' : α → ρ'.Sub Unit}
    (hA : ∀ b, w694117 pc pr ξ j₀ ρ ρ' (A b) (A' b)) :
    w694117 pc pr ξ j₀ ρ ρ' (B.sup A ⊔ ρ.K ⟨r₀, 0⟩) (B.sup A' ⊔ ρ'.K ⟨0, 0⟩) := by
  induction B using Finset.cons_induction with
  | empty => simpa using h.w693461 j₀ ρ ρ'
  | cons b B _ ih =>
    simp only [Finset.sup_cons, sup_assoc]
    exact w256928.w003027.sup (hA b) ih

theorem w072923 (j : J) (c b : ℝ) : ρ.M.rel (ρ.v036057 ⟨r₀, 0⟩ (pc j) c b) (ρ.K ⟨r₀, 0⟩) =
    ENNReal.ofReal (Real.exp c * w051151 ‖ξ j‖ b) := by
  obtain ⟨ρ'⟩ := r'.w273739
  rw [h.v557380 (h.w581747 j ρ ρ' j c b) (h.w693461 j ρ ρ'), h.w667054.w951641,
    h.w667054.w164437, ENNReal.ofReal_mul (Real.exp_pos c).le]

theorem w140036 (j j' : J) {p q s : ℝ} (hp : p ^ 2 = ‖ξ j‖ ^ 2)
    (hq : p * q = inner ℝ (ξ j) (ξ j'))
    (hs : q ^ 2 + s ^ 2 = ‖ξ j'‖ ^ 2) (a b : ℝ) :
    ρ.M.rel (ρ.v036057 ⟨r₀, 0⟩ (pc j) 0 a ⊓ ρ.v036057 ⟨r₀, 0⟩ (pc j') 0 b) (ρ.K ⟨r₀, 0⟩) =
      ENNReal.ofReal (w585380 p q s a b) := by
  obtain ⟨ρ'⟩ := r'.w273739
  exact (h.v557380 (w256928.w003027.inf (h.w581747 j ρ ρ' j 0 a) (h.w581747 j ρ ρ' j' 0 b))
    (h.w693461 j ρ ρ')).trans (h.w667054.w453022 ρ' _ _ hp hq hs a b)

theorem w242760 (j : J) {y : ℝ} (hy : 0 < y) (c : ℝ) {ε : ℝ≥0∞} (hε : 0 < ε) : ∃ B : Finset ℝ,
    ρ.M.rel (ρ.U ⟨pc j y, c⟩) ((B.sup fun b => ρ.v036057 ⟨r₀, 0⟩ (pc j) (c + y * b) b) ⊔ ρ.K ⟨r₀, 0⟩)
      ≤ ε := by
  obtain ⟨ρ'⟩ := r'.w273739
  obtain ⟨B, hB⟩ := h.w667054.w814277 ρ' (y • ξ j) c hε
  have e : ((fun b => ρ'.v804236 (ξ j) b ⟨0, c + y * b⟩) ∘ (· / y)) =
      fun b => ρ'.v804236 (y • ξ j) b ⟨0, c + b⟩ := funext fun b => by
    rw [Function.comp_apply, mul_div_cancel₀ b hy.ne', ← w114815.w023787 ρ' (ξ j) hy,
      mul_div_cancel₀ b hy.ne']
  refine ⟨B.image (· / y), (ρ.M.w473026 le_sup_left _).trans ((h.v557380
    (h.w656570 j ρ ρ' j hy.le c) (h.w597027 j ρ ρ' (B.image (· / y))
    fun b => h.w581747 j ρ ρ' j (c + y * b) b)).le.trans ?_)⟩
  rw [Finset.sup_image, e]
  exact (w114815.w662142 _ _ _).trans
    (by rwa [ρ'.M.w644840 le_sup_right, add_zero])

theorem w961459 (j : J) (c : ℝ) {b b' : ℝ} (hb : b < b') :
    ρ.M.w623087 atTop (fun y : ℝ => ρ.U ⟨c₀, c⟩ ⊓ ρ.K ⟨pr j y, -(y * b')⟩ ⊔ ρ.K ⟨r₀, 0⟩)
      fun _ => ρ.v036057 ⟨r₀, 0⟩ (pc j) c b := by
  obtain ⟨ρ'⟩ := r'.w273739
  refine .w848808 (h.w667054.w756714 ρ' (ξ j) c hb) ?_
  filter_upwards [eventually_ge_atTop 0] with y hy
  exact (h.v557380 (h.w420595 j ρ ρ' j hy c _) (h.w581747 j ρ ρ' j c b)).le.trans
    ((w114815.w662142 _ _ _).trans
      (by rw [ρ'.M.w644840 (w114815.w028741 ρ' _ _ _), add_zero]))

end w289150
end w357961.v174784.w670103
