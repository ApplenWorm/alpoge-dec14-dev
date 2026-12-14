module

public import P.M68708
public import P.M24769
import P.M65924
import P.M34025
import P.M62702

@[expose] public section

open Finset Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace w357961.v174784.w670103

variable {C R J : Type}

def w505255 (p : J → ℝ → C) : Tag (J × ℝ≥0) →o Tag C :=
  ⟨Tag.map fun t => p t.1 t.2, fun _ _ h => ⟨congrArg (fun t : J × ℝ≥0 => p t.1 t.2) h.1, h.2⟩⟩

theorem w257017 (p : J → ℝ → C) (j : J) (y : ℝ≥0) (c : ℝ) : w505255 p ⟨(j, y), c⟩ = ⟨p j y, c⟩ := rfl

private theorem w741103 [Preorder C] [Preorder R] {r : w141786 C R} (ρ : w256928 r) (k : R) :
    ρ.low (fun _ : Unit => k) = ρ.K k := by simp [w256928.low]

theorem w609453 {r : w879198 C R} (ρ : w256928 r) (pc : J → ℝ → C) (pr : J → ℝ → R) (j₀ j : J) (c b : ℝ) :
    (ρ.pull (w505255 pc) (w505255 pr)).v036057 ⟨(j₀, 0), 0⟩ (fun y => (j, y.toNNReal)) c b =
      ρ.v036057 ⟨pr j₀ 0, 0⟩ (pc j) c b := by
  have w647942 : {A | ∃ y ≥ (0 : ℝ), A = ρ.U ⟨pc j y, c - y * b⟩ ⊔ ρ.K ⟨pr j₀ 0, 0⟩} =
      {A | ∃ y ≥ (0 : ℝ), A = ρ.U ⟨pc j y.toNNReal, c - y * b⟩ ⊔ ρ.K ⟨pr j₀ 0, 0⟩} :=
    Set.ext fun A => exists_congr fun y => and_congr_right fun hy => by rw [Real.coe_toNNReal y hy]
  have w700060 := ρ.w048140 ⟨pr j₀ 0, 0⟩ (pc j) c b
  rw [w647942] at w700060
  exact (w256928.w048140 _ _ _ _ _).unique w700060

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def w989166 (ξ : J → E) (j : J) (y : ℝ) : E := y • ξ j

structure w289150 (r : w879198 C R) (pc : J → ℝ → C) (pr : J → ℝ → R) (c₀ : C) (r₀ : R) (r' : w879198 E E) (ξ : J → E) :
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
  (congrArg NNReal.toReal
    (h.agree (fun _ : Unit => ⟨(j', .mk y' hy'), d⟩) (fun _ : Unit => ⟨(j, .mk y hy), c⟩) 1)).trans
    (h.w667054.v433296 _ _ c d)

theorem w649708 (j : J) {y : ℝ} (hy : 0 ≤ y) (β β' : ℝ) :
    r.v832052 (fun _ : Unit => ⟨r₀, 0⟩) (fun o : Bool => if o then ⟨pc j y, β⟩ else ⟨c₀, β'⟩) =
      w761973 ‖y • ξ j‖ β β' := by
  have := h.agree (fun _ : Unit => ⟨(j, 0), 0⟩)
    (fun o : Bool => if o then ⟨(j, .mk y hy), β⟩ else ⟨(j, 0), β'⟩) fun _ _ => 1
  simp only [Function.comp_def, apply_ite (w505255 _), w257017, w989166, NNReal.coe_zero, zero_smul, h.hc, h.hr,
    NNReal.coe_mk] at this
  exact (congrArg NNReal.toReal this).trans (h.w667054.w649708 _ β β')

theorem w898106 (j : J) {y : ℝ} (hy : 0 ≤ y) (β β' : ℝ) :
    r.v832052 (fun o : Bool => if o then ⟨pr j y, -β⟩ else ⟨r₀, -β'⟩) (fun _ : Unit => ⟨c₀, 0⟩) =
      w761973 ‖y • ξ j‖ β β' := by
  have := h.agree (fun o : Bool => if o then ⟨(j, .mk y hy), -β⟩ else ⟨(j, 0), -β'⟩)
    (fun _ : Unit => ⟨(j, 0), 0⟩) fun _ _ => 1
  simp only [Function.comp_def, apply_ite (w505255 _), w257017, w989166, NNReal.coe_zero, zero_smul, h.hc, h.hr,
    NNReal.coe_mk] at this
  exact (congrArg NNReal.toReal this).trans (h.w667054.w898106 _ β β')

variable (j₀ : J) (ρ : w256928 r) (ρ' : w256928 r')

theorem v557380 {j₀ : J} {ρ : w256928 r} {ρ' : w256928 r'} {A B : ρ.Sub Unit} {A' B' : ρ'.Sub Unit}
    (hA : w694117 pc pr ξ j₀ ρ ρ' A A') (hB : w694117 pc pr ξ j₀ ρ ρ' B B') : ρ.M.rel A B = ρ'.M.rel A' B' := by
  have := w256928.w003027.v557380 (c := 1) (fun b a m => (h.agree b a m).symm.trans (one_mul _).symm) hA hB
  rw [ENNReal.coe_one, one_mul] at this
  exact this.symm

private theorem w601630 {ι κ : Type} [Fintype ι] [Fintype κ] (a : ι → Tag (J × ℝ≥0)) (b : κ → Tag (J × ℝ≥0)) :
    w694117 pc pr ξ j₀ ρ ρ' (ρ.high (w505255 pc ∘ a) ⊓ ρ.low (w505255 pr ∘ b) ⊔ ρ.K ⟨r₀, 0⟩)
      (ρ'.high (w505255 (w989166 ξ) ∘ a) ⊓ ρ'.low (w505255 (w989166 ξ) ∘ b) ⊔ ρ'.K ⟨0, 0⟩) := by
  have word := w054954.w099302 (ρ.pull (w505255 pc) (w505255 pr)) (ρ'.pull (w505255 (w989166 ξ)) (w505255 (w989166 ξ)))
    (fun _ : Unit => ⟨(j₀, 0), 0⟩) a b
  rw [w741103, w741103] at word
  rw [← h.hr j₀, ← zero_smul ℝ (ξ j₀)]
  exact word

theorem w693461 : w694117 pc pr ξ j₀ ρ ρ' (ρ.K ⟨r₀, 0⟩) (ρ'.K ⟨0, 0⟩) := by
  simpa [w256928.high] using h.w601630 j₀ ρ ρ' (Empty.elim : Empty → _) (Empty.elim : Empty → _)

theorem w656570 (j : J) {y : ℝ} (hy : 0 ≤ y) (c : ℝ) :
    w694117 pc pr ξ j₀ ρ ρ' (ρ.U ⟨pc j y, c⟩ ⊔ ρ.K ⟨r₀, 0⟩) (ρ'.U ⟨y • ξ j, c⟩ ⊔ ρ'.K ⟨0, 0⟩) := by
  simpa [w256928.high, w256928.low, w257017, w989166] using
    h.w601630 j₀ ρ ρ' (fun _ : Unit => ⟨(j, .mk y hy), c⟩) (Empty.elim : Empty → _)

theorem w420595 (j : J) {y : ℝ} (hy : 0 ≤ y) (c d : ℝ) :
    w694117 pc pr ξ j₀ ρ ρ' (ρ.U ⟨c₀, c⟩ ⊓ ρ.K ⟨pr j y, d⟩ ⊔ ρ.K ⟨r₀, 0⟩)
      (ρ'.U ⟨0, c⟩ ⊓ ρ'.K ⟨y • ξ j, d⟩ ⊔ ρ'.K ⟨0, 0⟩) := by
  simpa [w256928.high, w256928.low, w257017, w989166, h.hc] using
    h.w601630 j₀ ρ ρ' (fun _ : Unit => ⟨(j, 0), c⟩) fun _ : Unit => ⟨(j, .mk y hy), d⟩

theorem w581747 (j : J) (c b : ℝ) :
    w694117 pc pr ξ j₀ ρ ρ' (ρ.v036057 ⟨r₀, 0⟩ (pc j) c b) (ρ'.v804236 (ξ j) b ⟨0, c⟩) := by
  have cut := (ρ.pull (w505255 pc) (w505255 pr)).w741517 (ρ'.pull (w505255 (w989166 ξ)) (w505255 (w989166 ξ)))
    ⟨(j₀, 0), 0⟩ (fun y => (j, y.toNNReal)) c b
  have e : w989166 ξ j = w617739 0 (ξ j) := funext fun y => (zero_add _).symm
  rwa [w609453, w609453, h.hr, e, w989166, zero_smul] at cut

theorem w597027 {α : Type} (B : Finset α) {A : α → ρ.Sub Unit} {A' : α → ρ'.Sub Unit}
    (hA : ∀ b, w694117 pc pr ξ j₀ ρ ρ' (A b) (A' b)) :
    w694117 pc pr ξ j₀ ρ ρ' (B.sup A ⊔ ρ.K ⟨r₀, 0⟩) (B.sup A' ⊔ ρ'.K ⟨0, 0⟩) := by
  induction B using Finset.cons_induction with
  | empty => simpa only [sup_empty, bot_sup_eq] using h.w693461 j₀ ρ ρ'
  | cons b B _ ih =>
    rw [sup_cons, sup_cons, sup_assoc, sup_assoc]
    exact w256928.w003027.sup (hA b) ih

theorem w072923 (j : J) (c b : ℝ) : ρ.M.rel (ρ.v036057 ⟨r₀, 0⟩ (pc j) c b) (ρ.K ⟨r₀, 0⟩) =
    ENNReal.ofReal (Real.exp c * w051151 ‖ξ j‖ b) := by
  obtain ⟨ρ'⟩ := r'.w273739
  rw [h.v557380 (h.w581747 j ρ ρ' j c b) (h.w693461 j ρ ρ'), h.w667054.w951641, h.w667054.w164437,
    ENNReal.ofReal_mul (Real.exp_pos c).le]

theorem w140036 (j j' : J) {p q s : ℝ} (hp : p ^ 2 = ‖ξ j‖ ^ 2) (hq : p * q = inner ℝ (ξ j) (ξ j'))
    (hs : q ^ 2 + s ^ 2 = ‖ξ j'‖ ^ 2) (a b : ℝ) :
    ρ.M.rel (ρ.v036057 ⟨r₀, 0⟩ (pc j) 0 a ⊓ ρ.v036057 ⟨r₀, 0⟩ (pc j') 0 b) (ρ.K ⟨r₀, 0⟩) =
      ENNReal.ofReal (w585380 p q s a b) := by
  obtain ⟨ρ'⟩ := r'.w273739
  exact (h.v557380 (w256928.w003027.inf (h.w581747 j ρ ρ' j 0 a) (h.w581747 j ρ ρ' j' 0 b)) (h.w693461 j ρ ρ')).trans
    (h.w667054.w453022 ρ' _ _ hp hq hs a b)

theorem w242760 (j : J) {y : ℝ} (hy : 0 < y) (c : ℝ) {ε : ℝ≥0∞} (hε : 0 < ε) : ∃ B : Finset ℝ,
    ρ.M.rel (ρ.U ⟨pc j y, c⟩) ((B.sup fun b => ρ.v036057 ⟨r₀, 0⟩ (pc j) (c + y * b) b) ⊔ ρ.K ⟨r₀, 0⟩) ≤ ε := by
  obtain ⟨ρ'⟩ := r'.w273739
  obtain ⟨B, hB⟩ := h.w667054.w814277 ρ' (y • ξ j) c hε
  refine ⟨B.image (· / y), (ρ.M.w473026 (le_sup_left (b := ρ.K ⟨r₀, 0⟩)) _).trans ?_⟩
  rw [h.v557380 (h.w656570 j ρ ρ' j hy.le c) (h.w597027 j ρ ρ' _ fun b => h.w581747 j ρ ρ' j (c + y * b) b),
    sup_image]
  refine (w114815.w662142 _ _ _).trans ?_
  rw [ρ'.M.w644840 le_sup_right, add_zero]
  convert hB using 4
  funext b
  rw [Function.comp_apply, ← w114815.w023787 ρ' (ξ j) hy, mul_div_cancel₀ b hy.ne']

theorem w961459 (j : J) (c : ℝ) {b b' : ℝ} (hb : b < b') :
    ρ.M.w623087 atTop (fun y : ℝ => ρ.U ⟨c₀, c⟩ ⊓ ρ.K ⟨pr j y, -(y * b')⟩ ⊔ ρ.K ⟨r₀, 0⟩)
      fun _ => ρ.v036057 ⟨r₀, 0⟩ (pc j) c b := by
  obtain ⟨ρ'⟩ := r'.w273739
  have w305471 := w924590.w623087.v281426 (h.w667054.w756714 ρ' (ξ j) c hb)
    (.v558824 (.of_forall fun _ => w114815.w028741 ρ' (ξ j) b ⟨0, c⟩))
  refine w305471.congr' ((eventually_ge_atTop 0).mono fun y hy => ?_)
  exact (h.v557380 (h.w420595 j ρ ρ' j hy c _) (h.w581747 j ρ ρ' j c b)).symm

end w289150
end w357961.v174784.w670103
