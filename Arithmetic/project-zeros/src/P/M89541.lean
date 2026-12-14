module
public import P.M21999
import P.M35907
import P.M96634

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w357961
open w903466 v767560
set_option warn.classDefReducibility false
universe u

variable {K : Type} [Field K] {M : w322504.{u} K} {ρ κ : Type} [Fintype ρ] [Fintype κ]

private theorem w665953 (C : M.w392143) (S T : M.Sub Unit) (h : ∀ j, C.c j ≤ T ∨ T ≤ C.c j) :
    w322504.w553964 (C.w911254 Unit S ⊓ C.w911254 Unit T) = w322504.w553964 (S ⊓ T) := by
  refine Eq.trans ?_ (C.w954380.w554937 Unit (S ⊓ T))
  show _ = w322504.w553964 (C.w911254 Unit (S ⊓ T))
  rw [← inf_idem (C.w911254 Unit (S ⊓ T)), C.w797580, C.w797580]
  refine Finset.sum_congr rfl fun j _ => ?_
  rcases h j.succ with l | l
  · rw [inf_idem, w322504.w965844 _ (by rwa [v747052.Sub.w972527])]
  have z : ∀ U ≤ T, w322504.w991543 (C.w405602 j) Unit U = ⊥ := fun U hU =>
    le_bot_iff.1 (((w322504.w122591 _).2 (inf_le_left.trans (le_sup_of_le_right
      (by rw [v747052.Sub.w972527]; exact hU.trans l)))).trans (w322504.w441530 _ Unit).le)
  rw [z T le_rfl, z _ inf_le_right, inf_bot_eq, inf_bot_eq]
private theorem w477976 (C : M.w392143) (x y : M.F) (h : ∀ j a, C.c j ≤ y.step a ∨ y.step a ≤ C.c j) :
    w530770 (C.w267956 x) (C.w267956 y) = w530770 x y := by
  rw [w560912.w360990, w560912.w360990, w560912.w562734 (C.w267956 x) (C.w267956 y) (μ := x.w663959 y) fun a b => by
    rw [w560912.w076839]; exact (w665953 C _ _ (h · b)).symm]

section
variable [DecidableEq ρ] {v : Matrix ρ κ ℤ} (hm : M.v296260 = 1) (w573381 : w803745 v)
include hm w573381
theorem w237225 (z : M.F) (y : κ → M.F) (β : κ → ℝ) :
    w083718 v (fun i => z ⊞₂ y i) β ≤ w083718 v y β + Fintype.card ρ * z.v463997 := by
  rw [w076941 hm w573381, w076941 hm w573381, ← w331419.w476205, add_comm, ← w560912.w115079]
  exact w560912.w132437 (w331419.w367690 w573381 z y β)
theorem w715094 {M' : w322504.{u} K} (d : w322504.w976979 M M') (y : κ → M.F) (β : κ → ℝ) :
    w083718 v (fun i => d.w392085 (y i)) β ≤ w083718 v y β := by
  refine integral_mono (w356496 (d.v296260.trans hm) w573381 _ β) (w356496 hm w573381 y β) fun b => ?_
  simp only [w704412, w322504.w976979.w120855]
  exact sub_le_sub_right (w331419.w600661 d _) _
private theorem w794676 {z : M.F} (hz : z.v463997 = 0) (y : κ → M.F) (β : κ → ℝ) (ϱ : ℝ≥0) :
    w083718 v (fun i => ϱ • z ⊞₂ y i) β ≤ w083718 v y β := by
  simpa only [w560912.w064075, hz, mul_zero, add_zero] using w237225 hm w573381 (ϱ • z) y β
theorem w795463 {z : M.F} (hz : z.v463997 = 0) (y : κ → M.F) (β : κ → ℝ) :
    Antitone fun ϱ : ℝ≥0 => w083718 v (fun i => ϱ • z ⊞₂ y i) β := fun ϱ w457498 h => by
  have e : ∀ i, w457498 • z ⊞₂ y i = (w457498 - ϱ) • z ⊞₂ (ϱ • z ⊞₂ y i) := fun i => by
    rw [w661912 _ (ϱ • z ⊞₂ y i), w661912 (ϱ • z), w560912.w669387, add_tsub_cancel_of_le h, w661912]
  simpa only [← e] using w794676 hm w573381 hz (fun i => ϱ • z ⊞₂ y i) β (w457498 - ϱ)
theorem w763052 {z : M.F} (hz : z.v463997 = 0) (w173738 : ∀ a, z.v008408 {a} = 0) (C : M.w392143)
    (hC : ∀ j, C.c j = ⊤ ∨ C.c j = ⊥ ∨ ∃ a, C.c j = z.step a) (y : κ → M.F) (β : κ → ℝ) :
    ∀ ε > 0, ∀ᶠ ϱ : ℝ≥0 in atTop,
      w083718 v (fun i => ϱ • z ⊞₂ y i) β ≤ w083718 v (fun i => C.w267956 (y i)) β + ε := by
  have hm' : C.w779923.v296260 = 1 := C.w954380.v296260.trans hm
  suffices h : ∀ (w : κ → M.F), ∀ ε > 0, ∀ᶠ ϱ : ℝ≥0 in atTop,
      w083718 v (fun i => ϱ • z ⊞₂ w i) 0 ≤ w083718 v (fun i => C.w267956 (w i)) 0 + ε by
    intro ε hε
    filter_upwards [h (fun i => (y i).v933416 (β i)) ε hε] with ϱ w041845
    rw [w754730 hm w573381, w754730 hm' w573381]
    simp only [w661912 (ϱ • z), ← w560912.w861523] at w041845 ⊢
    exact w041845
  intro w ε hε
  have : ∀ j, ∃ a, C.c j = ⊤ ∨ C.c j = ⊥ ∨ C.c j = z.step a := fun j => by
    simpa only [exists_or, exists_const] using hC j
  choose g hg using this
  have hd : Tendsto (fun A : ℝ≥0 => ∑ i, dist ((w i).v311397 A) (w i)) atTop (𝓝 0) := by
    simpa using tendsto_finsetSum Finset.univ fun i _ => (w560912.w805022 (w i)).dist (tendsto_const_nhds (x := w i))
  obtain ⟨A, hA⟩ := ((tendsto_order.1 hd).2 (ε / 3) (by positivity)).exists
  filter_upwards [eventually_ne_atTop 0,
    (tendsto_order.1 (w331419.w117896 C (g := g) (ξ := A) (κ := κ) w173738)).2 (ε / 3) (by positivity)]
    with ϱ w041845 hl
  have cmp : ∀ j a, C.c j ≤ (ϱ • z).step a ∨ (ϱ • z).step a ≤ C.c j := fun j a => by
    rw [w560912.w927538 w041845]
    rcases hg j with h | h | h <;> rw [h]
    exacts [.inr le_top, .inl bot_le, (le_total (g j) (a / ϱ)).symm.imp (z.anti ·) (z.anti ·)]
  have e : ∀ u, C.w267956 (ϱ • z ⊞₂ u) = ϱ • C.w267956 z ⊞₂ C.w267956 u := fun u => by
    rw [← C.w768032, C.w954380.w939713 (by rw [w044525, C.w768032, C.w768032, w477976 C u _ cmp, w044525]),
      C.w954380.w547964]; rfl
  have w694113 := w794676 hm' w573381 (z := C.w267956 z) ((C.w954380.w011751 z).trans hz)
    (fun i => C.w267956 ((w i).v311397 A)) 0 ϱ
  simp only [← e] at w694113
  have e1 := (w292165 hm w573381 (fun i => ϱ • z ⊞₂ w i) (fun i => ϱ • z ⊞₂ (w i).v311397 A) 0).trans
    (Finset.sum_le_sum fun i _ => (w933315 _ _ _ _).trans (by rw [dist_self, zero_add, dist_comm]))
  have e2 := (w292165 hm' w573381 (fun i => C.w267956 ((w i).v311397 A)) (fun i => C.w267956 (w i)) 0).trans
    (Finset.sum_le_sum fun i _ => (C.w954380.w178083.dist_le_mul _ _).trans (by rw [NNReal.coe_one, one_mul]))
  linarith [abs_le.1 e1, abs_le.1 e2, w694113,
    w331419.w719620 C hg (fun i => w560912.w750666 (w i) A) w041845 hm w573381 A.coe_nonneg]
end

end w357961
