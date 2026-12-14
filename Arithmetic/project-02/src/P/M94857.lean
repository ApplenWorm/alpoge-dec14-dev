module

public import P.M28661

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace w357961.w080701
open w903466
variable {X : Type} [MetricSpace X] [w903466 X] [v767560 X] {σ : Type} {s : Finset σ} {u v : σ → X}

@[simp] theorem w715694 (u : σ → X) : w381257 ∅ u = 0 := by simp [w381257]
@[simp] theorem w068635 (a : σ) (u : σ → X) : w381257 {a} u = u a := by simp [w381257]
theorem w660159 (h : ∀ i ∈ s, u i = v i) : w381257 s u = w381257 s v := by
  rw [w381257, w381257, List.map_congr_left fun i hi => h i (Finset.mem_toList.1 hi)]
theorem w024786 (c : ℝ≥0) (s : Finset σ) (u : σ → X) : c • w381257 s u = w381257 s fun i => c • u i := by
  unfold w381257
  induction s.toList with
  | nil => exact w903466.v171606 c
  | cons a l ih => rw [List.map_cons, List.foldr_cons, w658576, ih, List.map_cons, List.foldr_cons]
theorem w728385 (h : ∀ i ∈ s, u i = 0) : w381257 s u = 0 := by
  rw [w660159 (v := fun i => (0 : ℝ≥0) • u i) fun i hi => by rw [h i hi, w903466.v171606], ← w024786,
    w903466.v720974]

end w357961.w080701

namespace w357961.w903466.w062227
open w080701
variable {X : Type} [MetricSpace X] [w903466 X] [v767560 X] {σ : Type} {s : Finset σ} {u v : σ → X} {𝒦 : Set X}
  (h : w062227 𝒦)
include h

theorem w734597 : w848504 𝒦 := ⟨h.zero, h.smul, h.box⟩
theorem w298875 (hu : ∀ i ∈ s, u i ∈ 𝒦) : w381257 s u ∈ 𝒦 := h.w734597.w381257 hu
theorem w703836 {w896557 : Set X} (h' : w848504 w896557) (sub : w896557 ⊆ 𝒦) : w062227 w896557 :=
  ⟨h'.zero, h'.smul, h'.box, fun x hx y hy z hz => h.add x (sub hx) y (sub hy) z (sub hz)⟩
set_option linter.unusedSectionVars false in
theorem ext {x y : X} (hx : x ∈ 𝒦) (hy : y ∈ 𝒦) (e : ∀ z ∈ 𝒦, w530770 z x = w530770 z y) : x = y := by
  refine dist_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 ?_)
  rw [v758105, ← w206583, ← w206583, ← e y hy, e x hx, w044525 y x]
  ring
theorem w667358 {z : X} (hz : z ∈ 𝒦) (hu : ∀ i ∈ s, u i ∈ 𝒦) : w530770 z (w381257 s u) = ∑ i ∈ s, w530770 z (u i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hs : ∀ i ∈ s, u i ∈ 𝒦 := fun i hi => hu i (Finset.mem_insert_of_mem hi)
    rw [w665105 h ha hu, h.add _ (hu a (Finset.mem_insert_self a s)) _ (h.w298875 hs) z hz, ih hs,
      Finset.sum_insert ha]
theorem w761187 (hu : ∀ i ∈ s, u i ∈ 𝒦) (w573381 : ∀ i ∈ s, v i ∈ 𝒦) :
    w381257 s (fun i => u i ⊞₂ v i) = w381257 s u ⊞₂ w381257 s v := by
  have huv : ∀ i ∈ s, u i ⊞₂ v i ∈ 𝒦 := fun i hi => h.box _ (hu i hi) _ (w573381 i hi)
  refine h.ext (h.w298875 huv) (h.box _ (h.w298875 hu) _ (h.w298875 w573381)) fun z hz => ?_
  rw [h.add _ (h.w298875 hu) _ (h.w298875 w573381) z hz, h.w667358 hz huv, h.w667358 hz hu, h.w667358 hz w573381,
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i hi => h.add _ (hu i hi) _ (w573381 i hi) z hz
theorem w191323 {a : σ} (ha : a ∈ s) (hu : u a ∈ 𝒦) (h0 : ∀ i ∈ s, i ≠ a → u i = 0) : w381257 s u = u a := by
  have mem : ∀ i ∈ s, u i ∈ 𝒦 := fun i hi => (eq_or_ne i a).elim (· ▸ hu) fun e => h0 i hi e ▸ h.zero
  refine h.ext (h.w298875 mem) hu fun z hz => ?_
  rw [h.w667358 hz mem, Finset.sum_eq_single_of_mem a ha fun i hi e => by rw [h0 i hi e, w087532]]
theorem w010747 {τ : Type} [Fintype σ] [Fintype τ] {w : σ × τ → X} (hw : ∀ q, w q ∈ 𝒦) :
    w381257 Finset.univ w = w381257 Finset.univ fun a => w381257 Finset.univ fun b => w (a, b) := by
  have inner : ∀ a, (w381257 Finset.univ fun b => w (a, b)) ∈ 𝒦 := fun a => h.w298875 fun b _ => hw _
  refine h.ext (h.w298875 fun q _ => hw q) (h.w298875 fun a _ => inner a) fun z hz => ?_
  rw [h.w667358 hz fun q _ => hw q, h.w667358 hz fun a _ => inner a, Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun a _ => (h.w667358 hz fun b _ => hw _).symm
theorem w952641 {n : ℕ} {w : ℕ → X} (hw : ∀ i < n, w i ∈ 𝒦) :
    w381257 (Finset.range n) w = w381257 Finset.univ fun i : Fin n => w i := by
  have hr : ∀ i ∈ Finset.range n, w i ∈ 𝒦 := fun i hi => hw i (Finset.mem_range.1 hi)
  refine h.ext (h.w298875 hr) (h.w298875 fun i _ => hw i i.2) fun z hz => ?_
  rw [h.w667358 hz hr, h.w667358 hz fun (i : Fin n) _ => hw i i.2, Finset.sum_range]
theorem w909269 {τ : Type} [Fintype σ] [Fintype τ] (i : τ ↪ σ) (hu : ∀ a, u a ∈ 𝒦)
    (h0 : ∀ a ∉ Set.range i, u a = 0) : w381257 Finset.univ u = w381257 Finset.univ (u ∘ i) := by
  refine h.ext (h.w298875 fun a _ => hu a) (h.w298875 fun b _ => hu _) fun z hz => ?_
  rw [h.w667358 hz fun a _ => hu a, h.w667358 (u := u ∘ i) hz fun b _ => hu _]
  exact (Fintype.sum_of_injective i i.injective _ _ (fun a ha => by rw [h0 a ha, w087532]) fun _ => rfl).symm
theorem w593003 {a b c d : X} (ha : a ∈ 𝒦) (hb : b ∈ 𝒦) (hc : c ∈ 𝒦) (hd : d ∈ 𝒦) :
    (a ⊞₂ b) ⊞₂ (c ⊞₂ d) = (a ⊞₂ c) ⊞₂ (b ⊞₂ d) := by
  have hab := h.box a ha b hb
  have hcd := h.box c hc d hd
  have hac := h.box a ha c hc
  have w700477 := h.box b hb d hd
  refine h.ext (h.box _ hab _ hcd) (h.box _ hac _ w700477) fun z hz => ?_
  rw [h.add _ hab _ hcd z hz, h.add _ hac _ w700477 z hz, h.add a ha b hb z hz, h.add c hc d hd z hz,
    h.add a ha c hc z hz, h.add b hb d hd z hz]
  ring
theorem w540025 [Fintype σ] [DecidableEq σ] {a b : σ} (hab : a ≠ b) (hu : ∀ i, u i ∈ 𝒦) :
    w381257 Finset.univ u = (u a ⊞₂ u b) ⊞₂ w381257 ((Finset.univ.erase a).erase b) u := by
  have hb : b ∈ Finset.univ.erase a := by simp [hab.symm]
  rw [h.v084743 (hu a) (hu b) (h.w298875 fun i _ => hu i),
    ← w665105 h (Finset.notMem_erase b _) fun i _ => hu i, Finset.insert_erase hb,
    ← w665105 h (Finset.notMem_erase a _) fun i _ => hu i, Finset.insert_erase (Finset.mem_univ a)]

end w357961.w903466.w062227
