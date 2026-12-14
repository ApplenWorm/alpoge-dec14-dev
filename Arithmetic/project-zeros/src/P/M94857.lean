module

public import P.M28661

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace w357961.w080701
open w903466
variable {X : Type} [MetricSpace X] [w903466 X] [v767560 X] {σ : Type} {s : Finset σ} {u v : σ → X}

private theorem w693284 (c : ℝ≥0) (l : List X) :
    c • l.foldr (· ⊞₂ ·) 0 = (l.map (c • ·)).foldr (· ⊞₂ ·) 0 := by
  induction l with
  | nil => simp
  | cons x l ih => simp [w903466.w658576, ih]

@[simp] theorem w715694 (u : σ → X) : w381257 ∅ u = 0 := by simp [w381257]
@[simp] theorem w068635 (a : σ) (u : σ → X) : w381257 {a} u = u a := by simp [w381257]
theorem w660159 (h : ∀ i ∈ s, u i = v i) : w381257 s u = w381257 s v := by
  unfold w381257
  rw [List.map_congr_left fun i hi => h i (Finset.mem_toList.1 hi)]
theorem w024786 (c : ℝ≥0) (s : Finset σ) (u : σ → X) :
    c • w381257 s u = w381257 s fun i => c • u i := by
  simp only [w381257, w693284, List.map_map]
  rfl
theorem w728385 (h : ∀ i ∈ s, u i = 0) : w381257 s u = 0 := by
  rw [w660159 (v := fun i => (0 : ℝ≥0) • u i) fun i hi => by simp [h i hi], ← w024786,
    w903466.v720974]

end w357961.w080701

namespace w357961.w903466.w062227
open w080701
variable {X : Type} [MetricSpace X] [w903466 X] [v767560 X] {σ : Type} {s : Finset σ} {u v : σ → X}
  {𝒦 : Set X} (h : w062227 𝒦)
include h

theorem w734597 : w848504 𝒦 := ⟨h.zero, h.smul, h.box⟩
theorem w298875 (hu : ∀ i ∈ s, u i ∈ 𝒦) : w381257 s u ∈ 𝒦 := h.w734597.w381257 hu
theorem w703836 {w896557 : Set X} (h' : w848504 w896557) (sub : w896557 ⊆ 𝒦) : w062227 w896557 :=
  ⟨h'.zero, h'.smul, h'.box, fun x hx y hy z hz => h.add x (sub hx) y (sub hy) z (sub hz)⟩
theorem ext {x y : X} (hx : x ∈ 𝒦) (hy : y ∈ 𝒦) (e : ∀ z ∈ 𝒦, w530770 z x = w530770 z y) : x = y := by
  have hxy : dist x y ^ 2 = 0 := by
    linarith [e x hx, e y hy, v758105 x y, w206583 x, w206583 y, w044525 y x]
  simpa using hxy
theorem w667358 {z : X} (hz : z ∈ 𝒦) (hu : ∀ i ∈ s, u i ∈ 𝒦) :
    w530770 z (w381257 s u) = ∑ i ∈ s, w530770 z (u i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have hs : ∀ i ∈ s, u i ∈ 𝒦 := fun i hi => hu i (Finset.mem_insert_of_mem hi)
    rw [w665105 h ha hu, h.add _ (hu a (Finset.mem_insert_self a s)) _ (h.w298875 hs) z hz,
      ih hs, Finset.sum_insert ha]
theorem w761187 (hu : ∀ i ∈ s, u i ∈ 𝒦) (w573381 : ∀ i ∈ s, v i ∈ 𝒦) :
    w381257 s (fun i => u i ⊞₂ v i) = w381257 s u ⊞₂ w381257 s v := by
  have hw : ∀ i ∈ s, u i ⊞₂ v i ∈ 𝒦 := fun i hi => h.box _ (hu i hi) _ (w573381 i hi)
  refine h.ext (h.w298875 hw) (h.box _ (h.w298875 hu) _ (h.w298875 w573381)) fun z hz => ?_
  rw [h.w667358 hz hw, h.add _ (h.w298875 hu) _ (h.w298875 w573381) z hz, h.w667358 hz hu,
    h.w667358 hz w573381, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i hi => h.add _ (hu i hi) _ (w573381 i hi) z hz
theorem w191323 {a : σ} (ha : a ∈ s) (hu : u a ∈ 𝒦) (h0 : ∀ i ∈ s, i ≠ a → u i = 0) :
    w381257 s u = u a := by
  have hu' : ∀ i ∈ s, u i ∈ 𝒦 := fun i hi => by
    by_cases hia : i = a
    · rw [hia]; exact hu
    · rw [h0 i hi hia]; exact h.zero
  refine h.ext (h.w298875 hu') hu fun z hz => ?_
  rw [h.w667358 hz hu']
  exact Finset.sum_eq_single_of_mem a ha fun i hi w713276 => by rw [h0 i hi w713276, w087532]
theorem w010747 {τ : Type} [Fintype σ] [Fintype τ] {w : σ × τ → X} (hw : ∀ q, w q ∈ 𝒦) :
    w381257 Finset.univ w = w381257 Finset.univ fun a => w381257 Finset.univ fun b => w (a, b) := by
  have w660186 : ∀ a ∈ (Finset.univ : Finset σ), w381257 Finset.univ (fun b : τ => w (a, b)) ∈ 𝒦 :=
    fun a _ => h.w298875 fun b _ => hw (a, b)
  refine h.ext (h.w298875 fun q _ => hw q) (h.w298875 w660186) fun z hz => ?_
  rw [h.w667358 hz fun q _ => hw q, h.w667358 hz w660186, Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun a _ => (h.w667358 hz fun b _ => hw (a, b)).symm
theorem w952641 {n : ℕ} {w : ℕ → X} (hw : ∀ i < n, w i ∈ 𝒦) :
    w381257 (Finset.range n) w = w381257 Finset.univ fun i : Fin n => w i := by
  have h1 : ∀ i ∈ Finset.range n, w i ∈ 𝒦 := fun i hi => hw i (Finset.mem_range.1 hi)
  have h2 : ∀ i ∈ (Finset.univ : Finset (Fin n)), w i ∈ 𝒦 := fun i _ => hw i i.2
  refine h.ext (h.w298875 h1) (h.w298875 h2) fun z hz => ?_
  rw [h.w667358 hz h1, h.w667358 hz h2, Fin.sum_univ_eq_sum_range (fun i => w530770 z (w i))]
theorem w909269 {τ : Type} [Fintype σ] [Fintype τ] (i : τ ↪ σ) (hu : ∀ a, u a ∈ 𝒦)
    (h0 : ∀ a ∉ Set.range i, u a = 0) : w381257 Finset.univ u = w381257 Finset.univ (u ∘ i) := by
  refine h.ext (h.w298875 fun a _ => hu a) (h.w298875 fun b _ => hu (i b)) fun z hz => ?_
  rw [h.w667358 hz fun a _ => hu a, h.w667358 (u := u ∘ i) hz fun b _ => hu (i b)]
  have hs : ∑ a ∈ Finset.univ.map i, w530770 z (u a) = ∑ a, w530770 z (u a) :=
    Finset.sum_subset (Finset.subset_univ _) fun a _ ha => by
      rw [h0 a (by simpa using ha), w087532]
  rw [← hs]
  exact Finset.sum_map _ _ _
theorem w593003 {a b c d : X} (ha : a ∈ 𝒦) (hb : b ∈ 𝒦) (hc : c ∈ 𝒦) (hd : d ∈ 𝒦) :
    (a ⊞₂ b) ⊞₂ (c ⊞₂ d) = (a ⊞₂ c) ⊞₂ (b ⊞₂ d) := by
  have m := h.box
  refine h.ext (m _ (m _ ha _ hb) _ (m _ hc _ hd)) (m _ (m _ ha _ hc) _ (m _ hb _ hd))
    fun z hz => ?_
  rw [h.add _ (m _ ha _ hb) _ (m _ hc _ hd) z hz, h.add _ (m _ ha _ hc) _ (m _ hb _ hd) z hz,
    h.add _ ha _ hb z hz, h.add _ hc _ hd z hz, h.add _ ha _ hc z hz, h.add _ hb _ hd z hz]
  ring
theorem w540025 [Fintype σ] [DecidableEq σ] {a b : σ} (hab : a ≠ b) (hu : ∀ i, u i ∈ 𝒦) :
    w381257 Finset.univ u = (u a ⊞₂ u b) ⊞₂ w381257 ((Finset.univ.erase a).erase b) u := by
  have hm : ∀ i ∈ (Finset.univ : Finset σ), u i ∈ 𝒦 := fun i _ => hu i
  have hr : ∀ i ∈ (Finset.univ.erase a).erase b, u i ∈ 𝒦 := fun i _ => hu i
  have hab' := h.box _ (hu a) _ (hu b)
  refine h.ext (h.w298875 hm) (h.box _ hab' _ (h.w298875 hr)) fun z hz => ?_
  rw [h.w667358 hz hm, h.add _ hab' _ (h.w298875 hr) z hz, h.add _ (hu a) _ (hu b) z hz,
    h.w667358 hz hr, ← Finset.add_sum_erase _ _ (Finset.mem_univ a),
    ← Finset.add_sum_erase _ _ (Finset.mem_erase.2 ⟨hab.symm, Finset.mem_univ b⟩)]
  ring

end w357961.w903466.w062227
