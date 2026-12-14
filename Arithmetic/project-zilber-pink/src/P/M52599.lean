module

public import P.M41576
public import P.M94857

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace w357961
open w903466 v767560 w080701
variable {X : Type} [MetricSpace X] [w903466 X] [v767560 X] {σ τ : Type}

namespace w903466.w062227
variable {𝒦 : Set X} (h : w062227 𝒦)
include h
theorem w159539 {s : Finset σ} {t : Finset τ} {u : σ → X} {v : τ → X} (hu : ∀ i ∈ s, u i ∈ 𝒦)
    (w573381 : ∀ i ∈ t, v i ∈ 𝒦) (e : ∀ z ∈ 𝒦, ∑ i ∈ s, w530770 z (u i) = ∑ i ∈ t, w530770 z (v i)) :
    w381257 s u = w381257 t v :=
  h.ext (h.w298875 hu) (h.w298875 w573381) fun z hz => by
    rw [h.w667358 hz hu, h.w667358 hz w573381, e z hz]
theorem w132189 {s : Finset σ} {t : Finset τ} {u : σ → τ → X}
    (hu : ∀ i ∈ s, ∀ k ∈ t, u i k ∈ 𝒦) :
    (w381257 s fun i => w381257 t fun k => u i k) = w381257 t fun k => w381257 s fun i => u i k := by
  refine h.w159539 (fun i hi => h.w298875 (hu i hi))
    (fun k hk => h.w298875 fun i hi => hu i hi k hk) fun z hz => ?_
  rw [Finset.sum_congr rfl fun i hi => h.w667358 hz (hu i hi),
    Finset.sum_congr rfl fun k hk => h.w667358 hz fun i hi => hu i hi k hk, Finset.sum_comm]
theorem w300962 [DecidableEq σ] {s t : Finset σ} (hd : Disjoint s t) {u : σ → X}
    (hu : ∀ i ∈ s ∪ t, u i ∈ 𝒦) : w381257 (s ∪ t) u = w381257 s u ⊞₂ w381257 t u := by
  have hs : ∀ i ∈ s, u i ∈ 𝒦 := fun i hi => hu i (Finset.mem_union_left t hi)
  have ht : ∀ i ∈ t, u i ∈ 𝒦 := fun i hi => hu i (Finset.mem_union_right s hi)
  refine h.ext (h.w298875 hu) (h.box _ (h.w298875 hs) _ (h.w298875 ht)) fun z hz => ?_
  rw [h.add _ (h.w298875 hs) _ (h.w298875 ht) z hz, h.w667358 hz hu, h.w667358 hz hs,
    h.w667358 hz ht, Finset.sum_union hd]
theorem w200271 (f : τ ↪ σ) {t : Finset τ} {u : σ → X} (hu : ∀ i ∈ t, u (f i) ∈ 𝒦) :
    w381257 (t.map f) u = w381257 t fun i => u (f i) := by
  have hu' : ∀ i ∈ t.map f, u i ∈ 𝒦 := by
    simpa only [Finset.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂] using hu
  exact h.w159539 hu' hu fun z _ => Finset.sum_map t f _
theorem w456797 {s : Finset σ} {t : Finset τ} {u : σ → X} {v : τ → X} (hu : ∀ i ∈ s, u i ∈ 𝒦)
    (w573381 : ∀ i ∈ t, v i ∈ 𝒦) : w530770 (w381257 s u) (w381257 t v) = ∑ i ∈ s, ∑ k ∈ t, w530770 (u i) (v k) := by
  rw [h.w667358 (h.w298875 hu) w573381, Finset.sum_comm]
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [w044525, h.w667358 (w573381 k hk) hu]
  exact Finset.sum_congr rfl fun i _ => w044525 _ _
end w903466.w062227

namespace w080701
variable {K : Type} [Field K] {M : w322504.{0} K}
theorem w975095 (s : Finset σ) (x : M.F) : (w381257 s fun _ => x) = (s.card : ℝ≥0) • x := by
  have hp := w717349 x x
  have mem : ∀ c : ℝ≥0, c • x ∈ {y | ∃ a b : ℝ≥0, y = a • x ⊞₂ b • x} :=
    fun c => ⟨c, 0, by rw [w903466.v720974, w360789]⟩
  have hx : x ∈ {y | ∃ a b : ℝ≥0, y = a • x ⊞₂ b • x} := by simpa using mem 1
  refine hp.ext (hp.w298875 fun _ _ => hx) (mem _) fun z hz => ?_
  rw [hp.w667358 hz fun _ _ => hx, w659468, Finset.sum_const, nsmul_eq_mul]
  rfl
theorem w441121 (u : Fin 2 → M.F) : w381257 Finset.univ u = u 0 ⊞₂ u 1 := by
  have hp := w717349 (u 0) (u 1)
  have h0 : u 0 ∈ {y | ∃ a b : ℝ≥0, y = a • u 0 ⊞₂ b • u 1} :=
    ⟨1, 0, by rw [w903466.v720974, w360789, one_smul]⟩
  have h1 : u 1 ∈ {y | ∃ a b : ℝ≥0, y = a • u 0 ⊞₂ b • u 1} :=
    ⟨0, 1, by rw [w903466.v720974, w305512, one_smul]⟩
  have hu : ∀ i, u i ∈ {y | ∃ a b : ℝ≥0, y = a • u 0 ⊞₂ b • u 1} := fun i => by
    fin_cases i
    exacts [h0, h1]
  rw [show (Finset.univ : Finset (Fin 2)) = insert 0 {1} by decide,
    w665105 hp (by decide) fun i _ => hu i, w068635]
end w080701

end w357961
