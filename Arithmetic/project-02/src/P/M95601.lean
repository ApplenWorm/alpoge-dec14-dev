import P.M71733

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace w439130.w705092.v776857.w146692
open w772194 (v506607 w142498)

section Linear
variable {X : Type} {τ : ℂ → X} {φ ψ : X → ℝ} {a b : ℝ}

theorem w799392 (hφ : w253765 τ φ a) (hψ : w253765 τ ψ b) : w253765 τ (φ + ψ) (a + b) := by
  obtain ⟨c, hc⟩ := hφ
  obtain ⟨d, hd⟩ := hψ
  refine ⟨c + d, ?_⟩
  filter_upwards [hc, hd] with s hs hs'
  refine le_trans (le_of_eq ?_) ((abs_add_le _ _).trans (add_le_add hs hs'))
  congr 1
  rw [Pi.add_apply]
  ring

theorem w604737 (c : ℝ) (hφ : w253765 τ φ a) : w253765 τ (c • φ) (c * a) := by
  obtain ⟨d, hd⟩ := hφ
  refine ⟨|c| * d, ?_⟩
  filter_upwards [hd] with s hs
  rw [Pi.smul_apply, smul_eq_mul, mul_assoc, ← mul_sub, abs_mul]
  exact mul_le_mul_of_nonneg_left hs (abs_nonneg c)

end Linear

variable {X : Type} [TopologicalSpace X] {C : w166840 X 1} {k : ℕ} {β : Fin k → Option ℂ} {e : Fin k → ℕ}
  {σ : Fin k → ℂ → X} {r : ℝ}

theorem w245662 (sh : w742713) (hC : C.w169128) (h : C.w038698 β e σ r) {B : X → ℝ}
    (hB : C.w026923 B) (i : Fin k) : ∃ a : ℤ, w253765 (σ i) B a := by
  obtain ⟨m, W, hW, hB⟩ := hB
  have w976298 : ∀ᶠ s in 𝓝[≠] (0 : ℂ), σ i s ∈ C.Ω := by
    filter_upwards [v728938.w090159 (h.2.2.1 i).1 h.1] with s hs using ((h.2.2.1 i).2.2.2 s hs).1
  obtain ⟨a, c, hc⟩ := w270047 (g := fun j => W j ∘ σ i)
    (fun j => w014690 sh hC h (hW j) i) (w976298.mono fun s hs => (hB _ hs).1)
  refine ⟨a, c, ?_⟩
  filter_upwards [w976298, hc] with s hs hs'
  rwa [(hB _ hs).2]

theorem w492448 (sh : w742713) (hC : C.w169128) (h : C.w038698 β e σ r) {φ : X → ℝ}
    (hφ : C.v414791 φ) (i : Fin k) : ∃ a : ℤ, w253765 (σ i) φ a := by
  obtain ⟨B, B', hB, hB', rfl⟩ := hφ
  obtain ⟨a, ha⟩ := w245662 sh hC h hB i
  obtain ⟨a', ha'⟩ := w245662 sh hC h hB' i
  refine ⟨a - a', ?_⟩
  simpa [sub_eq_add_neg] using w799392 ha (w604737 (-1) ha')

theorem w655095 (sh : w742713) (hC : C.w169128) (h : C.w038698 β e σ r) {φ : X → ℝ}
    (hφ : C.w021741 φ) (i : Fin k) : ∃ a, w253765 (σ i) φ a := by
  induction hφ using Submodule.span_induction with
  | mem B hB => exact (w245662 sh hC h hB i).elim fun a ha => ⟨a, ha⟩
  | zero => exact ⟨0, 0, by simp⟩
  | add φ ψ _ _ hφ hψ => exact hφ.elim fun a ha => hψ.elim fun b hb => ⟨_, w799392 ha hb⟩
  | smul c φ _ hφ => exact hφ.elim fun a ha => ⟨_, w604737 c ha⟩

end w439130.w705092.v776857.w146692
