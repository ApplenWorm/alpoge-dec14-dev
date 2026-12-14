module
public import P.M53508
public import P.M36473

@[expose] public section

noncomputable section

open w563048.V w655421 Polynomial IntermediateField
open scoped WithZero Polynomial.Bivariate

namespace w439130.w250134

variable {k F : Type} [Field k] [IsAlgClosed k] [Field F] [Algebra k F] [w523590 k F]

variable (k) in
def w081683 (x : F) (α : v921748 k F → F) : k := ∑ᶠ P : v921748 k F, v711957 k x P (α P)

theorem w749564 {α β : v921748 k F → F} (hα : α ∈ w365380 k F) (hβ : β ∈ w365380 k F) : α * β ∈ w365380 k F := by
  obtain ⟨D, hD⟩ := hα
  obtain ⟨E, hE⟩ := hβ
  exact ⟨D + E, fun P => by
    simpa [map_mul, WithZero.exp_add] using mul_le_mul' (hD P) (hE P)⟩

theorem w975785 {α : v921748 k F → F} (hα : α ∈ w365380 k F) (n : ℕ) : α ^ n ∈ w365380 k F := by
  induction n with
  | zero => rw [pow_zero]; exact w726293 1
  | succ n ih => simpa [pow_succ] using w749564 ih hα

theorem w097832 {α : v921748 k F → F} (hα : α ∈ w365380 k F) (c : k) : c • α ∈ w365380 k F := by
  obtain ⟨D, hD⟩ := hα
  exact ⟨D, (w691908 D).smul_mem c hD⟩

theorem w929163 {α : v921748 k F → F} (h : {P : v921748 k F | ¬ P.1 (α P) ≤ 1}.Finite) :
    α ∈ w365380 k F := by
  classical
  refine ⟨Finsupp.onFinset h.toFinset
    (fun P => if P ∈ h.toFinset then WithZero.log (P.1 (α P)) else 0)
    (fun P hP => by by_contra hc; exact hP (ite_eq_right hc)), fun P => ?_⟩
  rw [Finsupp.onFinset_apply]
  split_ifs with hP
  · have hS : ¬ P.1 (α P) ≤ 1 := by simpa using hP
    have h0 : P.1 (α P) ≠ 0 := fun e => hS (e ▸ zero_le)
    rw [WithZero.exp_log h0]
  · have hS : P.1 (α P) ≤ 1 := by simpa using hP
    simpa using hS

variable {x : F} (hx : w903725 k x)
include hx

private theorem w613443 : ∃ ω : (v921748 k F → F) →ₗ[k] k, w028951 ω (w963748 k x) ∧
    ∀ α ∈ w365380 k F, w081683 k x α = ω α := by
  obtain ⟨ω, hW, hω⟩ := w823919 hx
  exact ⟨ω, hW, fun α hα => (hω α hα).symm⟩

theorem w028457 {α β : v921748 k F → F} (hα : α ∈ w365380 k F) (hβ : β ∈ w365380 k F) :
    w081683 k x (α + β) = w081683 k x α + w081683 k x β := by
  obtain ⟨ω, -, hω⟩ := w613443 hx
  rw [hω _ (add_mem hα hβ), hω _ hα, hω _ hβ, map_add]

theorem w115373 {α : v921748 k F → F} (hα : α ∈ w365380 k F) (c : k) :
    w081683 k x (c • α) = c * w081683 k x α := by
  obtain ⟨ω, -, hω⟩ := w613443 hx
  rw [hω _ (w097832 hα c), hω _ hα, map_smul, smul_eq_mul]

theorem w020672 {α β : v921748 k F → F} (hα : α ∈ w365380 k F) (hβ : β ∈ w365380 k F) :
    w081683 k x (α - β) = w081683 k x α - w081683 k x β := by
  obtain ⟨ω, -, hω⟩ := w613443 hx
  rw [hω _ (sub_mem hα hβ), hω _ hα, hω _ hβ, map_sub]

theorem w283468 {ι : Type} (s : Finset ι) {α : ι → v921748 k F → F} (hα : ∀ i ∈ s, α i ∈ w365380 k F) :
    w081683 k x (∑ i ∈ s, α i) = ∑ i ∈ s, w081683 k x (α i) := by
  obtain ⟨ω, -, hω⟩ := w613443 hx
  rw [hω _ (Submodule.sum_mem _ hα), map_sum]
  exact Finset.sum_congr rfl fun i hi => (hω _ (hα i hi)).symm

theorem w196726 (f : F) : w081683 k x (fun _ => f) = 0 := by
  obtain ⟨ω, hW, hω⟩ := w613443 hx
  rw [hω _ (w726293 f), hW.const]

theorem w333774 {α : v921748 k F → F} (hα : α ∈ w691908 (w963748 k x)) :
    w081683 k x α = 0 := by
  obtain ⟨ω, hW, hω⟩ := w613443 hx
  rw [hω _ ⟨_, hα⟩]
  exact (hW.kill _).2 le_rfl α hα

theorem w864344 {t : F} (ht : w903725 k t) (α : v921748 k F → F) :
    w081683 k t α = w081683 k x (w093574 k x t • α) := by
  unfold w081683
  refine finsum_congr fun P => ?_
  rw [w373720 hx ht P, Pi.smul_apply, smul_eq_mul, mul_comm]

theorem w060696 {α : v921748 k F → F} (hα : α ∈ w365380 k F) :
    ∃ φ : F →ₗ[k] k, ∀ h : F, φ h = w081683 k x (h • α) := by
  obtain ⟨ω, -, hω⟩ := w613443 hx
  refine ⟨ω ∘ₗ LinearMap.smulRight (LinearMap.id : F →ₗ[k] F) α, fun h => ?_⟩
  rw [hω _ ((w365380 k F).smul_mem h hα)]
  rfl

theorem w813036 (B : w385141 k F) {α : v921748 k F → F} (hα : α ∈ w365380 k F)
    (h0 : ∀ h ∈ w169090 (w963748 k x - B), w081683 k x (h • α) = 0) :
    ∃ f : F, (α - fun _ => f) ∈ w691908 B := by
  refine w593090 hx B hα fun h hh => ?_
  simpa [w081683, mul_comm] using h0 h hh

end w439130.w250134
