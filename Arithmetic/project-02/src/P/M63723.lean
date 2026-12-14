import P.M31453

noncomputable section
namespace w439130.v240138.w404071
open w563048.V

variable {k F : Type} [Field k] [IsAlgClosed k] [Field F] [Algebra k F] [w523590 k F]

theorem v153280 {D : w385141 k F} (hD : 2 * (w236986 k F : ℤ) - 1 ≤ D.degree) :
    (v750528 D : ℤ) + w236986 k F = D.degree + 1 := by
  obtain ⟨ω, W, hW⟩ := w613443 (k := k) (F := F)
  have c := hW.v599583
  obtain ⟨t, ht, -⟩ := w523590.ex (k := k) (F := F)
  have d := c.v957260.1
  have z : v750528 (W - D) = 0 := by
    have : (W - D).degree < 0 := by simp; omega
    rw [v750528, (w094055.w628217.mk ht).w947708 this]
    simp
  have := c D
  rw [z] at this
  simpa using this

theorem approx {D E : w385141 k F} (hE : E ≤ D) (h : 2 * (w236986 k F : ℤ) - 1 ≤ E.degree) {α : v921748 k F → F}
    (hα : α ∈ w691908 D) : ∃ x ∈ w169090 D, (α - fun _ => x) ∈ w691908 E := by
  have top := w874936 (v153280 h)
  have m : (⟨α, D, hα⟩ : w365380 k F) ∈ w560085 E := top ▸ Submodule.mem_top
  obtain ⟨f, hf⟩ := w058798.1 m
  refine ⟨f, ?_, hf⟩
  change (fun _ => f) ∈ w691908 D
  have e : (fun _ => f) = α - (α - fun _ => f) := by abel
  rw [e]
  exact sub_mem hα (w998826 hE hf)

end w439130.v240138.w404071

namespace w439130.v240138

theorem w934093 (_h : w871165) : w090445 := by
  intro K L _ _ _ _ _ _
  exact ⟨fun D hD => w404071.v153280 hD, fun D E hE h α hα => w404071.approx hE h hα⟩

end w439130.v240138
