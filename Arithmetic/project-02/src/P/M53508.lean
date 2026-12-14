module
public import P.M52652

@[expose] public section

noncomputable section

open w563048.V IntermediateField
open scoped WithZero

namespace w655421

variable {k F : Type} [Field k] [IsAlgClosed k] [Field F] [Algebra k F] [w523590 k F]

theorem w593090 {x : F} (hx : w903725 k x) (D : w385141 k F) {α : v921748 k F → F}
    (hα : α ∈ w365380 k F)
    (h0 : ∀ h ∈ w169090 (w963748 k x - D), ∑ᶠ P : v921748 k F, v711957 k x P (α P * h) = 0) :
    ∃ f : F, (α - fun _ => f) ∈ w691908 D := by
  classical
  obtain ⟨ω, hω, hres⟩ := w823919 hx
  set W := w963748 k x
  by_contra w713276
  let α' : w365380 k F := ⟨α, hα⟩
  have hα' : α' ∉ w560085 D := fun h => w713276 (w058798.1 h)
  obtain ⟨η, hη, w428092⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hα' inferInstance
  have w282593 : η ∈ (w560085 D).dualAnnihilator :=
    (Submodule.mem_dualAnnihilator _).2 fun β hβ => by
      have := Submodule.mem_map_of_mem (f := η) hβ
      rwa [w428092, Submodule.mem_bot] at this
  let ω' : Module.Dual k (w365380 k F) := ω ∘ₗ (w365380 k F).subtype.restrictScalars k
  have m : ∀ E, ω' ∈ (w560085 E).dualAnnihilator ↔ E ≤ W := fun E => w281307.trans
    ((and_iff_right hω.const).trans
      (Iff.trans ⟨fun a β b => a ⟨β, _, b⟩ b, fun a β => a β⟩ (hω.kill E)))
  obtain ⟨P⟩ : Nonempty (v921748 k F) := inferInstance
  have n : ω' ≠ 0 := fun z => by simpa using (m (W + v749107 P)).1 (z ▸ zero_mem _) P
  obtain ⟨f, hf⟩ := w813837 ((m (D ⊓ W)).2 inf_le_right)
    (Submodule.dualAnnihilator_anti
      (Submodule.comap_mono (sup_le_sup_right (w998826 (inf_le_left (a := D))) _)) w282593) n
  have w524057 : f ∈ w169090 (W - D) := by
    rcases eq_or_ne f 0 with rfl | w085608
    · exact zero_mem _
    have := w712191 (hf ▸ w282593) ((w756711 (D := w269440 k f) (inv_ne_zero w085608)).2 (by
      rw [← w837436 (inv_ne_zero w085608) w085608, inv_mul_cancel₀ w085608, w823434.2 ⟨1, map_one _⟩]))
    rw [show w810203 (w810203 ω' f) f⁻¹ = ω' from LinearMap.ext fun β => by simp [w523681, w085608], m] at this
    rw [w756711 w085608, ← add_sub_assoc, sub_nonneg, add_comm]
    exact sub_le_iff_le_add.1 this
  apply hη
  rw [← hf, w523681]
  change ω (f • α) = 0
  rw [hres _ ((w365380 k F).smul_mem f hα)]
  simpa [mul_comm] using h0 f w524057

end w655421
