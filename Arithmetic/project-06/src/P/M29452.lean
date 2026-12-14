import P.M89658
import P.M40766

noncomputable section
namespace w439130.w906888.w682013.v992012
open w357961 w357961.w075803
open w439130.E (v936915 w932892 w060389)
open w439130.E.w816080 (v987712)

namespace w573220

private theorem w788815 {σ τ C : Type} (f : τ → σ)
    (Z : σ × C → v936915) (p : ℝ) :
    w932892 (w060389 1 (Z ∘ Prod.map f id)) (v987712 (fun v => v ∘ Prod.map f id) Z) ((0 : ℕ) * p) := by
  have h : ∀ ω, ¬∃ x, w060389 1 (Z ∘ Prod.map f id) x ω ≠ v987712 (fun v => v ∘ Prod.map f id) Z x ω := by
    rintro ω ⟨x, hx⟩
    refine hx ?_
    simp only [w060389, v987712, w080701.w361524.mpr (one_mem _)]
    rfl
  simp only [w932892, Nat.cast_zero, zero_mul]
  exact (w080701.w063112.w030168 h).le

end w573220

theorem w636221 : w151578 := by
  intro w411657 w656394 w806775 w889512 A n K hK σ _ _ _ τ _ _ _ f Z a b y e i c w512847 hf hint hab
    w579418 hrep
  have hrows := (w889512 K).1 σ
  have hsub : K.w765278 Z (K.w581994 σ ∘ f) b y e i c := by
    have h := (w806775 K hK (Z ∘ Prod.map f id) (K.w581994 τ)).carry Z (fun v => v ∘ Prod.map f id)
      (K.w581994 σ ∘ f) 1 b y e i 0 c (fun _ => w512847 _) (w573220.w788815 f Z _)
      (hrows.comp f hf hint) hrep
    rwa [one_smul] at h
  refine ⟨hsub.1, (w411657 K.S).mono hsub.2 le_rfl fun P hP w188411 => ⟨hrows.frame P, fun E hE => ?_⟩⟩
  rw [((w656394 K.S P (K.w581994 σ) E hP (hrows.frame P) hE.1).sub f a b hf hab w579418).2]
  exact w188411.2 E hE

end w439130.w906888.w682013.v992012
