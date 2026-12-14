module
public import P.M05796
public import P.M19620
import P.M01722

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

open scoped NNReal BigOperators NumberField
namespace w883580.Field.v690086
open w357961 w357961.w080701 w357961.w903466 w883580.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem w128442 (h : v166225 L) {σ : Type} [Fintype σ] {Γ : σ → Type} {w048350 : ∀ α, w131897 → Γ α} (hI : w380137 w048350)
    {x x' : σ → h.W.M.F} (hx : ∀ α, v050344 (w048350 α) (x α) ∧ w521195 (x α))
    (hx' : ∀ α, v050344 (w048350 α) (x' α) ∧ w521195 (x' α)) :
    dist (w381257 Finset.univ x) (w381257 Finset.univ x') ^ 2 = ∑ α, dist (x α) (x' α) ^ 2 ∧
      w530770 (w381257 Finset.univ x) (w381257 Finset.univ x') = ∑ α, w530770 (x α) (x' α) ∧
      w381257 Finset.univ x ⊞₂ w381257 Finset.univ x' = w381257 Finset.univ fun α => x α ⊞₂ x' α := by
  haveI : h.W.IsDense := h.w175832
  have hcone : ∀ α, w848504 {y : h.W.M.F | v050344 (w048350 α) y ∧ w521195 y} := by
    intro α
    refine ⟨⟨fun g _ => w834850 g, fun p _ => by simp⟩, ?_, ?_⟩
    · rintro c y ⟨hy, hm⟩
      refine ⟨fun g hg => ?_, h.w038301.2.2 c y hm⟩
      rw [smul_comm, hy g hg]
    · rintro y ⟨hy, hm⟩ z ⟨hz, hz'⟩
      refine ⟨fun g hg => ?_, h.w038301.2.1 y z hm hz'⟩
      rw [w497732, hy g hg, hz g hg]
  have hN : ∀ α, ∀ y ∈ {y : h.W.M.F | v050344 (w048350 α) y ∧ w521195 y}, w521195 y ∧ v050344 (w048350 α) y :=
    fun α y hy => ⟨hy.2, hy.1⟩
  have h0 : v050344 (fun _ : w131897 => ()) (0 : h.W.M.F) := fun g _ => w834850 g
  obtain ⟨-, hd, hip, w046396⟩ := w890687 (W := h.W) hI (v724198.w873154 (Loc.v361912 hI.1)) hcone hN hx hx' h0 h0
  simp only [w360789, dist_self, w087532] at hd hip
  exact ⟨by simpa using hd, by simpa using hip, w046396⟩

end w883580.Field.v690086
