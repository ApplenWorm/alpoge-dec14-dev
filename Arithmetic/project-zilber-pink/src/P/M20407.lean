module
public import P.M30227
import P.M01722

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

open scoped NNReal BigOperators
namespace w883580
open w357961 w357961.w080701 w357961.w903466

theorem w128442 (A : v746865) {σ : Type} [Fintype σ] {Γ : σ → Type} {w048350 : ∀ α, w131897 → Γ α} (h : w380137 w048350)
    {x x' : σ → A.M.F} (hx : ∀ α, v050344 (w048350 α) (x α) ∧ (x α).v463997 = 0)
    (hx' : ∀ α, v050344 (w048350 α) (x' α) ∧ (x' α).v463997 = 0) :
    dist (w381257 Finset.univ x) (w381257 Finset.univ x') ^ 2 = ∑ α, dist (x α) (x' α) ^ 2 ∧
      w530770 (w381257 Finset.univ x) (w381257 Finset.univ x') = ∑ α, w530770 (x α) (x' α) ∧
      w381257 Finset.univ x ⊞₂ w381257 Finset.univ x' = w381257 Finset.univ fun α => x α ⊞₂ x' α := by
  have hcone : ∀ α, w848504 {y : A.M.F | v050344 (w048350 α) y ∧ y.v463997 = 0} := by
    intro α
    refine ⟨⟨fun g _ => w834850 g, w560912.w745794⟩, ?_, ?_⟩
    · rintro c y ⟨hy, hm⟩
      refine ⟨fun g hg => ?_, ?_⟩
      · rw [smul_comm, hy g hg]
      · rw [w560912.w064075, hm, mul_zero]
    · rintro y ⟨hy, hm⟩ z ⟨hz, hz'⟩
      refine ⟨fun g hg => ?_, ?_⟩
      · rw [w497732, hy g hg, hz g hg]
      · rw [w560912.w115079, hm, hz', add_zero]
  have hN : ∀ α, ∀ y ∈ {y : A.M.F | v050344 (w048350 α) y ∧ y.v463997 = 0}, w521195 y ∧ v050344 (w048350 α) y :=
    fun α y hy => ⟨w518011 hy.2, hy.1⟩
  have h0 : v050344 (fun _ : w131897 => ()) (0 : A.M.F) := fun g _ => w834850 g
  obtain ⟨-, hd, hip, w046396⟩ := w890687 (W := A.tow058570) h (v724198.w873154 (Loc.v361912 h.1)) hcone hN hx hx' h0 h0
  simp only [w360789, dist_self, w087532] at hd hip
  exact ⟨by simpa using hd, by simpa using hip, w046396⟩

end w883580
