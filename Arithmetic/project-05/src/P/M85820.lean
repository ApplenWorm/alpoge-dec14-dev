module

public import P.M53094
public import P.M10269
import P.M94065

@[expose] public section

noncomputable section
namespace w357961.v174784.w998952
open v747052.Sub

def w256369 {C C' : Type} (f : C → C') : Tag C →o Tag C' := ⟨Tag.map f, fun _ _ h => ⟨congrArg f h.1, h.2⟩⟩

theorem w235386 {r : w879198 (w142571 w656522) (w142571 w656522)} (h : w333854 r) (ρ : w256928 r) {ι σ : Type} [Fintype ι]
    [Fintype σ] (v : Matrix σ ι ℚ) {x : ι → w142571 w656522} (hx : ∀ i, (x i).v887503) (b : ι → ℝ)
    {g : Equiv.Perm (v257026 w656522)} (hg : w663204 g) :
    ρ.M.rel ((w270753 v fun i => w289474 ρ ((x i).move g) 0 (b i)) ⊔ pow σ (ρ.K ⟨w142571.v665726, 0⟩))
        (pow σ (ρ.K ⟨w142571.v665726, 0⟩)) =
      ρ.M.rel ((w270753 v fun i => w289474 ρ (x i) 0 (b i)) ⊔ pow σ (ρ.K ⟨w142571.v665726, 0⟩))
        (pow σ (ρ.K ⟨w142571.v665726, 0⟩)) := by
  let val : Tag {y : w142571 w656522 // y.v887503} →o Tag (w142571 w656522) := w256369 Subtype.val
  let w043798 : Tag {y : w142571 w656522 // y.v887503} →o Tag (w142571 w656522) := w256369 fun y => y.1.move g
  let k₀ : Tag {y : w142571 w656522 // y.v887503} := ⟨⟨w142571.v665726, (w356567 ∅).1⟩, 0⟩
  have steps := w562864.w135937 v fun i => (ρ.pull val val).w741517 (ρ.pull w043798 w043798) k₀
    (fun y => ⟨w745815 (x i) y, w086548 (hx i) y⟩) 0 (b i)
  have w118672 := w256928.w003027.v557380 (c := 1) (fun b a m => (h.move (val ∘ b) (val ∘ a) m g (fun k => (b k).c.2)
    (fun i => (a i).c.2) hg).trans (one_mul _).symm) steps (w562864.w114570 k₀)
  rw [ENNReal.coe_one, one_mul] at w118672
  refine Eq.trans ?_ w118672
  change _ = ρ.M.rel ((w270753 v fun i => ρ.v036057 ⟨w142571.v665726.move g, 0⟩ (fun y => (w745815 (x i) y).move g) 0 (b i)) ⊔
    pow σ (ρ.K ⟨w142571.v665726.move g, 0⟩)) (pow σ (ρ.K ⟨w142571.v665726.move g, 0⟩))
  simp only [w903153, ← w228204]

end w357961.v174784.w998952
