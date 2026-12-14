module

public import P.M53094
public import P.M10269
import P.M94065

@[expose] public section

noncomputable section
namespace w357961.v174784.w998952
open v747052.Sub

def w256369 {C C' : Type} (f : C → C') : Tag C →o Tag C' :=
  ⟨Tag.map f, fun _ _ h => ⟨congrArg f h.1, h.2⟩⟩

theorem w235386 {r : w879198 (w142571 w656522) (w142571 w656522)} (h : w333854 r) (ρ : w256928 r)
    {ι σ : Type} [Fintype ι] [Fintype σ] (v : Matrix σ ι ℚ) {x : ι → w142571 w656522}
    (hx : ∀ i, (x i).v887503) (b : ι → ℝ) {g : Equiv.Perm (v257026 w656522)} (hg : w663204 g) :
    ρ.M.rel ((w270753 v fun i => w289474 ρ ((x i).move g) 0 (b i)) ⊔ pow σ (ρ.K ⟨w142571.v665726, 0⟩))
        (pow σ (ρ.K ⟨w142571.v665726, 0⟩)) =
      ρ.M.rel ((w270753 v fun i => w289474 ρ (x i) 0 (b i)) ⊔ pow σ (ρ.K ⟨w142571.v665726, 0⟩))
        (pow σ (ρ.K ⟨w142571.v665726, 0⟩)) := by
  let P := {y : w142571 w656522 // y.v887503}
  let f₁ : P → w142571 w656522 := Subtype.val
  let f₂ : P → w142571 w656522 := fun y => y.1.move g
  let ρ₂ := ρ.pull (w256369 f₂) (w256369 f₂)
  let z : Tag P := ⟨⟨w142571.v665726, (w356567 ∅).1⟩, 0⟩
  let γ : ι → ℝ → P := fun i y => ⟨w745815 (x i) y, w086548 (hx i) y⟩
  have hc := w256928.w003027.v557380 (c := 1) (by
      intro _ _ _ _ b a m; rw [one_mul]
      exact h.move (Tag.map f₁ ∘ b) (Tag.map f₁ ∘ a) m g (fun k => (b k).c.2) (fun i => (a i).c.2)
        hg)
    (w562864.w135937 v fun i =>
      w256928.w741517 (ρ.pull (w256369 f₁) (w256369 f₁)) ρ₂ z (γ i) 0 (b i)) (w562864.w114570 z)
  have e₁ (i : ι) : ρ₂.v036057 z (γ i) 0 (b i) = w289474 ρ ((x i).move g) 0 (b i) :=
    congrArg₂ (fun t γ => ρ.v036057 ⟨t, 0⟩ γ 0 (b i)) (w903153 g) (funext (w228204 _ _ · |>.symm))
  have e₂ : ρ₂.K z = ρ.K ⟨w142571.v665726, 0⟩ := congrArg (fun t => ρ.K ⟨t, 0⟩) (w903153 g)
  simp only [ENNReal.coe_one, one_mul, e₁, e₂] at hc
  exact hc

end w357961.v174784.w998952
