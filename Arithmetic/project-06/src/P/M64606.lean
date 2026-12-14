module

public import P.M96788

@[expose] public section

open scoped NNReal ENNReal
noncomputable section
namespace w357961.v174784.w562864
open v747052 v747052.Sub

variable {r : w879198 (w142571 w656522) (w142571 w656522)} {I : Finset w656522} {A : w448677 r I}
  {ι σ : Type} [Fintype ι] [Fintype σ]

def w256369 {C C' : Type} (f : C → C') : Tag C →o Tag C' :=
  ⟨Tag.map f, fun _ _ h => ⟨congrArg f h.1, h.2⟩⟩

theorem w685060 (ρ : w256928 r) (ρ' : w256928 A.r) (v : Matrix σ ι ℚ) {x : ι → w142571 w656522} (hx : ∀ i, w338030 I (x i))
    (b : ι → ℝ) : ρ'.M.rel ((w270753 v fun i => w586911 ρ' (x i) 0 (b i)) ⊔ pow σ (v436134 ρ')) (pow σ (v436134 ρ')) =
      ρ.M.rel ((w270753 v fun i => w289474 ρ (x i) 0 (b i)) ⊔ pow σ (ρ.K ⟨w142571.v665726, 0⟩))
        (pow σ (ρ.K ⟨w142571.v665726, 0⟩)) := by
  let val : Tag {y // w338030 I y} →o Tag (w142571 w656522) := w256369 Subtype.val
  let ρ₀ := ρ.pull val val
  let ρ₁ := ρ'.pull (w256369 fun y : {y // w338030 I y} => A.pc y) (w256369 fun y : {y // w338030 I y} => A.pr y)
  let k₀ : Tag {y // w338030 I y} := ⟨⟨w142571.v665726, w356567 I⟩, 0⟩
  have steps := w135937 v fun i => ρ₀.w741517 ρ₁ k₀ (fun y => ⟨w745815 (x i) y, (hx i).w745815 y⟩) 0 (b i)
  have := w256928.w003027.v557380 (c := 1) (fun b a m => (A.agree (val ∘ b) (val ∘ a) m (fun k => (b k).c.2)
    fun i => (a i).c.2).trans (one_mul _).symm) steps (w114570 k₀)
  rw [ENNReal.coe_one, one_mul] at this
  exact this

theorem w269418 {ρ : w256928 r} (m : w899978 ρ) (ρ' : w256928 A.r) (v : Matrix σ ι ℤ) {x : ι → w142571 w656522}
    (hx : ∀ i, w338030 I (x i)) (β₀ : ι → ℝ) (β : ℝ) :
    w322504.w553964 (w104239 v fun i => (m.F (x i)).step (β - β₀ i)) = w845442 ρ' (v.map (↑)) x β₀ β := by
  have up : ∀ i, w289474 ρ (x i) 0 (β - β₀ i) ≤ ρ.U ⟨w142571.v665726, 0⟩ ⊔ ρ.K ⟨w142571.v665726, 0⟩ := fun i => by
    simpa only [w902887] using w551551 ρ ⟨w142571.v665726, 0⟩ (w745815 (x i)) 0 (β - β₀ i)
  rw [w845442, w721853, w685060 ρ ρ' _ hx, ← w746086 m.W le_sup_right v (fun i => w610237 ρ _ _ _ _) up]
  simp only [fun i => m.step (x i) (hx i).1]

end w357961.v174784.w562864
