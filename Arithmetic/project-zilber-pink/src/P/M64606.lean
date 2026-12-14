module

public import P.M96788

@[expose] public section

open scoped NNReal ENNReal
noncomputable section
namespace w357961.v174784.w562864
open v747052 v747052.Sub

variable {r : w879198 (w142571 w656522) (w142571 w656522)} {I : Finset w656522} {A : w448677 r I}
  {ι σ : Type} [Fintype ι] [Fintype σ]

theorem w685060 (ρ : w256928 r) (ρ' : w256928 A.r) (v : Matrix σ ι ℚ) {x : ι → w142571 w656522}
    (hx : ∀ i, w338030 I (x i))
    (b : ι → ℝ) : ρ'.M.rel ((w270753 v fun i => w586911 ρ' (x i) 0 (b i)) ⊔ pow σ (v436134 ρ'))
      (pow σ (v436134 ρ')) =
      ρ.M.rel ((w270753 v fun i => w289474 ρ (x i) 0 (b i)) ⊔ pow σ (ρ.K ⟨w142571.v665726, 0⟩))
        (pow σ (ρ.K ⟨w142571.v665726, 0⟩)) := by
  let hom {C C' : Type} (f : C → C') : Tag C →o Tag C' :=
    ⟨Tag.map f, fun _ _ h => ⟨congrArg f h.1, h.2⟩⟩
  let val := hom (Subtype.val (p := w338030 I))
  let w249014 := hom fun y : Subtype (w338030 I) => A.pc y
  let fr := hom fun y : Subtype (w338030 I) => A.pr y
  let k₀ : Tag (Subtype (w338030 I)) := ⟨⟨_, w356567 I⟩, 0⟩
  have w118672 := w256928.w003027.v557380 (c := 1) (fun b a m => (A.agree (val ∘ b) (val ∘ a) m
    (fun k => (b k).c.2) fun i => (a i).c.2).trans (one_mul _).symm)
    (w135937 v fun i => (ρ.pull val val).w741517 (ρ'.pull w249014 fr) k₀
      (fun y => ⟨w745815 (x i) y, (hx i).w745815 y⟩) 0 (b i)) (w114570 k₀)
  rwa [ENNReal.coe_one, one_mul] at w118672

theorem w269418 {ρ : w256928 r} (m : w899978 ρ) (ρ' : w256928 A.r) (v : Matrix σ ι ℤ)
    {x : ι → w142571 w656522}
    (hx : ∀ i, w338030 I (x i)) (β₀ : ι → ℝ) (β : ℝ) :
    w322504.w553964 (w104239 v fun i => (m.F (x i)).step (β - β₀ i)) =
      w845442 ρ' (v.map (↑)) x β₀ β := by
  simp only [m.step _ (hx _).1]
  rw [w746086 m.W le_sup_right v (fun i => w610237 ρ _ _ _ _) fun i => by
    simpa only [w902887] using w551551 ρ ⟨w142571.v665726, 0⟩ (w745815 (x i)) 0 (β - β₀ i),
    w845442, w721853, w685060 ρ ρ' _ hx]

end w357961.v174784.w562864
