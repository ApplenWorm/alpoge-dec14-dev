import P.M74285
import P.M31879

open scoped NNReal BigOperators
noncomputable section
namespace w439130.E.w999802
open w357961 w357961.w080701 w357961.w080701.w849039 w357961.w080701.w368836 w903466

variable {p : ℕ} [Fact p.Prime] {W : w630197 p} {j : ℕ}

private theorem w233095 {L L' : w131897 → ZMod (p ^ (j + 1))} (hL : w369767 (v908891 L L')) :
    w369767 (v908891 (w117678 p 0 ∘ L) (w117678 p 0 ∘ L')) ∧ w369767 (v908891 (w467582 p j ∘ L) (w467582 p j ∘ L')) ∧
      Indep (v908891 (w117678 p 0 ∘ L) (w117678 p 0 ∘ L')) (v908891 (w467582 p j ∘ L) (w467582 p j ∘ L')) :=
  w250976.1 ((w879404 hL ((w660867 j).prodMap (w660867 j))).comp
    (w546029 (Equiv.prodProdProdComm _ _ _ _)))

private theorem w210900 [W.IsDense] (c : ℝ≥0) {L L' : w131897 → ZMod (p ^ (j + 1))} (hL : w369767 (v908891 L L'))
    {x y : W.M.F} (hx : v050344 (w467582 p j ∘ L) x) (hy : v050344 (w467582 p j ∘ L') y) :
    (c • w851296 W (w117678 p 0 ∘ L) ⊞₂ x) ⊞₂ (c • w851296 W (w117678 p 0 ∘ L') ⊞₂ y) =
      c • w851296 W (v908891 (w117678 p 0 ∘ L) (w117678 p 0 ∘ L')) ⊞₂ (x ⊞₂ y) ∧
    c • w851296 W (v908891 (w117678 p 0 ∘ L) (w117678 p 0 ∘ L')) ⊞₂ (x ⊞₂ y) =
      (c • w851296 W (v908891 (w117678 p 0 ∘ L) (w117678 p 0 ∘ L')) ⊞₂ x) ⊞₂ y := by
  obtain ⟨low, -, ind⟩ := w233095 hL
  obtain ⟨e, e', w545244⟩ := w250976.1 low
  have hx := hx.mono (w918754 _ (w467582 p j ∘ L'))
  have hy := hy.mono (w240671 (w467582 p j ∘ L) _)
  have w942729 : c • w851296 W (v908891 (w117678 p 0 ∘ L) (w117678 p 0 ∘ L')) =
      c • w851296 W (w117678 p 0 ∘ L) ⊞₂ c • w851296 W (w117678 p 0 ∘ L') := by
    rw [(w878789 w545244).1, w658576]
  refine ⟨?_, (w408906 ind ((w386961 low.1).smul c) (w979112 (w866599 low.1) c) hx hy).2⟩
  rw [w942729]
  exact (w986775 ind ((w386961 e.1).smul c) ((w386961 e'.1).smul c) (w942729 ▸ (w386961 low.1).smul c)
    (w979112 ((w866599 e.1).mono (w918754 _ _)) c) (w979112 ((w866599 e'.1).mono (w240671 _ _)) c) hx hy).2.2

private theorem w786273 (s : ℤ) : ∃ κ : ZMod p × ZMod p → ZMod (p ^ j), ∀ x y : ZMod (p ^ (j + 1)),
    w467582 p j (x + (s : ZMod (p ^ (j + 1))) * y) = w467582 p j x + (s : ZMod (p ^ j)) * w467582 p j y + κ (w117678 p 0 x, w117678 p 0 y) := by
  obtain ⟨κ₁, h₁⟩ := w055889 (p := p) j
  obtain ⟨κ₂, h₂⟩ := w632204 (p := p) j (s : ZMod (p ^ (j + 1)))
  refine ⟨fun a => κ₁ a.1 (w117678 p 0 (s : ZMod (p ^ (j + 1))) * a.2) + κ₂ a.2, fun x y => ?_⟩
  rw [h₁, h₂, w197875, w659106 (Nat.le_succ j), map_intCast]
  ring

private theorem w887503 (A₁ A₂ : w131897 → ZMod (p ^ (j + 1))) (s : ℤ) :
    w851296 W (v908891 (w117678 p 0 ∘ v642264 A₁ A₂ s) (w117678 p 0 ∘ A₂)) = w851296 W (v908891 (w117678 p 0 ∘ A₁) (w117678 p 0 ∘ A₂)) := by
  refine w715882 (fun _ _ e => ?_) fun _ _ e => ?_ <;>
    simp only [v908891, v642264, Prod.mk.injEq, Function.comp, w142077, w197875] at e ⊢
  · exact ⟨by rw [e.1, e.2], e.2⟩
  · exact ⟨by simpa [e.2] using e.1, e.2⟩

theorem w247105 : w566130 := by
  intro p _ _ W _ j c x x' hx hxF hx' A₁ A₂ hA s
  have hL := w926828 hA s
  obtain ⟨-, w704560, -⟩ := w233095 hL
  obtain ⟨w977210, w188269, -⟩ := w250976.1 w704560
  obtain ⟨low, high, ind⟩ := w233095 hA
  obtain ⟨-, w874199, -⟩ := w250976.1 high
  obtain ⟨s₁, s₂⟩ := w210900 c hL (hx.eqv.v062926 w977210) (hx'.eqv.v062926 w188269)
  obtain ⟨κ, hκ⟩ := w786273 (p := p) (j := j) s
  set w447730 := v908891 (w117678 p 0 ∘ A₁) (w117678 p 0 ∘ A₂)
  set H := v642264 (w467582 p j ∘ A₁) (w467582 p j ∘ A₂) s
  have uH : w369767 H := (w250976.1 (w926828 high s)).1
  have w279730 : w704569 H (v908891 (w467582 p j ∘ A₁) (w467582 p j ∘ A₂)) := w373903 (w918754 _ _) (w240671 _ _) s
  have w239445 : w467582 p j ∘ v642264 A₁ A₂ s = fun ω => H ω + κ (w447730 ω) := funext fun ω => hκ (A₁ ω) (A₂ ω)
  have carry : c • w851296 W w447730 ⊞₂ x (fun ω => H ω + κ (w447730 ω)) = c • w851296 W w447730 ⊞₂ x H := by
    rw [w661912, w548543 hx.eqv hxF uH (ind.symm.mono w279730 fun _ _ e => e) κ, w661912]
  show (c • w851296 W (w117678 p 0 ∘ v642264 A₁ A₂ s) ⊞₂ x (w467582 p j ∘ v642264 A₁ A₂ s)) ⊞₂
      (c • w851296 W (w117678 p 0 ∘ A₂) ⊞₂ x' (w467582 p j ∘ A₂)) = _
  rw [s₁, s₂, w887503, w239445, carry]
  exact (w408906 ind ((w386961 low.1).smul c) (w979112 (w866599 low.1) c) ((hx.eqv.v062926 uH).mono w279730)
    ((hx'.eqv.v062926 w874199).mono (w240671 _ _))).2.symm

end w439130.E.w999802
