import P.M74285
import P.M31879

open scoped NNReal
noncomputable section
namespace w439130.E.w999802
open w357961 w357961.w080701 w903466

variable {p : ℕ} [Fact p.Prime] {W : w630197 p}

private theorem w246462 {j : ℕ} {L : w131897 → ZMod (p ^ (j + 1))} (hL : w369767 L) :
    w369767 (w117678 p 0 ∘ L) ∧ w369767 (w467582 p j ∘ L) ∧ Indep (w117678 p 0 ∘ L) (w467582 p j ∘ L) :=
  w250976.1 (w368836.w879404 hL (w660867 j))

private theorem w598445 {j : ℕ} {L : w131897 → ZMod (p ^ (j + 1))} (hL : w369767 L) :
    w851296 W L = w851296 W (w117678 p 0 ∘ L) ⊞₂ w851296 W (w467582 p j ∘ L) := by
  rw [← (w878789 (w246462 hL).2.2).1]
  exact w715882 (fun _ _ e => (w660867 j).1 e) fun _ _ e => by simp only [v908891, Function.comp, e]

private theorem w865845 {D : v873289 W} {η l : ℝ} (L : w057328 D η l) :
    ∀ j (E : w131897 → ZMod (p ^ j)), w369767 E → v645221 L j j E = w851296 W E
  | 0, E, _ => by
    have : Subsingleton (ZMod (p ^ 0)) := ZMod.subsingleton_iff.2 (pow_zero p)
    rw [show v645221 L 0 0 = L.G 0 from rfl, L.zero]
    exact ((w715882 (fun _ _ _ => Subsingleton.elim _ _) fun _ _ _ => rfl).trans (w246748 ())).symm
  | j + 1, E, hE => by
    rw [w598445 hE, ← w865845 L j _ (w246462 hE).2.1]
    rfl

theorem w010753 : w322018 := by
  intro p _ _ W _ j l η D L E hE
  exact w865845 L j E hE

end w439130.E.w999802
