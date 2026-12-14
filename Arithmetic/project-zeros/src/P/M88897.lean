module

public import P.M27058
public import P.M64431

@[expose] public section

noncomputable section

namespace w920300.v493898

open w357961 w357961.w080701

theorem w118998 {ι Θ D : Type} [Fintype ι] [DecidableEq ι] [Fintype Θ] [Fintype D] [DecidableEq D]
    {q m : ℕ} [NeZero q] [NeZero m] (hm : m ≤ q) {X : ι → w131897 → D → ZMod q} {T : w131897 → Θ}
    (hU : w369767 (v908891 (fun o x => X x o) T)) :
    ∃ (F₀ : ι → w131897 → D → ZMod m) (Q : ι → w131897 → D → Fin (q / m)),
      w369767 (v908891 (v908891 (fun o x => F₀ x o) fun o x => Q x o) T) ∧
      ∀ x j, v780494 (fun o => (((X x o j).val : ℕ) : ℤ) ≠ (((F₀ x o j).val : ℕ) : ℤ) + (m : ℤ) * ((Q x o j : ℕ) : ℤ)) ≤
        (m : ℝ) / q := by
  classical
  obtain ⟨hX, hT, w029736⟩ := w250976.1 hU
  have hX' : w369767 fun o (α : ι × D) => X α.1 o α.2 :=
    w063112.w523873 hX (Equiv.curry ι D (ZMod q)).symm
  have w309190 : Indep (fun o (α : ι × D) => X α.1 o α.2) T :=
    w029736.mono (fun o o' h => by
      funext α
      exact congrFun (congrFun h α.1) α.2) (w063112.w656511 T)
  obtain ⟨E, w398590, w089491, hind, hb⟩ := w883580.w327327 (σ := ι × D) (q := fun _ => q)
    (X := fun α o => X α.1 o α.2) hX' hT.1 w309190 (m := m) (fun _ => hm)
  let e : ((ι × D) → ZMod m × Fin (q / m)) ≃ (ι → D → ZMod m) × (ι → D → Fin (q / m)) :=
    { toFun := fun g => (fun x j => (g (x, j)).1, fun x j => (g (x, j)).2)
      invFun := fun p α => (p.1 α.1 α.2, p.2 α.1 α.2)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have w133356 : w369767 (v908891 (fun o x j => E (x, j) o) fun o x j => w398590 (x, j) o) :=
    w063112.w523873 w089491 e
  have w240309 : Indep (v908891 (fun o x j => E (x, j) o) fun o x j => w398590 (x, j) o) T := by
    refine hind.mono (fun o o' h => ?_) (w063112.w656511 T)
    have h1 : (fun α => E α o) = fun α => E α o' := congrArg (fun p => p.2.1) h
    have h2 : (fun α => w398590 α o) = fun α => w398590 α o' := congrArg (fun p => p.2.2) h
    simp only [v908891, Prod.mk.injEq]
    exact ⟨funext fun x => funext fun j => congrFun h1 (x, j), funext fun x => funext fun j => congrFun h2 (x, j)⟩
  refine ⟨fun x o j => E (x, j) o, fun x o j => w398590 (x, j) o, w250976.2 ⟨w133356, hT, w240309⟩, fun x j => ?_⟩
  exact hb (x, j)

end w920300.v493898
