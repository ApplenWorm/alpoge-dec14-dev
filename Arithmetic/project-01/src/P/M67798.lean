import P.M63639

namespace w439130.w078010
open w439130.V w439130.V.v817492 w439130.V.w618655 w439130.v274497

namespace w732270

private noncomputable def v008273 (d : ℕ) : v963597 (Fin d) 0 :=
  v963597.mk Empty Empty.elim d (Function.Embedding.refl _) (fun _ => 0) Fin.elim0

private theorem w622752 (d : ℕ) (i : Fin d) :
    i ∈ Finset.map (v008273 d).e Finset.univ := by
  simp only [v008273, Finset.mem_map]
  exact ⟨i, Finset.mem_univ i, rfl⟩

private theorem w833018 (d : ℕ) : (v008273 d).v074912 0 := by
  refine ⟨(Fintype.card_eq_zero : Fintype.card Empty = 0).le, fun _ => ?_, fun i => Fin.elim0 i⟩
  simp [v008273, v992012]

private theorem w927319 (k : Type) [Field k] [NumberField k] (c : Empty → k) :
    v319926 c = 1 := by
  simp [v319926]

private theorem w869331 (k : Type) [Field k] (d : ℕ) (c : (v008273 d).γ → k)
    (a : Fin d → k) : w960950 (v008273 d) c a := by
  refine ⟨fun i hi => absurd (w622752 d i) hi, fun v w573381 _ => funext fun l => w573381 l (w622752 d l)⟩

end w732270

open w732270 in
theorem w974508 : w732270 := fun k _ _ d =>
  ⟨v008273 d, Empty.elim, rfl, w833018 d, w927319 k _, w869331 k d _⟩

end w439130.w078010
