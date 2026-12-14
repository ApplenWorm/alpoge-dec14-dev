module
public import P.M56690

@[expose] public section

noncomputable section
namespace w439130.w966260.w279396
open w357961 w357961.w560388.w846893 w439130.w966260.v542217 w439130.w966260.Core

theorem w238763 : w706934 := by
  intro hInv w831082 w668883 p _ K _ _ n α β den num c hden hnum l j hj
  have hD : ∀ j < n, (w649324 p K n (β := β) den).coeff j ∈
      w271546 p _ K (1 : α ⊕ β → ℝ) ((c : ℝ) * ((p : ℝ) ^ (j + 1) / (p : ℝ) ^ n)) := by
    intro j hj
    have h := (w831082 p K n α β den num c 1 1 hden hnum zero_le_one
      (fun _ => ⟨zero_le_one, le_rfl⟩) j hj).1
    rwa [one_mul] at h
  have w512847 := fun j hj => (hInv p K n (α ⊕ β) 1 c (w649324 p K n (β := β) den) hD j hj).2
  exact w668883 p K n (α ⊕ β) β (rel p K n den num) l (-w588920 n (w649324 p K n (β := β) den)) 1
    (((n : ℝ) - 1) * c) w512847 j hj

end w439130.w966260.w279396
