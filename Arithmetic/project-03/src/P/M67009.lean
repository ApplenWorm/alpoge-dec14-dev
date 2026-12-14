module
public import P.M77800

@[expose] public section

noncomputable section
namespace w387988.w898504.w664972
open Finset
open scoped Classical

variable {Ω₁ Ω₂ w264150 γ : Type}

def v225764 (x : (Ω₁ × Ω₂ × w264150) × (Ω₁ × Ω₂ × w264150)) : (Ω₁ × Ω₂ × w264150) × (Ω₁ × Ω₂ × w264150) :=
  ((x.2.1, x.2.2.1, x.1.2.2), (x.1.1, x.1.2.1, x.2.2.2))

theorem w678629 (x : (Ω₁ × Ω₂ × w264150) × (Ω₁ × Ω₂ × w264150)) : v225764 (v225764 x) = x := rfl

theorem w261079 (A : Finset Ω₁) (B : Finset Ω₂) (C : Finset w264150) (W : Ω₁ × Ω₂ → γ)
    (E : (Ω₁ × Ω₂ × w264150) × (Ω₁ × Ω₂ × w264150) → Prop) :
    ((w403676.v656763 (A ×ˢ B ×ˢ C)).v003468 fun ω => W (ω.1, ω.2.1)).w987722 (fun x => E (v225764 x)) =
      ((w403676.v656763 (A ×ˢ B ×ˢ C)).v003468 fun ω => W (ω.1, ω.2.1)).w987722 E := by
  unfold w403676.w987722 w403676.v003468
  refine sum_nbij' v225764 v225764 ?_ ?_ (fun x _ => w678629 x) (fun x _ => w678629 x) ?_
  · intro x hx
    simp only [mem_filter, mem_product, w403676.v656763, v225764] at hx ⊢
    exact ⟨⟨⟨⟨hx.1.1.2.1, hx.1.1.2.2.1, hx.1.1.1.2.2⟩, ⟨hx.1.1.1.1, hx.1.1.1.2.1, hx.1.1.2.2.2⟩⟩, hx.1.2.symm⟩, hx.2⟩
  · intro x hx
    simp only [mem_filter, mem_product, w403676.v656763, v225764] at hx ⊢
    exact ⟨⟨⟨⟨hx.1.1.2.1, hx.1.1.2.2.1, hx.1.1.1.2.2⟩, ⟨hx.1.1.1.1, hx.1.1.1.2.1, hx.1.1.2.2.2⟩⟩, hx.1.2.symm⟩, hx.2⟩
  · intro x hx
    simp only [mem_filter, mem_product] at hx
    simp only [v225764, w403676.v656763, hx.1.2]

end w387988.w898504.w664972
