import P.M61470
import P.M81997
import P.M31236
set_option autoImplicit false

namespace w258468.w589727.C
open Set w258468.C
theorem w270796 : w258468.C.w692986 := by
  intro F K _ _ _ _ fg σ _ _ y D w357546 ι κ _ Θ b f m h
  obtain ⟨Z₀, w512847⟩ := id fg
  obtain ⟨M, x, q, X, u, h1, h2, h3⟩ := w803620.w981769.v130188 (F := F) (α := {S : Set K // S.Finite}) (fun O _ _ _ s => w803620.w185610.w804227 O s) (fun u => ∀ A, u.1 ⊆ A → w189078 D Θ b m f A)
    (fun u => u.1) (fun u => u.2) (fun O o => by
      rcases h O o with a | ⟨ε, l, g, B, a1, a2, a3, w560602, w531508, w142267⟩
      · exact ⟨⟨_, finite_range f⟩, fun _ => .inl, a⟩
      refine ⟨⟨_, (((finite_range fun i => l ^ B * g i).union (finite_range fun i => l ^ B / g i)).union
        (((finite_range f).insert 1).image (· / (ε * w526082 D g / Θ) ^ m))).insert l⟩, fun A s => .inr ⟨ε, l, g, B, a1, a2, s (.inl rfl), w560602,
          fun i => ⟨s (.inr (.inl (.inl ⟨i, rfl⟩))), s (.inr (.inl (.inr ⟨i, rfl⟩)))⟩, fun a v => s (.inr (.inr ⟨a, v, rfl⟩))⟩, ?_⟩
      exact insert_subset a3 (union_subset (union_subset (range_subset_iff.2 fun i => (w531508 i).1) (range_subset_iff.2 fun i => (w531508 i).2)) (image_subset_iff.2 w142267))) Z₀.finite_toSet
  refine ⟨M, x, h1 (.inl rfl), top_le_iff.1 (w512847.ge.trans (IntermediateField.adjoin.mono _ _ _ ((subset_insert _ _).trans h1))), q, X, fun i => ?_, h3⟩
  obtain ⟨c, x0, t⟩ := h2 i
  exact ⟨x0, mul_one (X i) ▸ t 1 (.inl rfl), c _ fun a v => ⟨_, t a (.inr v), mul_div_cancel_left₀ a x0⟩⟩
end w258468.w589727.C
