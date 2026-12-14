module
public import P.M38405

@[expose] public section

noncomputable section
namespace w439130.w611278.Dual
namespace w135282

def w495811 : Prop := ∀ (L F : Type) [Field L] [Field F] [Algebra L F] [CharZero L]
  (ι : Type) (x : ι → F), IsTranscendenceBasis L x →
    LinearIndependent F (fun i => KaehlerDifferential.D L F (x i)) ∧
      Submodule.span F (Set.range fun i => KaehlerDifferential.D L F (x i)) = ⊤

end w135282
end w439130.w611278.Dual
