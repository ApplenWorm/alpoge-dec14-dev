module
public import P.M01398

@[expose] public section

namespace w387988

def w057576 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (W : WeierstrassCurve F) (p : ℕ) [Fact p.Prime], W.Δ ≠ 0 →
    ∀ e, w900482 W p e → ∀ ζ : AlgebraicClosure F, IsPrimitiveRoot ζ p →
      ∀ σ (M : Matrix (Fin 2) (Fin 2) (ZMod p)), (∀ v, w465311 W σ (e v) = e (M.mulVec v)) →
        σ ζ = ζ ^ M.det.val

end w387988
