import P.M60413

namespace w439130.w559789
open w439130.w469703

def w448512 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F) (w : Valuation F Γ) (δ q : F → F)
    (u : Fin 4 → F) (k : Fin 4) : Prop :=
  ∃ (σ : Equiv.Perm (Fin 4)) (E : F), σ 0 = k ∧ w293445 D w δ q (u ∘ σ) E ∧ v885041 w (u ∘ σ) E = w492462 D w δ u

def w833231 : Prop := Loc → Val fun D u w δ q => w (u 0) < n746359 w u → w (u 1) < n746359 w u → w448512 D w δ q u 0 →
  (pp D w u 0 1 * pp D w u 1 3) ^ 7 = w492462 D w δ u
def w876747 : Prop := Loc → Val fun D u w δ q => o153732 D w u < f670928 D w u → w (u 0) = n746359 w u → w448512 D w δ q u 0 →
  w448512 D w δ q u 1
def w914093 : Prop := Loc → Val fun D u w δ q => ¬ w381277 D w u → w448512 D w δ q u 0 → w448512 D w δ q u 1 →
  ¬ w448512 D w δ q u 2 → ¬ w448512 D w δ q u 3 → w (u 0) = n746359 w u ∧ w (u 1) = n746359 w u ∧
    (w (u 2) = n746359 w u → w (u 3) = n746359 w u → w (v407895 D (u 0 / u 1)) < w (v407895 D (u 0 / u 3)))
def w294410 : Prop := w775528 fun D u => ∀ w, o153732 D w u < f670928 D w u → w (u 0 + u 1) < n746359 w u ∧
  ((∀ i, w (u i) = n746359 w u) → w (v407895 D (u 0 / u 1)) < w (v407895 D (u 0 / u 3)))
def w064404 : Prop := w833231 → w876747 → w914093 → w294410 → w183809

end w439130.w559789
