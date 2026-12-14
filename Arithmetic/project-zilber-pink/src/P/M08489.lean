module

public import P.M53265
public import P.M12953
import P.M53094

@[expose] public section

noncomputable section
namespace w357961.v174784

variable {I : Finset w656522} {E : Finset ℝ}

theorem w459963 {x : w142571 w656522} (hx : v349236 I E x) {g : Equiv.Perm (v257026 w656522)}
    (hg : Renaming g I) : v349236 I E (x.move g) := by
  obtain ⟨hc, hi⟩ := w998952.w099556 ⟨hx.1, hx.2.1⟩ hg
  refine ⟨hc, hi, hx.2.2.1, fun s t hs hst hE => ?_⟩
  simp only [w142571.move, hx.2.2.2 s t hs hst hE]

theorem w535423 {x x' : w142571 w656522} (hx : v349236 I E x) (hx' : v349236 I E x') :
    v349236 I E (x.add x') := by
  obtain ⟨hc, hi⟩ := Finset.union_self I ▸ w998952.w301955 ⟨hx.1, hx.2.1⟩ ⟨hx'.1, hx'.2.1⟩
  refine ⟨hc, hi, hx.2.2.1, fun s t hs hst hE => ?_⟩
  simp only [w142571.add, not_le.mpr hs, not_le.mpr (hs.trans_le hst), ↓reduceIte,
    hx.2.2.2 s t hs hst hE, hx'.2.2.2 s t hs hst hE]

end w357961.v174784
