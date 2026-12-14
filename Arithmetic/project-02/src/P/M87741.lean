module
public import P.M56867

@[expose] public section

namespace w439130.v262029.w374723.w410618

namespace w061643

theorem w358252 {ι B : Type} [DecidableEq B] {β : ι → B} {m n : ℕ} {G : MvPolynomial ι ℤ} (hmn : m ≤ n)
    (h : w313156.v721114 β m G) : w313156.v721114 β n G :=
  ⟨h.1, h.2.1.trans hmn, fun α => (h.2.2 α).trans hmn⟩

end w061643

theorem w458826 : w061643 := by
  intro d e C e' C' he hC h n σ ν B _ _ _ _ _ _ β ρ hcard hρ F _ _ hd x v hx w557112 w573381 w447984
  rcases h n σ ν B β ρ hcard hρ F hd x v hx w557112 w573381 w447984 with ⟨H, w713276, hs, hz⟩ | hle
  · exact Or.inl ⟨H, w713276, w061643.w358252 (he n) hs, hz⟩
  · refine Or.inr (hle.trans (add_le_add le_rfl (add_le_add le_rfl ?_)))
    exact_mod_cast hC n

end w439130.v262029.w374723.w410618
