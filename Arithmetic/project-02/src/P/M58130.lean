module
public import P.M92014
public import P.M14239

@[expose] public section

noncomputable section

open w439130.V.w618655 Polynomial
open scoped Polynomial.Bivariate

namespace w439130.w250134

variable {R : Type} [CommRing R] {ν : v100803 R} {G : ℕ → ℕ} (hG : w767388 G) {i b : ℕ} {s : w119141}
include hG

namespace w201712.w841495

variable {t : w201712 s R} (ht : t.w841495 ν (G^[i] b))
include ht

theorem w611502 (q : w483981 (Fin s.β.r)) : ν.size (t.v455516 q) ≤ G^[i + 2] b := by
  unfold w201712.v455516 w201712.v080867 w609803.w527508
  exact ν.v904578 hG (ν.v796781 hG (ht.branch _) (ht.branch _)) (hG.up (ht.branch _) (by omega))

theorem w210660 (η : s.w114624) : ν.size (t.v903378 η) ≤ G^[i] b := by
  cases η with
  | inl c => exact ν.v827238 hG
  | inr v => exact ht.branch _

theorem w545146 (η : s.w114624) : ν.size (t.v200100 η) ≤ G^[i + 1] b := by
  cases η with
  | inl c => exact ν.v207317 hG
  | inr v => exact ν.v796781 hG (ht.branch _) (ht.branch _)

theorem w438636 (η : s.w114624) : ν.size (t.w774887 η) ≤ G^[i] b := by
  cases η with
  | inl c => exact ν.v207317 hG
  | inr v => exact ht.branch _

variable (hs : s.w841495 (G^[i] b))
include hs

theorem w101137 (c : s.σ.Γ) : ν.w284285.size (t.w399135 c) ≤ G^[i + 10] b :=
  hs.model.w101137 hG ht.core c

theorem w220935 (c : s.σ.Γ) (a : s.σ.w380327) : ν.w284285.size (t.w136368 c a) ≤ G^[i + 10] b :=
  hs.model.w220935 hG ht.core c a

theorem w833268 (η : s.w114624) : ν.v185148.size (t.w418377 η) ≤ G^[i + 5] b := by
  cases η with
  | inl c => exact hG.up (ν.w610292 hG (i := i)) (by omega)
  | inr v => exact hs.branch.w902539 hG ht.branch

theorem w178897 (η : s.w114624) : ν.v185148.size (t.w393044 η) ≤ G^[i + 7] b := by
  unfold w201712.w393044
  refine ν.v185148.v904578 hG (hG.up (ν.w655083 hG (ht.w438636 hG η)) (by omega)) ?_
  exact ν.v185148.v796781 hG (ht.w833268 hG hs η) (hG.up (ν.w655083 hG (ht.w210660 hG η)) (by omega))

theorem w273022 (η : s.w114624) : ν.w284285.size (t.w611455 η) ≤ G^[i + 16] b := by
  cases η with
  | inl c =>
    simp only [w201712.w611455]
    have hd := ν.v185148.w264976 hG (ht.w101137 hG hs c)
    exact hG.up (ν.w284285.v049081 hG hd (hG.up (hs.model.w292778 hG) (by omega))) (by omega)
  | inr v =>
    simp only [w201712.w611455]
    have w573381 := ν.w382097 hG (hG.w623132 (hG.up hs.branch.values (show i ≤ i + 2 by omega)))
      (ht.w611502 hG) v
    have hc := ν.w702655 hG w573381 (ht.w178897 hG hs (.inr v))
    exact hG.up (ν.v185148.w655083 hG hc) (by omega)

theorem v761929 {sc : w852238 s.σ.g → R} (w890153 : ∀ c, ν.size (sc c) ≤ G^[i] b) (η : s.w114624) :
    (t.v761929 sc η).w841495 ν (G^[i + 20] b) where
  w399135 := hG.up (ht.w101137 hG hs _) (by omega)
  poly := hG.up (ht.w833268 hG hs η) (by omega)
  centre := hG.up (ht.w210660 hG η) (by omega)
  radius := hG.up (ht.w545146 hG η) (by omega)
  w774887 := hG.up (ht.w438636 hG η) (by omega)
  denom := hG.up (ht.denom η) (by omega)
  num c := by
    have hC : ν.w284285.size (C (C (sc c))) ≤ G^[i + 17] b :=
      hG.up (ν.v185148.w655083 hG (ν.w655083 hG (w890153 c))) (by omega)
    refine hG.up (ν.w284285.v904578 hG hC ?_) (show i + 18 ≤ i + 20 by omega)
    rcases c with k | _ | _
    · have hw : k.1.1 ≤ G^[i + 10] b := hG.up (w112956 hG hs.model.w236986 k.1) (by omega)
      have hp := ν.w284285.v049081 hG (hG.up (ht.w810337 η) (show i ≤ i + 10 by omega)) hw
      exact hG.up (ν.w284285.v904578 hG (hG.up (ht.w220935 hG hs _ _) (by omega)) hp) (by omega)
    · exact hG.up (ν.v185148.w610292 hG (i := i)) (by omega)
    · exact hG.up (ht.w273022 hG hs η) (by omega)
  weight c := hG.up (hs.w171567 hG c) (by omega)

end w201712.w841495

theorem w390194.w841495.w178897 {κ : Type} {L : w390194 κ R} (h : L.w841495 ν (G^[i] b)) :
    ν.v185148.size L.w393044 ≤ G^[i + 2] b := by
  unfold w390194.w393044
  exact ν.v185148.v904578 hG (hG.up (ν.w655083 hG h.w774887) (by omega)) (ν.v185148.v796781 hG h.poly (ν.w655083 hG h.centre))

theorem w001041.w841495.w020725 {P : w001041 R} (h : P.w841495 ν (G^[i] b)) :
    ν.v185148.size P.w474787 ≤ G^[i + 2] b := by
  unfold w001041.w474787
  exact ν.v185148.v904578 hG (hG.up (ν.w655083 hG h.lcInv) (by omega)) (ν.v185148.w940624 hG h.eqn 0)

end w439130.w250134
