module
public import P.M46691
public import P.M35996

@[expose] public section

noncomputable section
namespace w439130.w611278.w808686
open MvPolynomial w439130.V.w618655 w439130.w364882 w439130.v587466 Fintype
open scoped Nat

variable {g M : ℕ}
private theorem w814784 {σ : Type} {s t : ℕ} {P : MvPolynomial σ ℤ} (h : v992012 s P) (hst : s ≤ t) : v992012 t P :=
  ⟨h.1.trans hst, h.2.trans (Nat.pow_le_pow_right (by norm_num) hst)⟩

theorem w340785.mono {P : w466598 g M} {s t : ℕ} (h : w340785 P s) (hst : s ≤ t) :
    w340785 P t := by
  refine ⟨h.level.trans hst, ?_, fun y => (h.weight y).trans hst, fun y => ?_, ?_⟩
  · obtain ⟨τ, hτ, y, hy, h1, h2, h3⟩ := h.sized
    exact ⟨τ, hτ, y, hy, h1.trans hst, h2.trans hst, fun l =>
      (h3 l).imp fun H hH => ⟨hH.1, w814784 hH.2.1 hst, hH.2.2⟩⟩
  · obtain ⟨q, hq, hb, hm⟩ := h.integral y
    exact ⟨q, hq, ⟨hb.1.trans hst, fun k => w814784 (hb.2 k) hst⟩, hm⟩
  · obtain ⟨n, hn, hns, h1, h2⟩ := h.w382262
    exact ⟨n, hn, hns.trans hst, h1, h2⟩

theorem w525279 : w277221 := by
  intro hF G G' hL hT g M s w926297 hs hw
  obtain ⟨P, hP⟩ := v028541 hL.1 hT hF w926297 hs hw
  exact ⟨P, hP.mono (hL.le le_rfl (by norm_num))⟩

end w439130.w611278.w808686
