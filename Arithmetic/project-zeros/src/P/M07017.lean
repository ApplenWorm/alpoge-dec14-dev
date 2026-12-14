module

public import P.M23067
public import P.M58202
public import P.M80787
public import P.M40893

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace w920300.w400859.w969117

open w883580 w357961 w357961.w080701 w357961.w080701.w063112 w357961.w225091 w903466

variable {w : w883580.w178017}

theorem w189988 {g : w328301} {I I' : Finset v642603} (hg : w617952 g I I') {u : w.A.M.F}
    (h : ∀ a, v747052.v968609 (w127576 w142571.v818032 w.A.F I) Unit (u.step a)) :
    ∀ a, v747052.v968609 (w127576 w142571.v818032 w.A.F I') Unit ((g • u).step a) := by
  obtain ⟨τ, hg1, hinv, w102701, -⟩ := hg
  have hsymm : ∀ k m, (τ k).symm m = τ k m := fun k m => by
    have h := congrArg Prod.snd (hinv (k, m))
    simp only [w066047] at h
    rw [Equiv.symm_apply_eq]
    exact h.symm
  let σ : Equiv.Perm v642603 := ⟨w066047 τ, w066047 τ, hinv, hinv⟩
  have hσ : ∀ n, w855532.size (σ n) = w855532.size n := fun _ => rfl
  have w495259 : g.1 = w534083 σ hσ := by
    rw [hg1]
    refine Equiv.ext fun ω => funext fun n => Fin.ext ?_
    change ((ω (n.1, (τ n.1).symm n.2) : Fin _) : ℕ) = ((ω (σ.symm n)).cast (w149490 hσ n) : ℕ)
    rw [Fin.coe_cast, hsymm]
    rfl
  have hI : I.image σ = I' := w102701
  have h₁ : (w253013 I).move g.1 = w253013 I' := by rw [w495259, w931970 hσ I, hI]
  have h₂ : (v187697 I).move g.1 = v187697 I' := by rw [w495259, w440788 hσ I, hI]
  intro a
  rw [w760627]
  exact v747052.Hom.v333374 (φ := w.A.act.hom g) (fun U hU => v747052.v968609.gen (w119323 h₁ h₂ hU)) (h a)

end w920300.w400859.w969117
