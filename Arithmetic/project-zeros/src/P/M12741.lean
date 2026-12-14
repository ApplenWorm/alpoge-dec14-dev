module
public import P.M59303
public import P.M30217

@[expose] public section
open Filter
open scoped NNReal BigOperators
noncomputable section
namespace w357961.w560388
open w903466 w080701
variable {p m : ℕ} [Fact p.Prime] {M : w322504.{0} (w702044 p)} {κ : ℝ} {ζ : w943200 p m → M.F}
  {A A' N N' : w943200 p m}

namespace w199202
variable (h : w199202 m κ ζ)
include h

theorem w224517 (hA : w480725 A) (hA' : w480725 A') (c : IsCompl A A') : w560912.w880964 (ζ A) (ζ A') :=
  (h.mod A A' hA hA').trans (by rw [c.sup_eq_top, c.inf_eq_bot, h.top, h.bot, w360789])

theorem w990904 (hA : A.FG) (hA' : w415338 A') (c : IsCompl A A') (hN : w480725 N)
    (e : N = N ⊓ A ⊔ N ⊓ A') : w560912.w746031 (ζ A) (ζ A') (ζ N) := by
  refine ((h.w224517 (.inl hA) (.inr hA') c).w584887 _).2 ?_
  obtain ⟨w066205, w333110⟩ := w679818 c e
  rcases hN with fg | cof
  · rw [h.w361286 N A fg hA, h.w107468 N A' fg hA', w066205, add_neg_cancel]
  · rw [w044525, h.w107468 A N hA cof, h.w871252 N A' cof hA', w333110, neg_add_cancel]

theorem w943628 (hA : A.FG) (hA' : w415338 A') (c : IsCompl A A') (hN : w480725 N)
    (e : N ≤ A ∨ N ≤ A') : w560912.w746031 (ζ A) (ζ A') (ζ N) := by
  refine h.w990904 hA hA' c hN (le_antisymm ?_ (sup_le inf_le_left inf_le_left))
  exact e.elim (fun e => le_sup_of_le_left (le_inf le_rfl e)) fun e =>
    le_sup_of_le_right (le_inf le_rfl e)

theorem w071880 (hA : A.FG) (hA' : w415338 A') (c : IsCompl A A') (hN : w480725 N)
    (e : A ≤ N ∨ A' ≤ N) : w560912.w746031 (ζ A) (ζ A') (ζ N) := by
  refine h.w990904 hA hA' c hN (le_antisymm ?_ (sup_le inf_le_left inf_le_left))
  rcases e with e | e
  · nth_rw 1 [← top_inf_eq N, ← c.sup_eq_top, sup_inf_assoc_of_le A' e, inf_comm A']
    exact sup_le_sup_right (le_inf e le_rfl) _
  · nth_rw 1 [← top_inf_eq N, ← c.symm.sup_eq_top, sup_inf_assoc_of_le A e, inf_comm A, sup_comm]
    exact sup_le_sup_left (le_inf e le_rfl) _

theorem w161072 (hN : w480725 N) (hN' : w480725 N') (e : Disjoint N N') :
    ζ N ⊞₂ ζ N' = ζ (N ⊔ N') := by
  rw [h.mod N N' hN hN', e.eq_bot, h.bot, w360789]

theorem w480590 (hN : w480725 N) (hN' : w480725 N') (e : Codisjoint N N') :
    ζ N ⊞₂ ζ N' = ζ (N ⊓ N') := by
  rw [h.mod N N' hN hN', e.eq_top, h.top, w305512]

theorem w802354 (hN : N.FG) : w225675 (ζ N) ^ 2 = κ * w339841 N ⊥ := by
  rw [← w206583, h.w361286 N N hN hN, inf_idem]

theorem w143768 (g : w234091 p m) :
    w560912.w469112 (fun l => ζ (.span _ {w080701.v099498 g l})) fun l => ζ (hyp g l) := by
  have fg (l) := Submodule.fg_span_singleton (R := ZMod (p ^ (m + 1))) (w080701.v099498 g l)
  have le {i j} (ne : j ≠ i) : (Submodule.span _ {w080701.v099498 g j} : w943200 p m) ≤ hyp g i :=
    Submodule.span_mono (Set.singleton_subset_iff.2 ⟨_, ne, rfl⟩)
  refine ⟨fun l => h.w224517 (.inl (fg l)) (.inr (w995239 g l)) (w546812 g l), fun i j => ⟨
    h.w943628 (fg i) (w995239 g i) (w546812 g i) (.inl (fg j))
      ((eq_or_ne j i).imp (fun e : j = i => e ▸ le_rfl) le),
    h.w071880 (fg i) (w995239 g i) (w546812 g i) (.inr (w995239 g j))
      ((ne_or_eq i j).imp le fun e : i = j => e ▸ le_rfl)⟩⟩

end w199202

namespace w760996
variable (h : w760996 m κ ζ)
include h

theorem w640404 (hN : w480725 N) : v645707 (ζ N) := by
  obtain ⟨g, split⟩ := hN.w528022
  exact h.normal g _ (.gen ⟨N, split, rfl⟩)

theorem v570375 (hN : w480725 N) (h0 : ζ N ≠ 0) (a : ℝ) : (ζ N).v008408 {a} = 0 :=
  (h.w640404 hN).v570375 h0 a

end w760996

end w357961.w560388
