module

public import P.M07586
public import P.M25147

@[expose] public section

open MeasureTheory
noncomputable section
namespace w357961.w904066
universe u
open v747052 v747052.Sub w322504

variable {R : Type} [CommRing R] {M : w322504.{u} R} {Ω : Type*} [MeasurableSpace Ω] (C : w420018 Ω (M.Sub Unit))

theorem w356107 : ∃ e : Set Ω → M.tov747052.w775052, ∀ E, MeasurableSet E →
    e E * e E = e E ∧ Sub.v945542 (e E) ⊤ = C.cell E ∧ Sub.v945542 (1 - e E) ⊤ = C.cell Eᶜ := by
  classical
  choose e he using fun E (hE : MeasurableSet E) => w009068 (C.w966704 hE)
  exact ⟨fun E => if hE : MeasurableSet E then e E hE else 0, fun E hE => by simpa only [hE, dite_true] using he E hE⟩

theorem w739431 {E F : Set Ω} (hE : MeasurableSet E) (hF : MeasurableSet F) {f g : M.tov747052.w775052}
    (h : ∀ G, MeasurableSet G → (G ⊆ E ∨ G ⊆ Eᶜ) → (G ⊆ F ∨ G ⊆ Fᶜ) →
      ∀ x ∈ (C.cell G).1, f.1 (x ()) = g.1 (x ())) : f = g := by
  have part : ∀ G, MeasurableSet G → (G ⊆ E ∨ G ⊆ Eᶜ) → (G ⊆ F ∨ G ⊆ Fᶜ) → C.cell G ≤ w884235 (f - g) ⊥ :=
    fun G hG s t x hx => w100211.2 (v860310.2 (funext fun _ => sub_eq_zero.2 (h G hG s t x hx)))
  have w755921 : ∀ G, MeasurableSet G → (G ⊆ E ∨ G ⊆ Eᶜ) → C.cell G ≤ w884235 (f - g) ⊥ := fun G hG s => by
    rw [← Set.inter_union_compl G F, C.w816944 _ _ (hG.inter hF) (hG.inter hF.compl)]
    exact sup_le (part _ (hG.inter hF) (s.imp Set.inter_subset_left.trans Set.inter_subset_left.trans)
      (.inl Set.inter_subset_right)) (part _ (hG.inter hF.compl)
      (s.imp Set.inter_subset_left.trans Set.inter_subset_left.trans) (.inr Set.inter_subset_right))
  rw [← sub_eq_zero, ← w924329, ← le_bot_iff, w702029, ← (C.w966704 hE).sup_eq_top]
  exact sup_le (w755921 E hE (.inl subset_rfl)) (w755921 _ hE.compl (.inr subset_rfl))

section w562478
variable {C} {e : Set Ω → M.tov747052.w775052} (he : ∀ E, MeasurableSet E →
  e E * e E = e E ∧ Sub.v945542 (e E) ⊤ = C.cell E ∧ Sub.v945542 (1 - e E) ⊤ = C.cell Eᶜ)
  {E F G : Set Ω} {x : Unit → M.W}
include he

theorem w814934 (hE : MeasurableSet E) (hG : MeasurableSet G) (hx : x ∈ (C.cell G).1) (h : G ⊆ E) :
    (e E).1 (x ()) = x () :=
  w104730 (he E hE).1 ((he E hE).2.1.ge (C.w872841 hG hE h.eventuallyLE hx)) ()

theorem w356027 (hE : MeasurableSet E) (hG : MeasurableSet G) (hx : x ∈ (C.cell G).1) (h : G ⊆ Eᶜ) :
    (e E).1 (x ()) = 0 :=
  w471990 (by rw [mul_sub, mul_one, (he E hE).1, sub_self])
    ((he E hE).2.2.ge (C.w872841 hG hE.compl h.eventuallyLE hx)) ()

theorem w752735 : e Set.univ = 1 :=
  w739431 C .univ .univ fun G hG _ _ _ hx => w814934 he .univ hG hx G.subset_univ

theorem w106372 (hE : MeasurableSet E) (hF : MeasurableSet F) : e (E ∩ F) = e E * e F := by
  refine w739431 C hE hF fun G hG s t x hx => ?_
  change _ = (e E).1 ((e F).1 (x ()))
  obtain t | t := t
  · rw [w814934 he hF hG hx t]
    obtain s | s := s
    · rw [w814934 he hE hG hx s, w814934 he (hE.inter hF) hG hx (Set.subset_inter s t)]
    · rw [w356027 he hE hG hx s,
        w356027 he (hE.inter hF) hG hx (s.trans (Set.compl_subset_compl.2 Set.inter_subset_left))]
  · rw [w356027 he hF hG hx t, map_zero,
      w356027 he (hE.inter hF) hG hx (t.trans (Set.compl_subset_compl.2 Set.inter_subset_right))]

theorem w963592 (hE : MeasurableSet E) (hF : MeasurableSet F) (h : Disjoint E F) : e (E ∪ F) = e E + e F := by
  refine w739431 C hE hF fun G hG s t x hx => ?_
  change _ = (e E).1 (x ()) + (e F).1 (x ())
  obtain s | s := s
  · rw [w814934 he hE hG hx s, w356027 he hF hG hx (s.trans h.subset_compl_right), add_zero,
      w814934 he (hE.union hF) hG hx (s.trans Set.subset_union_left)]
  · rw [w356027 he hE hG hx s, zero_add]
    obtain t | t := t
    · rw [w814934 he hF hG hx t, w814934 he (hE.union hF) hG hx (t.trans Set.subset_union_right)]
    · rw [w356027 he hF hG hx t, w356027 he (hE.union hF) hG hx (Set.compl_union E F ▸ Set.subset_inter s t)]

theorem w762596 (S : M.Sub Unit) : C.w911999 S ↔ ∀ E, MeasurableSet E → Sub.v945542 (e E) S ≤ S :=
  forall₂_congr fun E hE => by rw [w388351 (he E hE).1, (he E hE).2.1, (he E hE).2.2]
end w562478

end w357961.w904066
