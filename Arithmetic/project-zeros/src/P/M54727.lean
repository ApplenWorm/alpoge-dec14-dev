module

public import P.M07586
public import P.M25147

@[expose] public section

open MeasureTheory
noncomputable section
namespace w357961.w904066
universe u
open v747052 v747052.Sub w322504

variable {R : Type} [CommRing R] {M : w322504.{u} R} {Ω : Type*} [MeasurableSpace Ω]
  (C : w420018 Ω (M.Sub Unit))

theorem w356107 : ∃ e : Set Ω → M.tov747052.w775052, ∀ E, MeasurableSet E →
    e E * e E = e E ∧ Sub.v945542 (e E) ⊤ = C.cell E ∧ Sub.v945542 (1 - e E) ⊤ = C.cell Eᶜ := by
  classical
  exact ⟨fun E => if hE : MeasurableSet E then
    (w009068 (C.w966704 hE)).choose else 0,
    fun E hE => by simpa [hE] using (w009068 (C.w966704 hE)).choose_spec⟩

theorem w739431 {E F : Set Ω} (hE : MeasurableSet E) (hF : MeasurableSet F)
    {f g : M.tov747052.w775052}
    (h : ∀ G, MeasurableSet G → (G ⊆ E ∨ G ⊆ Eᶜ) → (G ⊆ F ∨ G ⊆ Fᶜ) →
      ∀ x ∈ (C.cell G).1, f.1 (x ()) = g.1 (x ())) : f = g := by
  have hK : ∀ G, MeasurableSet G → (G ⊆ E ∨ G ⊆ Eᶜ) → (G ⊆ F ∨ G ⊆ Fᶜ) →
      C.cell G ≤ Sub.w884235 (f - g) ⊥ := fun G hG h₁ h₂ => Sub.v186788.2 fun x hx => by
    simpa [Sub.w100211, funext_iff, sub_eq_zero] using fun _ => h G hG h₁ h₂ x hx
  have hs : ∀ A, MeasurableSet A → (A ⊆ E ∨ A ⊆ Eᶜ) → C.cell A ≤ Sub.w884235 (f - g) ⊥ := by
    intro A hA w120795
    have h' : ∀ B ⊆ A, B ⊆ E ∨ B ⊆ Eᶜ := fun B hB => w120795.imp hB.trans hB.trans
    rw [← Set.inter_union_compl A F, C.w816944 _ _ (hA.inter hF) (hA.inter hF.compl)]
    exact sup_le (hK _ (hA.inter hF) (h' _ Set.inter_subset_left) (.inl Set.inter_subset_right))
      (hK _ (hA.inter hF.compl) (h' _ Set.inter_subset_left) (.inr Set.inter_subset_right))
  have htop : (⊤ : M.Sub Unit) ≤ Sub.w884235 (f - g) ⊥ := by
    rw [← (C.w966704 hE).sup_eq_top]
    exact sup_le (hs E hE (Or.inl le_rfl)) (hs _ hE.compl (Or.inr le_rfl))
  exact sub_eq_zero.1 (w924329.1 (le_bot_iff.1 ((Sub.w702029 _).le_iff_le.2 htop)))

section w562478
variable {C} {e : Set Ω → M.tov747052.w775052} (he : ∀ E, MeasurableSet E →
  e E * e E = e E ∧ Sub.v945542 (e E) ⊤ = C.cell E ∧ Sub.v945542 (1 - e E) ⊤ = C.cell Eᶜ)
  {E F G : Set Ω} {x : Unit → M.W}
include he

theorem w814934 (hE : MeasurableSet E) (hG : MeasurableSet G) (hx : x ∈ (C.cell G).1)
    (h : G ⊆ E) : (e E).1 (x ()) = x () := by
  exact w104730 (he E hE).1
    ((he E hE).2.1 ▸ Sub.v186788.1 (C.w872841 hG hE h.eventuallyLE) hx) ()

theorem w356027 (hE : MeasurableSet E) (hG : MeasurableSet G) (hx : x ∈ (C.cell G).1)
    (h : G ⊆ Eᶜ) : (e E).1 (x ()) = 0 := by
  exact w471990 (by rw [mul_sub, mul_one, (he E hE).1, sub_self])
    ((he E hE).2.2 ▸ Sub.v186788.1 (C.w872841 hG hE.compl h.eventuallyLE) hx) ()

theorem w752735 : e Set.univ = 1 := by
  obtain ⟨h₀, h₁, h₂⟩ := he Set.univ MeasurableSet.univ
  refine w311867 h₀ (one_mul 1) ?_ ?_
  · rw [h₁, C.w600719, Sub.w830938]
  · rw [h₂, Set.compl_univ, C.w476128, sub_self, Sub.w661116]

theorem w106372 (hE : MeasurableSet E) (hF : MeasurableSet F) : e (E ∩ F) = e E * e F := by
  have hEF := hE.inter hF
  refine w739431 C hE hF fun G hG h₁ h₂ x hx => ?_
  change _ = (e E).1 ((e F).1 (x ()))
  rcases h₂ with h₂ | h₂
  · rw [w814934 he hF hG hx h₂]
    rcases h₁ with h₁ | h₁
    · rw [w814934 he hEF hG hx (Set.subset_inter h₁ h₂), w814934 he hE hG hx h₁]
    · rw [w356027 he hEF hG hx (h₁.trans (Set.compl_subset_compl.2 Set.inter_subset_left)),
        w356027 he hE hG hx h₁]
  · rw [w356027 he hF hG hx h₂, map_zero,
      w356027 he hEF hG hx (h₂.trans (Set.compl_subset_compl.2 Set.inter_subset_right))]

theorem w963592 (hE : MeasurableSet E) (hF : MeasurableSet F) (h : Disjoint E F) :
    e (E ∪ F) = e E + e F := by
  have hEF := hE.union hF
  refine w739431 C hE hF fun G hG h₁ h₂ x hx => ?_
  change _ = (e E).1 (x ()) + (e F).1 (x ())
  rcases h₁ with h₁ | h₁
  · rw [w814934 he hEF hG hx (h₁.trans Set.subset_union_left), w814934 he hE hG hx h₁,
      w356027 he hF hG hx (h₁.trans (Set.subset_compl_iff_disjoint_right.2 h)), add_zero]
  · rw [w356027 he hE hG hx h₁, zero_add]
    rcases h₂ with h₂ | h₂
    · rw [w814934 he hEF hG hx (h₂.trans Set.subset_union_right), w814934 he hF hG hx h₂]
    · rw [w356027 he hF hG hx h₂, w356027 he hEF hG hx
        (Set.compl_union E F ▸ Set.subset_inter h₁ h₂)]

theorem w762596 (S : M.Sub Unit) :
    C.w911999 S ↔ ∀ E, MeasurableSet E → Sub.v945542 (e E) S ≤ S := by
  exact forall₂_congr fun E hE => by rw [w388351 (he E hE).1, (he E hE).2.1, (he E hE).2.2]
end w562478

end w357961.w904066
