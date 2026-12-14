module
public import P.M16644

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

noncomputable section
open scoped BigOperators NumberField NNReal
namespace w883580.Field
open w357961 w357961.w080701 w903466

namespace w733938
open Ext
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : Ext L)

def w937865 {M : Type*} [w694147 M] (x : w560912 M) (A : ℝ) : Prop :=
  (∀ a ≤ 0, x.step a = ⊤) ∧ ∀ a, A < a → x.step a = ⊥

theorem w904730 {M : Type*} [w694147 M] : w937865 (0 : w560912 M) 0 := by
  refine ⟨fun a ha => ?_, fun a ha => ?_⟩
  · rw [w560912.w767154, if_pos ha]
  · rw [w560912.w767154, if_neg (not_le.mpr ha)]

theorem w794225 {M : Type*} [w694147 M] (c : ℝ≥0) (T : M) :
    w937865 (c • w560912.v777704 T) (c : ℝ) := by
  by_cases hc : c = 0
  · subst hc
    rw [w903466.v720974]
    simpa using (w904730 : w937865 (0 : w560912 M) 0)
  · have hpos : (0 : ℝ) < c := lt_of_le_of_ne c.2 (fun h => hc (NNReal.coe_eq_zero.mp h.symm))
    refine ⟨fun a ha => ?_, fun a ha => ?_⟩
    · rw [w560912.w927538 hc]
      exact w560912.w810909 T (div_nonpos_of_nonpos_of_nonneg ha hpos.le)
    · rw [w560912.w927538 hc]
      exact w560912.w768250 T ((one_lt_div hpos).mpr ha)

theorem w117417 {M : Type*} [w694147 M] {x y : w560912 M} {A B : ℝ} (hx : w937865 x A)
    (hy : w937865 y B) : w937865 (x ⊞₂ y) (A + B) := by
  refine ⟨fun c hc => ?_, fun c hc => ?_⟩
  · rw [w560912.w823686]
    refine le_antisymm le_top (le_iInf₂ fun c' hc' => ?_)
    have w120835 : c' < c := hc'
    refine le_trans ?_ (le_iSup (fun a => x.step a ⊓ y.step (c' - a)) (c' / 2))
    rw [hx.1 _ (by linarith), hy.1 _ (by linarith), inf_top_eq]
  · rw [w560912.w823686]
    refine le_antisymm ?_ bot_le
    have hm : (A + B + c) / 2 ∈ Set.Iio c := by
      show (A + B + c) / 2 < c
      linarith
    refine le_trans (iInf₂_le ((A + B + c) / 2) hm) (iSup_le fun a => ?_)
    by_cases ha : A < a
    · rw [hx.2 a ha, bot_inf_eq]
    · rw [hy.2 _ (by linarith), inf_bot_eq]

theorem w719981 {M : Type*} [w694147 M] {ι : Type} (u : ι → w560912 M) (r : ι → ℝ)
    (hu : ∀ j, w937865 (u j) (r j)) (l : List ι) :
    w937865 ((l.map u).foldr (· ⊞₂ ·) 0) (l.map r).sum := by
  induction l with
  | nil => simpa using (w904730 : w937865 (0 : w560912 M) 0)
  | cons j l ih =>
    simpa only [List.map_cons, List.foldr_cons, List.sum_cons] using w117417 (hu j) ih

theorem w468551 {k : ℕ} (T : Fin k → h.W.M.Sub Unit) (c : Fin k → ℝ≥0) :
    (∀ a ≤ 0, (w381257 Finset.univ fun j => c j • w560912.v777704 (T j)).step a = ⊤) ∧
      ∀ a, ∑ j, (c j : ℝ) < a → (w381257 Finset.univ fun j => c j • w560912.v777704 (T j)).step a = ⊥ := by
  have key := w719981 (fun j => c j • w560912.v777704 (T j)) (fun j => (c j : ℝ))
    (fun j => w794225 (c j) (T j)) (Finset.univ : Finset (Fin k)).toList
  rw [Finset.sum_map_toList] at key
  exact key

end w733938

end w883580.Field
