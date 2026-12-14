module

public import P.M07586
public import P.M75375
import P.M77897

@[expose] public section

open MeasureTheory
open scoped NNReal
noncomputable section
namespace w357961.w904066
universe u
open v747052 v747052.Sub w322504 w903466

variable {R : Type} [CommRing R] {M : w322504.{u} R} {ι κ : Type} [Fintype ι] [Fintype κ]

theorem w704282 (x y : M.F) : w560912.w663959 (w860461 ι x) (w860461 ι y) = (Fintype.card ι : ℝ≥0) • w560912.w663959 x y :=
  w560912.w562734 _ _ fun a b => by
    rw [measureReal_nnreal_smul_apply, w560912.w076839, w518136, w518136, ← w620820, w230914, w230914, w814998,
      NNReal.coe_natCast]

theorem w187806 (x : M.F) : (w860461 ι x).v008408 = (Fintype.card ι : ℝ≥0) • x.v008408 := by
  rw [w560912.v008408, w704282, Measure.map_smul _ (by fun_prop), w560912.v008408]

theorem w806421 (x y : M.F) : w860461 ι (x ⊞₂ y) = w860461 ι x ⊞₂ w860461 ι y := by
  have law : (w860461 ι (x ⊞₂ y)).v008408 = (w860461 ι x ⊞₂ w860461 ι y).v008408 := by
    rw [w187806, w560912.w773403, w560912.w773403, w704282, Measure.map_smul _ (by fun_prop)]
  ext1
  funext c
  refine (w919496.w088851 ?_ (by rw [← w560912.w212221, ← w560912.w212221, law])).symm
  refine w560912.w139756 (fun a b => ?_) c
  rw [w518136, w518136, w518136, ← w620820]
  exact w671133 (w560912.w570824 x y a b)

theorem w590117 : w860461 ι (0 : M.F) = 0 := by
  ext1
  funext a
  rw [w518136, w560912.w767154, w560912.w767154]
  split_ifs
  exacts [w594939, w263093]

theorem w901900 {x x' : M.F} (h : w560912.w880964 x x') : w560912.w880964 (w860461 ι x) (w860461 ι x') := by
  rw [w560912.w880964, ← w806421, h, w590117]

theorem w530824 (x : M.F) : w860461 Unit x = x := w560912.ext (funext fun a => w972527 (x.step a))

theorem w859260 {x x' : M.F} (h : w560912.w880964 x x') : ∃ E : Set M.tov747052.w775052,
    ∀ (ι : Type) [Fintype ι] (S : M.Sub ι), w560912.w911999 (w860461 ι x) (w860461 ι x') S ↔ ∀ e ∈ E, S.v945542 e ≤ S := by
  choose e he h₁ h₂ using fun a (ha : x.v008408 {a} = 0) => w009068 (h.v538817 ha)
  have cut : ∀ (ι : Type) [Fintype ι] (S : M.Sub ι) a ha,
      S.v945542 (e a ha) ≤ S ↔ S = S ⊓ (w860461 ι x).step a ⊔ S ⊓ (w860461 ι x').step (-a) := fun ι _ S a ha => by
    rw [w388351 (he a ha), w575873, w575873 (1 - e a ha), h₁, h₂, w518136, w518136]
  refine ⟨{f | ∃ a ha, e a ha = f}, fun ι _ S => ((w901900 h).w023243 S).trans ⟨?_, fun hS a ha => ?_⟩⟩
  · rintro hS _ ⟨a, ha, rfl⟩
    exact (cut ι S a ha).2 (hS a (by rw [w187806, Measure.smul_apply, ha, _root_.smul_zero]))
  · obtain _ | _ := isEmpty_or_nonempty ι
    · exact Subtype.ext (Subsingleton.elim _ _)
    · rw [w187806, Measure.smul_apply, smul_eq_zero] at ha
      have atom := ha.resolve_left (Nat.cast_ne_zero.2 Fintype.card_ne_zero)
      exact (cut ι S a atom).1 (hS _ ⟨a, atom, rfl⟩)

theorem w880382 {x x' : M.F} (h : w560912.w880964 x x') (t : Matrix κ ι R) {S : M.Sub ι}
    (hS : w560912.w911999 (w860461 ι x) (w860461 ι x') S) : w560912.w911999 (w860461 κ x) (w860461 κ x') (S.map t) := by
  obtain ⟨E, hE⟩ := w859260 h
  refine (hE κ _).2 fun e he => ?_
  rw [w312588]
  exact Sub.v146988 t ((hE ι S).1 hS e he)

theorem w405950 {x x' : M.F} (h : w560912.w880964 x x') (t : Matrix κ ι R) {S : M.Sub κ}
    (hS : w560912.w911999 (w860461 κ x) (w860461 κ x') S) : w560912.w911999 (w860461 ι x) (w860461 ι x') (S.v663963 t) := by
  obtain ⟨E, hE⟩ := w859260 h
  refine (hE ι _).2 fun e he => ?_
  rw [← w122697, ← w312588]
  exact (w316784 e (v142627 t S)).trans ((hE κ S).1 hS e he)

theorem w029264 {x x' : M.F} (h : w560912.w880964 x x') {𝒰 : Set (M.Sub Unit)} (h𝒰 : ∀ U ∈ 𝒰, w560912.w911999 x x' U)
    {S : M.Sub ι} (hS : v968609 𝒰 ι S) : w560912.w911999 (w860461 ι x) (w860461 ι x') S := by
  induction hS with
  | gen hU => rw [w530824, w530824]; exact h𝒰 _ hU
  | bot => exact (w901900 h).w426676.1
  | inf _ _ a b => exact (w901900 h).w426676.2.2.2.1 a b
  | sup _ _ a b => exact (w901900 h).w426676.2.2.1 a b
  | map t _ a => exact w880382 h t a
  | comap t _ a => exact w405950 h t a

end w357961.w904066
