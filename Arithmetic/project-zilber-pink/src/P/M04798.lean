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

theorem w704282 (x y : M.F) :
    w560912.w663959 (w860461 ι x) (w860461 ι y) = (Fintype.card ι : ℝ≥0) • w560912.w663959 x y := by
  refine w560912.w562734 _ _ fun a b => ?_
  rw [w518136, w518136, ← w620820, w230914, w814998, ← w230914, ← w560912.w076839]
  simp

theorem w187806 (x : M.F) : (w860461 ι x).v008408 = (Fintype.card ι : ℝ≥0) • x.v008408 := by
  simp only [w560912.v008408, w704282]
  exact Measure.map_smul _ measurable_fst.aemeasurable

private theorem w556185 (x : M.F) : (w860461 ι x).v463997 = Fintype.card ι * x.v463997 := by
  simp only [w560912.v463997, w187806, integral_smul_nnreal_measure, NNReal.smul_def, smul_eq_mul,
    NNReal.coe_natCast]

theorem w806421 (x y : M.F) : w860461 ι (x ⊞₂ y) = w860461 ι x ⊞₂ w860461 ι y := by
  refine (w560912.w044329 (fun a b => ?_) ?_).symm
  · rw [w518136, w518136, w518136, ← w620820]
    exact w671133 (w560912.w570824 x y a b)
  · rw [w556185, w556185, w556185, w560912.w115079, mul_add]

theorem w590117 : w860461 ι (0 : M.F) = 0 := by
  refine w560912.w014939 dense_univ fun a _ => ?_
  rw [w518136, w560912.w767154, w560912.w767154]
  split_ifs <;> simp

theorem w901900 {x x' : M.F} (h : w560912.w880964 x x') : w560912.w880964 (w860461 ι x) (w860461 ι x') := by
  unfold w560912.w880964 at *
  rw [← w806421, h, w590117]

theorem w530824 (x : M.F) : w860461 Unit x = x :=
  w560912.w014939 dense_univ fun a _ => by rw [w518136, w972527]

theorem w859260 {x x' : M.F} (h : w560912.w880964 x x') : ∃ E : Set M.tov747052.w775052,
    ∀ (ι : Type) [Fintype ι] (S : M.Sub ι),
      w560912.w911999 (w860461 ι x) (w860461 ι x') S ↔ ∀ e ∈ E, S.v945542 e ≤ S := by
  refine ⟨{e | ∃ a, x.v008408 {a} = 0 ∧ e * e = e ∧ v945542 e ⊤ = x.step a ∧
    v945542 (1 - e) ⊤ = x'.step (-a)}, fun ι _ S => ?_⟩
  rw [(w901900 h).w023243]
  simp only [w187806, w518136]
  constructor
  · rintro hS e ⟨a, ha, he, h1, h2⟩
    rw [w388351 he, w575873, w575873 (1 - e), h1, h2]
    exact hS a (by simp [ha])
  · intro hS a ha
    by_cases h0 : x.v008408 {a} = 0
    · obtain ⟨e, he, h1, h2⟩ := w009068 (h.v538817 h0)
      have := (w388351 he S).1 (hS e ⟨a, h0, he, h1, h2⟩)
      rwa [w575873, w575873 (1 - e), h1, h2] at this
    · have : IsEmpty ι := by simpa [h0, Fintype.card_eq_zero_iff] using ha
      refine Sub.ext fun y => ?_
      rw [show y = 0 from funext isEmptyElim]
      exact iff_of_true (zero_mem _) (zero_mem _)

theorem w880382 {x x' : M.F} (h : w560912.w880964 x x') (t : Matrix κ ι R) {S : M.Sub ι}
    (hS : w560912.w911999 (w860461 ι x) (w860461 ι x') S) :
    w560912.w911999 (w860461 κ x) (w860461 κ x') (S.map t) := by
  obtain ⟨E, hE⟩ := w859260 h
  refine (hE κ _).2 fun e he => ?_
  rw [w312588]
  exact v146988 t ((hE ι S).1 hS e he)

theorem w405950 {x x' : M.F} (h : w560912.w880964 x x') (t : Matrix κ ι R) {S : M.Sub κ}
    (hS : w560912.w911999 (w860461 κ x) (w860461 κ x') S) :
    w560912.w911999 (w860461 ι x) (w860461 ι x') (S.v663963 t) := by
  obtain ⟨E, hE⟩ := w859260 h
  refine (hE ι _).2 fun e he => ?_
  have hS' := (hE κ S).1 hS e he
  rw [v186788]
  intro y hy
  obtain ⟨z, hz, rfl⟩ := w046610.1 hy
  rw [v205885] at hz ⊢
  have hc : v089970 _ t (fun i => e.1 (z i)) = fun k => e.1 (v089970 _ t z k) := by
    funext k
    simp [w830422, map_sum, map_smul]
  rw [hc]
  exact v186788.1 hS' (w046610.2 ⟨_, hz, rfl⟩)

theorem w029264 {x x' : M.F} (h : w560912.w880964 x x') {𝒰 : Set (M.Sub Unit)}
    (h𝒰 : ∀ U ∈ 𝒰, w560912.w911999 x x' U)
    {S : M.Sub ι} (hS : v968609 𝒰 ι S) : w560912.w911999 (w860461 ι x) (w860461 ι x') S := by
  induction hS with
  | @gen U hU => rw [w530824, w530824]; exact h𝒰 U hU
  | bot ι => exact (w901900 h).w426676.1
  | inf _ _ ha hb => exact (w901900 h).w426676.2.2.2.1 ha hb
  | sup _ _ ha hb => exact (w901900 h).w426676.2.2.1 ha hb
  | map t _ ha => exact w880382 h t ha
  | comap t _ hb => exact w405950 h t hb

end w357961.w904066
