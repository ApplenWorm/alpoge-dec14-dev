import P.M03501
import P.M58816
import P.M69909

noncomputable section

open Module Filter IntermediateField
open scoped LaurentSeries

namespace w439130.w705092.Field

theorem w582280 : w009499 := by
  intro _ hc hp hs k K _ _ _ _ g j hg ⟨t, ht⟩
  obtain ⟨hr, hP⟩ := hp k K g j hg ⟨t, ht⟩
  obtain ⟨y, hy, h⟩ := hs k K g j hg ⟨t, ht⟩
  obtain ⟨w592256, hfd, w000881⟩ := hg.2 y fun ⟨a, e⟩ => h.ne (e ▸ w233286 j a)
  obtain ⟨-, hD, hF, hm, -⟩ := hc k K y w592256 hfd
  have off := w402279 hy h
  have w348245 : ∀ f, ∃ c ≠ 0, w096939 j c ∧ w096939 j (c * f) := fun f => (hF f).imp fun c ⟨hc, h0, hi⟩ =>
    ⟨h0, (off _).2 (isIntegral_algebraMap (x := (⟨c, hc⟩ : Algebra.adjoin k {y}))), (off _).2 hi⟩
  have neg : ∀ f, w096939 j f → ∃ i : ℕ, (j f).order = -i := fun f hf =>
    ⟨(-(j f).order).toNat, by have := w202280 hg hP hf; omega⟩
  refine ⟨⟨fun z hz => ?_, ?_⟩, w468740 hr hy h inferInstance, w348245⟩
  · obtain ⟨f, hf, rfl⟩ := (hr z).1 hz
    exact w202280 hg hP hf
  let S : AddSubmonoid ℕ :=
    { carrier := {i | ∃ f, w096939 j f ∧ f ≠ 0 ∧ (j f).order = -i}
      zero_mem' := ⟨1, (off _).2 isIntegral_one, one_ne_zero, by simp⟩
      add_mem' := fun ⟨f, hf, w085608, e⟩ ⟨f', hf', w176980, e'⟩ => ⟨_, (off _).2 (((off _).1 hf).mul ((off _).1 hf')),
        mul_ne_zero w085608 w176980, by rw [w962864 j w085608 w176980, e, e']; omega⟩ }
  obtain ⟨c, c0, hc, hct⟩ := w348245 t
  have t0 : t ≠ 0 := by rintro rfl; simp at ht
  obtain ⟨a, ha⟩ := neg _ hct
  obtain ⟨d, hd⟩ := neg _ hy
  have ha' := w962864 j c0 t0
  refine .trans (congrArg _ (Set.ext fun i => ?_)) (w762110 S (a := a) (d := d) ⟨_, hct, mul_ne_zero c0 t0, ha⟩
    ⟨c, hc, c0, by omega⟩ (by omega) (w000881.mono fun m e => .trans (congrArg (· + g) ?_) e))
  · refine ⟨fun hi ⟨f, hf, _, e⟩ => hi _ ((hr _).2 ⟨f, hf, rfl⟩) e, fun hi z hz e => hi ?_⟩
    obtain ⟨f, hf, rfl⟩ := (hr z).1 hz
    rcases eq_or_ne f 0 with rfl | w085608
    · exact (show i = 0 by simpa using e) ▸ S.zero_mem
    · exact ⟨f, hf, w085608, e⟩
  have hO : {n : ℤ | ∃ v ∈ w146028 k y m, v ≠ 0 ∧ ((j : K →+ k⸨X⸩) v).order = n} =
      (fun i : ℕ => -(i : ℤ)) '' {i | i ∈ S ∧ i ≤ m * d} := by
    have : ∀ v (i : ℕ), (j v).order = -i → (v ∈ w146028 k y m ↔ w096939 j v ∧ i ≤ m * d) := fun v i e => by
      rw [hm, ← off]
      refine and_congr_right fun w573381 => ?_
      rw [w738002 hP h w573381, hd, e, mul_neg, neg_le_neg_iff]
      norm_cast
    ext n
    constructor
    · rintro ⟨v, w573381, v0, rfl⟩
      obtain ⟨i, e⟩ := neg v ((off _).2 ((hm _ _).1 w573381).1)
      exact ⟨i, ⟨⟨v, ((this v i e).1 w573381).1, v0, e⟩, ((this v i e).1 w573381).2⟩, e.symm⟩
    · rintro ⟨i, ⟨⟨v, w573381, v0, e⟩, hi⟩, rfl⟩
      exact ⟨v, (this v i e).2 ⟨w573381, hi⟩, v0, e⟩
  rw [(w843330 (j : K →+ k⸨X⸩) j.injective (w066778 j) _
    (hO ▸ ((Set.finite_Iic _).subset fun _ h => h.2).image _)).2, hO,
    Set.ncard_image_of_injective _ fun _ _ h => by simpa using h]

end w439130.w705092.Field
