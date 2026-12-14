import P.M65371

noncomputable section

namespace w439130.w285463

open w705092

namespace w411065
open NumberField IsDedekindDomain

theorem w701820 {F : Type} [Field F] [NumberField F] [DecidableEq (HeightOneSpectrum (𝓞 F))]
    (S : Finset (FinitePlace F)) :
    w563039 (S : Set (FinitePlace F)) =
      ∑ l ∈ S.image FinitePlace.maximalIdeal, Real.log (Ideal.absNorm l.asIdeal) := by
  rw [w563039, finsum_mem_coe_finset, Finset.sum_image]
  intro a _ b _ h
  exact FinitePlace.maximalIdeal_injective h

theorem w152786 {F : Type} [Field F] [NumberField F]
    [DecidableEq (HeightOneSpectrum (𝓞 F))] [DecidableEq (FinitePlace F)]
    (S : Finset (HeightOneSpectrum (𝓞 F))) :
    w563039 ((S.image FinitePlace.mk : Finset (FinitePlace F)) : Set (FinitePlace F)) =
      ∑ l ∈ S, Real.log (Ideal.absNorm l.asIdeal) := by
  rw [w701820, Finset.image_image]
  have h : (FinitePlace.maximalIdeal ∘ FinitePlace.mk : HeightOneSpectrum (𝓞 F) → _) = id :=
    funext FinitePlace.maximalIdeal_mk
  rw [h, Finset.image_id]

theorem w724181 (hF : w734735) {k K : Type} [Field k] [PerfectField k] [Field K]
    [Algebra k K] {g g' : ℕ} (h : w782387 k K g) (h' : w782387 k K g') : g = g' :=
  (((hF k K).1 g).1 h).2.symm.trans (((hF k K).1 g').1 h').2

end w411065

theorem w423324 : w704167 := by
  classical
  intro hFG w351038 hW w720662 hCE w739702 hPR g r ε B
  constructor
  · intro hI F E K _ _ _ _ _ _ _ j S hr hK ht w418967 m hm
    obtain ⟨C, ⟨e⟩⟩ := hCE F K (((hFG F K).1 g).1 hK).1
    have w376090 : C.w236986 = g :=
      w411065.w724181 hFG (hW F C).2.2.1 ((w351038 F C.field K e g).1 hK)
    obtain ⟨t, ht⟩ := ht
    obtain ⟨x, hx⟩ :=
      (w720662 F C).2.1 (j.comp (e : C.field →ₐ[F] K)) ⟨e.symm t, by simpa using ht⟩
    have w926297 : C.w392824 (S.image NumberField.FinitePlace.maximalIdeal) := by
      intro l hl
      have hw : NumberField.FinitePlace.mk l ∉ S := fun h =>
        hl (Finset.mem_image.2 ⟨_, h, NumberField.FinitePlace.maximalIdeal_mk l⟩)
      have hr' := (w351038 F C.field K e g).2.1 _ (w418967 _ hw)
      rw [← w376090] at hr'
      exact (w739702 F C (NumberField.FinitePlace.mk l) _ (hPR F l)).2 hr'
    have h := hI F E C x (j.comp (e : C.field →ₐ[F] K)) _ hr w376090 hx w926297 m hm
    rwa [(w351038 F C.field K e g).2.2 j, ← w411065.w701820] at h
  · intro hP F E _ _ _ _ _ C x j S hr hg hx w926297 m hm
    have hW' := (hW F C).2.2.1
    rw [hg] at hW'
    have h := hP F E C.field j (S.image NumberField.FinitePlace.mk) hr hW' hx.1 ?_ m hm
    · rwa [w411065.w152786] at h
    · intro w hw
      have hl : w.maximalIdeal ∉ S := fun h =>
        hw (Finset.mem_image.2 ⟨_, h, NumberField.FinitePlace.mk_maximalIdeal w⟩)
      have hr' := (w739702 F C (NumberField.FinitePlace.mk w.maximalIdeal) _ (hPR F _)).1 (w926297 _ hl)
      rwa [NumberField.FinitePlace.mk_maximalIdeal, hg] at hr'

end w439130.w285463
