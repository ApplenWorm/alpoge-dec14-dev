import P.M83913
import P.M25320
import P.M86494

noncomputable section

open scoped LaurentSeries
open IsLocalRing

namespace w439130.w705092.w541206.v476208

open w439130.w705092.w541206

theorem w830226 : w377635 := by
  intro hS O K _ _ _ _ _ _ g C hg hC hy hf
  obtain ⟨w472461, w328243⟩ := w033118.w368349 hS C hg hC hy hf
  obtain ⟨Cb, w155199, w642460, w050878⟩ :=
    (hS.w811665 (ResidueField O) g (w943840.v579139 C.ring)).1 w472461 w328243
  obtain ⟨C', hC', -, w633072, hlift⟩ := w721757.w300472 hS C hg hC hy Cb w155199 w642460 w050878
  choose y w275887 hyk using hlift
  have w639332 : ∀ j w, C'.c j w ∈ (algebraMap O K).range := fun j w =>
    ⟨(y j).coeff (w - j), by rw [w569116.c, ← w275887]; rfl⟩
  obtain ⟨D, hD, w954259, -, -⟩ :=
    (hS.w814691 K g C' hC').2.2.2.2.2.2 O (algebraMap O K) (IsFractionRing.injective O K) w639332
  refine ⟨D, hD, by rw [w954259]; exact w633072, ?_⟩
  have hDf : ∀ j, D.f j = y j := by
    intro j
    ext n
    apply IsFractionRing.injective O K
    have := congrArg (fun E : w569116 K g => (E.f j).coeff n) w954259
    simp only [w569116.map] at this
    rw [← w275887 j] at this
    simpa using this
  intro j w hw
  have := w642460 j w hw
  simp only [w569116.c, w569116.map] at this ⊢
  rw [hDf j, hyk j]
  exact this

end w439130.w705092.w541206.v476208
