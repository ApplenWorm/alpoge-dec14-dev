import P.M58392

noncomputable section

namespace w439130.w285463

open w705092

namespace w058759

theorem w130409 (b : w625153) (w573381 : w712523) {F : Type} [Field F] (C : w285463 F)
    (Δ : Set C.X) (f : C.field) :
    (∀ y ∈ Δ, w593040 y f) ↔ ∀ Q ∈ v101491 Δ, Q.valuation f < 1 := by
  obtain ⟨-, e, he⟩ := b.w878208 F C
  constructor
  · rintro h Q ⟨y, hy, hQ⟩
    exact ((w573381 F C y Q hQ).1 f).1 (h y hy)
  · intro h y hy
    exact ((w573381 F C y (e y).1 (he y).1).1 f).2 (h _ ⟨y, hy, (he y).1⟩)

end w058759

theorem w058759 : w095398 := by
  intro b w840653 w254772 w876472 w033399 w573381 w244367 w542458 F _ _ P w O hO
  obtain ⟨w653367, -, hgen, -⟩ := b.words' F P.C
  refine ⟨fun j I hg hj hI => ?_, fun u f hP => ?_⟩
  · have w153368 : ∀ f (a : w801563 j), j f = a.1 →
        (a ∈ I ↔ ∀ Q ∈ v101491 (P.Δ : Set P.C.X), Q.valuation f < 1) := by
      intro f a w741467
      rw [hI f a w741467]
      exact w058759.w130409 b w573381 P.C _ f
    constructor
    · intro hG
      exact w840653 F P.C.field P.C.w236986 w O j hO hgen hj.1 _ I w153368 (w244367 F P w O j hO hj hG)
    · intro hD
      exact w542458 F P w O j hO hj (w254772 F P.C.field P.C.w236986 w O j hO hgen hj.1 hg _ I w153368 hD)
  · obtain ⟨hu, w960908, w295639, w157548⟩ := hP
    obtain ⟨j, hj⟩ := (b.w532696 F P.C).1 P.x
    have w472461 : (j u).order < 0 := by
      by_contra h
      exact w960908 ((hj.2 u).1 (not_lt.1 h))
    have w592256 : Transcendental F u := by
      intro halg
      obtain ⟨c, hc⟩ := w653367.2 u halg
      apply w960908
      rw [← hc]
      refine (hj.2 _).1 ?_
      rw [AlgHom.commutes]
      have hC : (algebraMap F (LaurentSeries F)) c = HahnSeries.C c := by
        rw [HahnSeries.algebraMap_apply', PowerSeries.algebraMap_apply, Algebra.algebraMap_self,
          RingHom.id_apply, HahnSeries.ofPowerSeries_C]
      rw [hC, HahnSeries.order_C]
    have h0 : w782387 F P.C.field 0 := ((w876472 F P.C.field).1 u w592256 hu).1
    have hg0 : P.C.w236986 = 0 := by
      have e1 := ((b.w290286 F P.C.field).1 _).1 hgen
      have e2 := ((b.w290286 F P.C.field).1 _).1 h0
      exact e1.2.symm.trans e2.2
    have w041899 : ∀ p : Polynomial F, f ∣ p ↔
        ∀ Q ∈ v101491 (P.Δ : Set P.C.X), Q.valuation (Polynomial.aeval u p) < 1 := fun p =>
      (w157548 p).trans (w058759.w130409 b w573381 P.C _ _)
    rw [← w033399 F P.C.field P.C.w236986 w O j hO hgen hj.1 hg0 _ u f hu w472461 w295639 w041899]
    exact ⟨w244367 F P w O j hO hj, w542458 F P w O j hO hj⟩

end w439130.w285463
