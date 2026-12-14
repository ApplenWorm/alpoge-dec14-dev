import P.M08415

noncomputable section
namespace w439130.w906888.w731238.w853034
open w357961.w560388.w846893 w357961.w560388.w846893.w062986
  w357961.w560388.w846893.w458571 MvPolynomial

namespace w644234

theorem w618092 {p : ℕ} [Fact p.Prime] {S S' : Type} [CommRing S] [CommRing S'] (g : S →+* S')
    (ξ : WittVector p S) : WittVector.map g (WittVector.frobenius ξ) = WittVector.frobenius (WittVector.map g ξ) := by
  ext n
  simp only [WittVector.map_coeff, WittVector.coeff_frobenius, MvPolynomial.aeval_eq_eval₂Hom]
  rw [← RingHom.comp_apply, MvPolynomial.comp_eval₂Hom, RingHom.ext_int (g.comp (algebraMap ℤ S)) (algebraMap ℤ S')]
  rfl

theorem w801608 {p : ℕ} [Fact p.Prime] {S S' : Type} [CommRing S] [CommRing S'] (g : S →+* S') (i : ℕ)
    (ξ : WittVector p S) : WittVector.map g (w474281 p i ξ) = w474281 p i (WittVector.map g ξ) := by
  induction i generalizing ξ with
  | zero => rfl
  | succ i ih =>
    simp only [w474281, Function.iterate_succ_apply] at ih ⊢
    rw [ih, w618092]

end w644234

theorem w650230 (h : w909264) : w644234 := by
  intro p _ ι _ _ dep c K _ _ _ A E _ _ _ _ D t ht f T hc w469651 hf hT hcoeff w107972
  obtain ⟨M, hM⟩ := Finite.exists_le fun β : v973332 dep => D + β.1.2 + 1
  obtain ⟨n, h1, h2, h3⟩ := hT.w211147 hc K M fun I β hI => hf (by
    rw [hcoeff, map_zero, w469651 I β ((Nat.pow_le_pow_right (Fact.out : p.Prime).pos (hM β)).trans hI)])
  refine ⟨n, M, ⟨fun β i => ?_, h2, fun β x hx => hf ?_⟩, hM, fun x => ?_⟩
  · refine (Submodule.span_le.2 ?_ : w322549 p K T _ ≤ _) (h1 β i)
    rintro _ ⟨I, hI, rfl⟩
    exact (w416869 ht).2 (Submodule.subset_span ⟨I, hI, hcoeff I⟩)
  · have hb : w189907 p K t (fun w => p ^ (D + β.1.2 + 1) ≤ w β) ≤ ⊥ := by
      refine Submodule.span_le.2 ?_
      rintro _ ⟨I, hI, rfl⟩
      exact w469651 I β hI
    rw [map_zero]
    exact hb ((w416869 ht).1 hx)
  · rw [← w107972 x, h3, map_prod (ev A _ _)]
    refine congrArg f (Finset.prod_congr rfl fun β _ => ?_)
    rw [map_prod]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [h p (w088082 dep) c A (w400189 K) (w300491.map (algebraMap K A) x) β i (n β i), w644234.w801608]
    rfl

end w439130.w906888.w731238.w853034
