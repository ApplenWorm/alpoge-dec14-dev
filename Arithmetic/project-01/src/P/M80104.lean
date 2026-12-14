import P.M60607
import P.M86570
import P.M83381
import P.M75231

namespace w595962.v240081

open w242173.K w123946 w807688 Matrix CategoryTheory AlgebraicGeometry NumberField w544855

namespace w853085

theorem v439727 {K R R' : Type} [Field K] [Field R] [Field R'] (A : w589644 K) {i : K →+* R}
    {i' : K →+* R'} (ψ : R →+* R') (h : ψ.comp i = i') : Function.Injective (w300491.map A ψ h) := by
  intro P Q e
  have : Flat (w756521 ψ) := by
    rw [HasRingHomProperty.Spec_iff (P := @Flat)]
    let _ := ψ.toAlgebra
    exact (inferInstance : Module.Flat R R')
  have : Surjective (w756521 ψ) := ⟨fun x => ⟨Classical.arbitrary _, Subsingleton.elim _ _⟩⟩
  have := Flat.epi_of_flat_of_surjective (w756521 ψ)
  exact w300491.ext ((cancel_epi (w756521 ψ)).mp (congrArg w300491.v207258 e))

theorem w463656 {R S T : Type} [CommRing R] [CommRing S] [CommRing T] (f : R →+* S) (g : S →+* T) :
    w756521 g ≫ w756521 f = w756521 (g.comp f) := by
  simp [w756521, ← Spec.map_comp, ← CommRingCat.ofHom_comp]

end w853085

theorem w475234 : w853085 := by
  intro K _ A e m c U t u hu k Z X S w hL hS hw γ ⟨E, f⟩ n P hn hP
  obtain ⟨ψ, hψ⟩ := w239205.T.w944604 e γ.1
  let σ : w807688.v050344 (e '' K) := ⟨ψ, by
    rintro _ ⟨z, hz, rfl⟩
    rw [hψ, γ.2 z hz]⟩
  have pS : E.p ∉ S := fun mem => hw E.p mem E.prime.out (by
    have := (w093269 E E.p).2 dvd_rfl
    simpa [w385141] using this)
  have fix := hS e E.p E.e σ γ.1 pS (fun z => hψ z) f
  have n₀ : n ≠ 0 := by
    rintro rfl
    exact hn ((w093269 E 0).2 (dvd_zero _))
  obtain ⟨a, ha⟩ : ∃ a, Z.cover a = w300491.map A e rfl P := by
    obtain ⟨v, w573381⟩ := hu.surj (w300491.map A e rfl P)
    obtain ⟨w', rfl⟩ := mulVec_surjective_iff_isUnit.2 ((isUnit_iff_isUnit_det _).2 Z.det_ne_zero.isUnit) v
    obtain ⟨R, hR⟩ := Z.w499241.w867373
    obtain ⟨x, rfl⟩ := R.surjective w'
    exact ⟨x, by rw [Z.w673644, ← hR]; exact w573381⟩
  obtain ⟨b, hb, hba⟩ := w544855.w030019.1 ((hL.periods (n • a)).2 (by
    rw [map_nsmul, ha, ← map_nsmul, hP, map_zero]))
  set y : w811617 (Fin (dim A)) := (n : ℚ)⁻¹ • b with hy
  have ry : v382633 y = a := by
    have nR : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 n₀
    ext i
    · have := congrFun (congrArg Prod.fst hba) i
      simp [v382633, y] at this ⊢
      rw [this]
      field_simp
    · have := congrFun (congrArg Prod.snd hba) i
      simp [v382633, y] at this ⊢
      rw [this]
      field_simp
  have ny : n • (y : w811617 (Fin (dim A)) ⧸ X.lattice) = 0 := by
    rw [← QuotientAddGroup.mk_nsmul, hy, ← Nat.cast_smul_eq_nsmul ℚ, smul_smul,
      mul_inv_cancel₀ (Nat.cast_ne_zero.2 n₀), one_smul]
    exact (QuotientAddGroup.eq_zero_iff b).2 hb
  have mv := (hL.action σ y y).1 (fix n _ (fun d => hn ((w093269 E n).2 d)) ny)
  rw [ry] at mv
  refine w853085.v439727 A e rfl ?_
  apply w300491.ext
  have e₁ : (w300491.map A e rfl P).v207258 = w756521 e ≫ P.v207258 := rfl
  have e₂ : (w300491.map A e rfl (γ • P)).v207258 = w756521 e ≫ w756521 (γ.1 : w340002 →+* w340002) ≫ P.v207258 := rfl
  rw [e₂, ← ha, mv, ha, e₁, ← Category.assoc, ← Category.assoc, w853085.w463656, w853085.w463656]
  congr 2
  exact (RingHom.ext fun z => hψ z).symm

end w595962.v240081
