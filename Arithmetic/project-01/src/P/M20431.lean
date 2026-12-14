import P.M86570
import P.M60607
import P.M49118

namespace w595962.v240081

open w242173.K w123946 Matrix w807688 CategoryTheory AlgebraicGeometry MonObj w357067.w664428

namespace w110572

variable {K : w870640} {A : w589644 K} {R : Type} [CommRing R] {i : K →+* R}

noncomputable def w664299 (f : A.X ⟶ A.X) [IsMonHom f] : w300491 A i →+ w300491 A i where
  toFun P := Additive.ofMul (P.hom ≫ f)
  map_zero' := one_comp f
  map_add' P Q := mul_comp P.hom Q.hom f

theorem w589602 (f : A.X ⟶ A.X) [IsMonHom f] :
    v790910.w921563 (A := w321856 A) (B := w321856 A) (w664299 f : w207321 A →+ w207321 A) :=
  ⟨Limits.pullback.fst _ _ ≫ f.left, by rw [Category.assoc, Over.w, Limits.pullback.condition],
    fun P s h₁ _ => by
      rw [← Category.assoc, h₁]
      rfl⟩

theorem w789246 (f : A.X ⟶ A.X) [IsMonHom f]
    (h : v790910.w921563 (A := w321856 A) (B := w321856 A) (w664299 f : w207321 A →+ w207321 A))
    (e : w340002 →+* ℂ) (P : v790910.w300491 (w321856 A) (e.comp (algebraMap K w340002))) :
    (v790910.w588463.ext h e rfl rfl P).v207258 = P.v207258 ≫ f.left := by
  have hm : v790910.w588463.v207258 h = Limits.pullback.fst _ _ ≫ f.left := v790910.w588463.w962062
    ((v790910.w588463.w832917 h).trans (by
      rw [Category.assoc, Over.w]
      exact Limits.pullback.condition.symm))
    (fun P => (v790910.w588463.w886410 h P).trans (by rw [v790910.w588463.w042697_assoc]; rfl))
  change v790910.w588463.v762676 e rfl P ≫ v790910.w588463.v207258 h = _
  rw [hm, v790910.w588463.w042697_assoc]

end w110572

open w110572 in
theorem w619075 : w110572 := by
  intro K _ A e m c U t u x k Z X f law
  obtain ⟨T, hT⟩ : ∃ T : Matrix (Fin (dim A)) (Fin (dim A)) ℂ, ∀ z,
      (u (T *ᵥ z)).v207258 = (u z).v207258 ≫ f.hom.hom.left := by
    have h := w589602 (A := A) f.hom.hom
    obtain ⟨T, hT⟩ := w035832 (A := w321856 A) (B := w321856 A) (e := e) (t := t) (t' := t)
      (u := u) (u' := u) h ⟨x.1, x.2, x.3, x.4⟩ ⟨x.1, x.2, x.3, x.4⟩
    exact ⟨T, fun z =>
      (congrArg v790910.w300491.v207258 (hT z)).symm.trans (w789246 f.hom.hom h e (u z))⟩
  obtain ⟨E, hE⟩ := Z.w499241.w867373
  set M := Z.linear⁻¹ * T * Z.linear with hM
  let real : V (Fin (dim A)) →ₗ[ℝ] V (Fin (dim A)) :=
    E.symm.toLinearMap ∘ₗ (M.mulVecLin.restrictScalars ℝ) ∘ₗ E.toLinearMap
  have w359302 (a) : w443008 Z.Ω (real a) = M *ᵥ w443008 Z.Ω a := by
    simp [real, ← hE]
  have w536100 (a) : (Z.cover (real a)).v207258 = (Z.cover a).v207258 ≫ f.hom.hom.left := by
    rw [Z.w673644, Z.w673644, w359302, mulVec_mulVec, hM, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
      mul_nonsing_inv _ Z.det_ne_zero.isUnit, Matrix.one_mul, ← mulVec_mulVec, hT]
  have hcov (a) : Z.cover (real a) = w664299 f.hom.hom (Z.cover a) := w300491.ext (w536100 a)
  have rat (l) : IsRat (real (w502884 l)) := by
    obtain ⟨l', hl'⟩ := Z.kernel (real (k • w502884 l)) (by rw [hcov, Z.exponent, map_zero])
    exact ⟨k, l', Z.ne_zero, by rw [Nat.cast_smul_eq_nsmul, ← map_nsmul, hl']⟩
  obtain ⟨p, hp⟩ := w175901 rat
  refine ⟨⟨p, real, fun a => (hp a).symm, ⟨M, fun a => by rw [law.period, w359302]⟩,
    fun a ha => ?_, fun σ a a' ha => ?_⟩, fun a => ?_⟩
  · obtain ⟨b, hb, hb'⟩ := w544855.w030019.1 ((law.periods (v382633 (p a))).2 (by
      rw [hp, hcov, (law.periods (v382633 a)).1 (w544855.w030019.2 ⟨a, ha, rfl⟩), map_zero]))
    rwa [← w663529.w055114 hb']
  · refine (law.action σ _ _).2 ?_
    have hm := (law.action σ a a').1 ha
    unfold w890608.w492574 at hm ⊢
    rw [hp, hp, w536100, w536100, hm, Category.assoc]
  · change (Z.cover (real a)).hom = _
    rw [hcov]
    rfl

end w595962.v240081
