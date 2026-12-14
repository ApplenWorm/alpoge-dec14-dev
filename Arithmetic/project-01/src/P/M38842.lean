import P.M74162
import P.M23895

set_option autoImplicit false
namespace w872523.P.w188418
open w630365 CategoryTheory AlgebraicGeometry MonObj Matrix Multiplicative Limits MonoidalCategory
open w595962 (w683817 v589840 w633309)
variable {K : w186652} {A B : w864268 K} {e : v864631 →+* ℂ} {g g' : ℕ} {F : w683817 (w691979 A) e g} {F' : w683817 (w691979 B) e g'}
  {φ : w807688.w207321 (w691979 A) →+ w807688.w207321 (w691979 B)} {a : Matrix (v589840 g') (v589840 g) ℤ}

theorem inj (A : w864268 K) (e : v864631 →+* ℂ) : Function.Injective (w807688.w300491.map (w691979 A) e rfl : w807688.w207321 (w691979 A) →+ _) :=
  v790910.w350878 ⟨A.X, A.grp, A.proper, A.integral⟩ e rfl
theorem tor (h : w178482 F F' φ a) (n : ℕ+) (m : v589840 g → ℤ) : φ (F.torsion fun i => m i / n) = F'.torsion fun i => (a *ᵥ m) i / n :=
  inj B e (by
    rw [h _ (fun i => m i / n) ((F.map_torsion _).trans (by simp)), F'.map_torsion]
    congr 2
    funext i
    simp [mulVec, dotProduct, add_div, Finset.sum_div, mul_div_assoc])
theorem v569334 (h : w178482 F F' φ a) {n : ℕ} (i : w310676 a n) {P : w807688.w207321 (w691979 A)} (z : φ P = 0) : n • P = 0 := by
  obtain ⟨-, b, hb⟩ := i
  obtain ⟨w, hw⟩ := F.w930496.surj (w807688.w300491.map (w691979 A) e rfl P)
  obtain ⟨x, rfl⟩ := F.w154870.2.2 w
  obtain ⟨m, hm⟩ := (F'.kernel _).1 ((h P x hw.symm).symm.trans (by rw [z, _root_.map_zero]))
  have e1 : v930430 ℝ a *ᵥ x = fun i => (m i : ℝ) := F'.w154870.2.1 (hm.trans (by simp))
  have e2 : v930430 ℝ b * v930430 ℝ a = n • 1 := by
    have := congrArg (Int.castRingHom ℝ).mapMatrix hb
    rw [map_nsmul, _root_.map_one] at this
    exact (Matrix.map_mul (f := Int.castRingHom ℝ)).symm.trans this
  have w694113 := congrArg (v930430 ℝ b *ᵥ ·) e1
  simp only [mulVec_mulVec, e2, smul_mulVec, one_mulVec] at w694113
  refine inj A e ?_
  rw [map_nsmul, ← hw, ← map_nsmul, _root_.map_zero, F.kernel]
  refine ⟨b *ᵥ m, (mulVec_smul _ n _).symm.trans (congrArg _ (funext fun i => ?_))⟩
  simpa [mulVec, dotProduct] using congrArg Complex.ofReal (congrFun w694113 i)
theorem w727954 : w756521 (RingHom.id v864631) = 𝟙 _ := by simp [w756521]
theorem w056253 {X : CategoryTheory.Over (Spec (.of v864631))} (h1 : LocallyOfFiniteType X.hom) (h2 : AlgebraicGeometry.IsReduced X.left) (f f' : X ⟶ (w199037 B).X)
    (h : ∀ P : CategoryTheory.Over.mk (w756521 (RingHom.id v864631)) ⟶ X, P ≫ f = P ≫ f') : f = f' := by
  have := B.proper
  have : IsSeparated (w199037 B).X.hom := (inferInstance : IsSeparated (pullback.snd B.X.hom (w756521 (algebraMap K v864631))))
  exact CategoryTheory.Over.OverMorphism.ext (v790910.w588463.w319556 X.hom (w199037 B).X.hom ((CategoryTheory.Over.w f).trans (CategoryTheory.Over.w f').symm) fun s hs =>
    congrArg (fun z : CategoryTheory.Over.mk (w756521 (RingHom.id v864631)) ⟶ (w199037 B).X => z.left) (h (CategoryTheory.Over.homMk s (hs.trans w727954.symm))))
theorem w224608 {X S : Scheme.{0}} {k : Type} [Field k] (f : X ⟶ S) (s : Spec (.of k) ⟶ S) (h1 : IsProper f) (h2 : GeometricallyIntegral f) :
    (LocallyOfFiniteType (pullback.snd f s) ∧ AlgebraicGeometry.IsReduced (pullback f s)) ∧
      LocallyOfFiniteType (pullback.fst (pullback.snd f s) (pullback.snd f s) ≫ pullback.snd f s) ∧
        AlgebraicGeometry.IsReduced (pullback (pullback.snd f s) (pullback.snd f s)) := by
  have : AlgebraicGeometry.IsIntegral (pullback f s) := GeometricallyIntegral.geometrically_isIntegral _ _ _ (.of_hasPullback _ _)
  have : IsLocallyNoetherian (pullback f s) := LocallyOfFiniteType.isLocallyNoetherian (pullback.snd f s)
  have : AlgebraicGeometry.IsIntegral (pullback (pullback.snd f s) (pullback.snd f s)) := inferInstance
  exact ⟨⟨inferInstance, inferInstance⟩, inferInstance, inferInstance⟩
theorem v040221 (A : w864268 K) : (LocallyOfFiniteType (w199037 A).X.hom ∧ AlgebraicGeometry.IsReduced (w199037 A).X.left) ∧
    LocallyOfFiniteType ((w199037 A).X ⊗ (w199037 A).X).hom ∧ AlgebraicGeometry.IsReduced ((w199037 A).X ⊗ (w199037 A).X).left :=
  w224608 A.X.hom (w756521 (algebraMap K v864631)) A.proper A.integral
section
variable (u : w207321 A ≃* w703009 (RingHom.id _) (w199037 A))
noncomputable def v504839 (P : w807688.w207321 (w691979 A)) : w703009 (RingHom.id _) (w199037 A) := u P.hom
theorem w846032 (P Q : w807688.w207321 (w691979 A)) : v504839 u (P + Q) = v504839 u P * v504839 u Q := _root_.map_mul u P.hom Q.hom
theorem w745717 (n : ℕ) (P : w807688.w207321 (w691979 A)) : v504839 u (n • P) = v504839 u P ^ n := _root_.map_pow u P.hom n
theorem w009283 : v504839 u 0 = 1 := _root_.map_one u
theorem w739243 : Function.Bijective (v504839 u) := u.bijective
theorem w984212 (P : w807688.w207321 (w691979 A)) : (v504839 u P).left ≫ pullback.snd A.X.hom (w756521 (algebraMap K v864631)) = 𝟙 _ :=
  (CategoryTheory.Over.w (v504839 u P)).trans w727954
end
variable {u : w207321 A ≃* w703009 (RingHom.id _) (w199037 A)} {u' : w207321 B ≃* w703009 (RingHom.id _) (w199037 B)} (hu : w907039 u) (hu' : w907039 u')
include hu hu'
theorem v207258 (h : w633309 φ) : ∃ f : w199037 A ⟶ w199037 B, ∀ P, v504839 u P ≫ f.hom.hom = v504839 u' (φ P) := by
  obtain ⟨m, h1, h2⟩ := h
  obtain ⟨f, hf⟩ : ∃ f : (w199037 A).X ⟶ (w199037 B).X, f.left ≫ pullback.fst B.X.hom (w756521 (algebraMap K v864631)) = m :=
    ⟨CategoryTheory.Over.homMk (pullback.lift m (pullback.snd _ _) h1) (pullback.lift_snd _ _ _), pullback.lift_fst _ _ _⟩
  subst hf
  have k : ∀ P, v504839 u P ≫ f = v504839 u' (φ P) := fun P => CategoryTheory.Over.OverMorphism.ext (pullback.hom_ext
    ((Category.assoc _ _ _).trans ((h2 P (v504839 u P).left (hu P.hom) (w984212 u P)).symm.trans (hu' (φ P).hom).symm))
    ((CategoryTheory.Over.w (v504839 u P ≫ f)).trans (CategoryTheory.Over.w (v504839 u' (φ P))).symm))
  obtain ⟨f', rfl⟩ := v454453 (CategoryTheory.Over.mk (w756521 (RingHom.id v864631))) f
    (w056253 (inferInstance : LocallyOfFiniteType (𝟙 (Spec (.of v864631)))) (inferInstance : AlgebraicGeometry.IsReduced (Spec (.of v864631))))
    (w056253 (v040221 A).2.1 (v040221 A).2.2) fun P Q => by
      obtain ⟨P, rfl⟩ := (w739243 u).2 P
      obtain ⟨Q, rfl⟩ := (w739243 u).2 Q
      rw [← w846032, k, k, k, _root_.map_add, w846032]
  exact ⟨f', k⟩
theorem v784864 (f : w199037 A ⟶ w199037 B) : ∃ φ : w807688.w207321 (w691979 A) →+ w807688.w207321 (w691979 B), w633309 φ ∧ ∀ P, v504839 u P ≫ f.hom.hom = v504839 u' (φ P) := by
  choose ψ k using fun P => (w739243 u').2 (v504839 u P ≫ f.hom.hom)
  refine ⟨AddMonoidHom.mk' ψ fun P Q => (w739243 u').1 (by rw [w846032, k, k, k, w846032, v387158]),
    ⟨f.hom.hom.left ≫ pullback.fst B.X.hom (w756521 (algebraMap K v864631)), ?_, fun P s s1 s2 => ?_⟩, fun P => (k P).symm⟩
  · have w : f.hom.hom.left ≫ pullback.snd B.X.hom (w756521 (algebraMap K v864631)) =
        pullback.snd A.X.hom (w756521 (algebraMap K v864631)) := CategoryTheory.Over.w f.hom.hom
    exact (Category.assoc _ _ _).trans ((whisker_eq _ pullback.condition).trans ((Category.assoc _ _ _).symm.trans (eq_whisker w _)))
  · obtain rfl : s = (v504839 u P).left := pullback.hom_ext (s1.trans (hu (w807688.w300491.hom (A := w691979 A) P)).symm) (s2.trans (w984212 u P).symm)
    exact (hu' (ψ P).hom).symm.trans ((eq_whisker (congrArg (fun z : w703009 (RingHom.id _) (w199037 B) => z.left) (k P)) _).trans
      (Category.assoc _ _ _))
end w872523.P.w188418

open CategoryTheory MonObj Matrix Multiplicative w872523.P.w188418 in
theorem w872523.P.w745928 (lin : w872523.w013658) : w872523.w611709 := by
  rintro K _ A B e g g' Φ Φ' u u' ⟨F, j, -, t⟩ ⟨F', j', -, t'⟩ hu hu'
  obtain ⟨l1, w079641⟩ := lin K A B e g g' F F'
  have w382937 : ∀ {f : w199037 A ⟶ w199037 B} {φ : w807688.w207321 (w691979 A) →+ w807688.w207321 (w691979 B)} {a}, (∀ P, v504839 u P ≫ f.hom.hom = v504839 u' (φ P)) →
      w178482 F F' φ a → w892880 (Φ.up u) (Φ'.up u') f a := fun {f φ a} h r n p => by
    obtain ⟨m, rfl⟩ := (ZMod.intCast_surjective (n := n)).comp_left p
    have : v930430 (ZMod n) a *ᵥ (fun i => (m i : ZMod n)) = fun i => ((a *ᵥ m) i : ZMod n) := funext fun i => by simp [mulVec, dotProduct]
    show u (Φ.t n (ofAdd fun i => (m i : ZMod n))) ≫ f.hom.hom = u' (Φ'.t n (ofAdd (v930430 (ZMod n) a *ᵥ fun i => (m i : ZMod n))))
    rw [this, t, t', ← tor r]
    exact h _
  refine ⟨fun f => ?_, fun a m => ?_, fun f f' a h h' => ?_, fun f f' => ?_⟩
  · obtain ⟨φ, p, h⟩ := v784864 hu hu' f
    obtain ⟨a, c, r⟩ := w079641 φ p
    refine ⟨a, ⟨by rw [j, j']; exact c, fun s m => by
      rw [Subgroup.mem_bot.1 m, _root_.map_one, _root_.map_one, Matrix.mul_one, Matrix.one_mul]⟩, w382937 h r, fun n i P z => ?_⟩
    obtain ⟨P, rfl⟩ := (w739243 u).2 P
    rw [← w745717, v569334 r i ((w739243 u').1 (((h P).symm.trans z).trans (w009283 u').symm)), w009283]
  · obtain ⟨φ, p, r⟩ := l1 a (by rw [← j, ← j']; exact m.1)
    obtain ⟨f, h⟩ := v207258 hu hu' p
    exact ⟨f, w382937 h r⟩
  · obtain ⟨φ, p, k⟩ := v784864 hu hu' f
    obtain ⟨φ', p', k'⟩ := v784864 hu hu' f'
    have q : ∀ P : w807688.w207321 (w691979 A), IsOfFinAddOrder P → φ P = φ' P := fun P o => by
      obtain ⟨n, n0, z⟩ := o.exists_nsmul_eq_zero
      obtain ⟨x, hx⟩ := ((Φ.w560527 ⟨n, n0⟩).2 P.hom).2 z
      have : u (Φ.t ⟨n, n0⟩ x) ≫ f.hom.hom = u (Φ.t ⟨n, n0⟩ x) ≫ f'.hom.hom := (h ⟨n, n0⟩ x.toAdd).trans (h' ⟨n, n0⟩ x.toAdd).symm
      rw [hx] at this
      exact (w739243 u').1 ((k P).symm.trans (this.trans (k' P)))
    obtain rfl : φ = φ' := w595962.w136485 p p' q
    refine w855606 (w056253 (v040221 A).1.1 (v040221 A).1.2 _ _ fun P => ?_)
    obtain ⟨P, rfl⟩ := (w739243 u).2 P
    exact (k P).trans (k' P).symm
  · obtain ⟨φ, p, k⟩ := v784864 hu hu' f
    obtain ⟨φ', p', k'⟩ := v784864 hu hu' f'
    obtain ⟨f'', h⟩ := v207258 hu hu' (φ := φ + φ') (v790910.w921563.add p p')
    refine ⟨f'', w056253 (v040221 A).1.1 (v040221 A).1.2 _ _ fun P => ?_⟩
    obtain ⟨P, rfl⟩ := (w739243 u).2 P
    rw [MonObj.comp_mul, h, k, k', AddMonoidHom.add_apply, w846032]
