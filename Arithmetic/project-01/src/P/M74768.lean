import P.M98976
import P.M89297
import P.M66894
import P.M64859
import P.M38224
import P.M78347
import P.M94554
import P.M57733
import P.M23563
import P.M92338

namespace w123946

open CategoryTheory AlgebraicGeometry Limits MvPolynomial w217432 v790910 MonoidalCategory CartesianMonoidalCategory
section
variable {k Ω G ι : Type} [Field k] [Field Ω] {e : k →+* Ω} [AddCommGroup G] {x : G → ι → Ω}
  {X : Over (Spec (.of k))} {c : v209447 X ι} {θ : (spec e ⟶ X) ≃ G} (h₁ : ∀ P, c.w588642 P.left (x (θ P)))
include h₁

end

section
variable {k : w870640} {G ι : Type} [AddCommGroup G] {x : G → ι → w340002} {X : Over (Spec (.of k))}
  {c : v209447 X ι} {θ : (spec (algebraMap k w340002) ⟶ X) ≃ G} (h₁ : ∀ P, c.w588642 P.left (x (θ P)))
include h₁

theorem w969876 (h0 : x 0 ≠ 0)
    (w942729 : ∀ g : v419327 k, ∃ u : w340002, u ≠ 0 ∧ (fun i => g.1 (x 0 i)) = u • x 0) :
    ∃ z : 𝟙_ (Over (Spec (.of k))) ⟶ X, θ (toUnit _ ≫ z) = 0 := by
  obtain ⟨j, hj⟩ := Function.ne_iff.1 h0
  have m : ∀ i, x 0 i / x 0 j ∈ k := fun i => by
    have := w171972.w196243 ℚ
    rw [← InfiniteGalois.fixedField_fixingSubgroup k, IntermediateField.mem_fixedField_iff]
    intro γ hγ
    obtain ⟨u, u0, hu⟩ := w942729 ⟨γ.toRingEquiv, (IntermediateField.mem_fixingSubgroup_iff _ _).1 hγ⟩
    rw [map_div₀]
    exact (congrArg₂ (· / ·) (congrFun hu i) (congrFun hu j)).trans (mul_div_mul_left _ _ u0)
  have a := h₁ (θ.symm 0)
  rw [Equiv.apply_symm_apply] at a
  obtain ⟨Q, -, hQ⟩ := v209447.w588642.v478784 c (RingHom.id k) (algebraMap k w340002) (P := θ.symm 0)
    (x := fun i => ⟨_, m i⟩) (a.smul.2 ⟨(Units.mk0 _ hj)⁻¹, funext fun i => by
      simp [div_eq_inv_mul, Units.smul_def]⟩)
  have w : Q.left ≫ X.hom = 𝟙 _ := (Over.w Q).trans (Spec.map_id _)
  refine ⟨Over.homMk Q.left w, ?_⟩
  rw [show toUnit _ ≫ Over.homMk Q.left w = θ.symm 0 from Over.OverMorphism.ext hQ,
    Equiv.apply_symm_apply]

end

theorem v973323.v960740 {k : w870640} {G ι : Type} [Finite ι] [AddCommGroup G] [DistribMulAction (v419327 k) G]
    {x : G → ι → w340002} (h : v973323 k x)
    (law : v602443 (RingHom.id w340002) (fun (a : G × G) (j : Fin 2) => x (![a.1, a.2] j))
      fun a => x (a.1 - a.2)) : ∃ (A : w589644 k) (c : v209447 A.X ι) (θ : w207321 A ≃+ G),
      (∀ (g : v419327 k) P, θ (g • P) = g • θ P) ∧ (∀ P, c.w588642 P.v207258 (x (θ P))) ∧
      ∀ (R : Type) [CommRing R] (e : k →+* R) (y : ι → R),
        (∃ j, IsUnit (y j)) → ((∃ P : w300491 A e, c.w588642 P.v207258 y) ↔ ∀ (p : MvPolynomial ι k) d,
          p.IsHomogeneous d → (∀ a, eval₂ (algebraMap k w340002) (x a) p = 0) → eval₂ e y p = 0) := by
  obtain ⟨X, _, _, c, θ, h₁, h₂⟩ := h.w690042
  have key : ∀ (P : spec (algebraMap k w340002) ⟶ X) a, c.w588642 P.left (x a) → θ P = a := fun P a ha => by
    obtain ⟨u, hu⟩ := ha.smul.1 (h₁ P)
    exact h.inj _ _ u hu
  have w942729 : ∀ (g : v419327 k) a, ∃ u : w340002, u ≠ 0 ∧ (fun i => g.1 (x a i)) = u • x (g • a) :=
    fun g a => (h.smul g a).imp fun u hu => ⟨fun z => h.ne a (funext fun i => by
      simpa [z] using congrFun hu i), hu⟩
  have : IsIntegral X.left := GeometricallyIntegral.isIntegral_of_subsingleton X.hom
  obtain ⟨_, _⟩ := w028008 X X
  obtain ⟨_, _⟩ := w028008 (X ⊗ X) X
  have w544947 : ∀ (T : Over (Spec (.of k))) [LocallyOfFiniteType T.hom],
      w329431 ((·.left) '' (Set.univ : Set (spec (algebraMap k w340002) ⟶ T))) := fun T _ => by
    rw [Set.image_univ]
    exact v896483 _ T
  have w997294 := law.v478784 k fun g a => ⟨(g⁻¹ • a.1, g⁻¹ • a.2), fun j => by
    fin_cases j
    · simpa using w942729 g (g⁻¹ • a.1)
    · simpa using w942729 g (g⁻¹ • a.2), by
    simpa [← smul_sub] using h.smul g (g⁻¹ • (a.1 - a.2))⟩
  obtain ⟨s, hs⟩ := v134199 c (w544947 (X ⊗ X))
    (fun P => θ.symm (θ (P.1 ≫ fst X X) - θ (P.1 ≫ snd X X))) fun P =>
      (w791496 h₁ ![fst X X, snd X X] w997294 P.1).imp fun _ a => a.imp fun _ b => ⟨b.1, fun Q => b.2 Q.1⟩
  obtain ⟨z, hz⟩ := w969876 h₁ (h.ne 0) fun g => by simpa using w942729 g 0
  obtain ⟨grp, hg⟩ := w983646 θ s z (fun P Q => by
      rw [hs ⟨lift P Q, trivial⟩, Equiv.apply_symm_apply, lift_fst, lift_snd]) hz
    (fun f g e => v849161 (w544947 X) fun P _ => e P) fun f g e => v849161 (w544947 _) fun P _ => e P
  refine ⟨⟨X, grp, inferInstance, inferInstance⟩, c, ⟨θ, hg⟩, fun g P => key _ _ ?_, h₁, h₂⟩
  obtain ⟨u, u0, hu⟩ := w942729 g (θ P)
  refine ((h₁ P).map c (g.1 : w340002 →+* w340002)).smul.2 ⟨(Units.mk0 u u0)⁻¹, ?_⟩
  exact (eq_inv_smul_iff.2 hu.symm)

end w123946
