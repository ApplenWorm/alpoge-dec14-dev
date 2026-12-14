import Mathlib
import R.M28118
import R.M86160
import R.M97060
import R.M27649

universe u

open CategoryTheory Opposite AlgebraicGeometry TopologicalSpace

noncomputable section

namespace w947660

variable {X : Scheme.{u}} {k : Type u} [Field k] {p : X ⟶ Spec (CommRingCat.of k)}
  {U : X.Opens} {m : ℕ}

private theorem w325769 (hU : IsAffineOpen U) (x : X) (hx : x ∈ U) :
    Nontrivial Γ(X, U) := by
  rw [← not_subsingleton_iff_nontrivial]
  intro hs
  have := hs
  have h1 : (1 : Γ(X, U)) ∈ (hU.primeIdealOf ⟨x, hx⟩).asIdeal := by
    rw [Subsingleton.elim (1 : Γ(X, U)) 0]
    exact Ideal.zero_mem _
  exact (hU.primeIdealOf ⟨x, hx⟩).isPrime.ne_top ((Ideal.eq_top_iff_one _).mpr h1)

private theorem w646284 (I : X.IdealSheafData)
    (hU : IsAffineOpen U) {x : X} (hx : x ∈ U) (hxI : x ∈ I.support) :
    I.ideal ⟨U, hU⟩ ≤ (hU.primeIdealOf ⟨x, hx⟩).asIdeal := by
  have h1 := (Scheme.IdealSheafData.mem_support_iff_of_mem (I := I) (U := ⟨U, hU⟩) hx).mp hxI
  rw [Scheme.mem_zeroLocus_iff] at h1
  intro f hf
  rw [← w684228 hU x hx f, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
  intro hu
  exact h1 f hf ((X.mem_basicOpen f x hx).mpr hu)

private theorem w927926 (hU : IsAffineOpen U) (c : w624375 p U m)
    (x : X) (hx : x ∈ U) : Function.Injective c.v724479 := by
  let inst : Algebra (MvPolynomial (ULift.{u} (Fin m)) k) Γ(X, U) := c.algebra
  have : Algebra.Etale (MvPolynomial (ULift.{u} (Fin m)) k) Γ(X, U) := c.w295334 hU
  have : Nontrivial Γ(X, U) := w325769 hU x hx
  have : Module.Flat (MvPolynomial (ULift.{u} (Fin m)) k) Γ(X, U) := inferInstance
  have := Module.Flat.isTorsionFree (R := MvPolynomial (ULift.{u} (Fin m)) k) (M := Γ(X, U))
  have w076145 : Function.Injective
      (algebraMap (MvPolynomial (ULift.{u} (Fin m)) k) Γ(X, U)) :=
    FaithfulSMul.algebraMap_injective _ _
  have hinj : Function.Injective ⇑c.w501774 := w076145
  intro a b hab
  have h1 : (MvPolynomial.X (ULift.up a) : MvPolynomial (ULift.{u} (Fin m)) k)
      = MvPolynomial.X (ULift.up b) := by
    apply hinj
    rw [w624375.w162317, w624375.w162317, hab]
  have h2 : (ULift.up a : ULift.{u} (Fin m)) = ULift.up b := MvPolynomial.X_injective h1
  exact congrArg ULift.down h2

theorem w772087 (hU : IsAffineOpen U) (c : w624375 p U m)
    (x : X) (hx : x ∈ U) (J : Finset (Fin m))
    (w513829 : ∀ j ∈ J, c.v724479 j ∈ (hU.primeIdealOf ⟨x, hx⟩).asIdeal) :
    (J.card : WithBot ℕ∞) ≤ ringKrullDim (X.presheaf.stalk x) := by
  classical
  obtain ⟨d, f, -, hf2, -, hd⟩ :=
    w514320 hU c x hx J
      (fun j hj => (w684228 hU x hx (c.v724479 j)).mpr (w513829 j hj))
  rw [← hd]
  rcases Finset.eq_empty_or_nonempty J with rfl | w173942
  · simp only [Finset.card_empty]
    exact_mod_cast Nat.zero_le d
  · obtain ⟨j₀, w095346⟩ := w173942
    obtain ⟨i₀, -⟩ := hf2 j₀ w095346
    have hch : ∀ j : Fin m, ∃ i : Fin d, j ∈ J → f i = c.v724479 j := by
      intro j
      by_cases hj : j ∈ J
      · obtain ⟨i, hi⟩ := hf2 j hj
        exact ⟨i, fun _ => hi⟩
      · exact ⟨i₀, fun h => absurd h hj⟩
    choose g hg using hch
    have w428092 : ∀ a ∈ J, g a ∈ (Finset.univ : Finset (Fin d)) := fun a _ => Finset.mem_univ _
    have w773430 : Set.InjOn g (J : Set (Fin m)) := by
      intro a ha b hb hab
      have h1 : c.v724479 a = c.v724479 b := by
        rw [← hg a (Finset.mem_coe.mp ha), ← hg b (Finset.mem_coe.mp hb), hab]
      exact w927926 hU c x hx h1
    have hcard : J.card ≤ (Finset.univ : Finset (Fin d)).card :=
      Finset.card_le_card_of_injOn g w428092 w773430
    rw [Finset.card_univ, Fintype.card_fin] at hcard
    exact_mod_cast hcard

theorem w972144 (hU : IsAffineOpen U)
    (c : w624375 p U m) (x : X) (hx : x ∈ U) (J : Finset (Fin m))
    (w513829 : ∀ j ∈ J, X.presheaf.germ U x hx (c.v724479 j) ∈
      IsLocalRing.maximalIdeal (X.presheaf.stalk x)) :
    (J.card : WithBot ℕ∞) ≤ ringKrullDim (X.presheaf.stalk x) :=
  w772087 hU c x hx J
    (fun j hj => (w684228 hU x hx (c.v724479 j)).mp (w513829 j hj))

theorem w996027
    (hU : IsAffineOpen U) (c : w624375 p U m)
    (j : Fin m) (D : X.IdealSheafData) (hD : w360251 D U = c.w230504 {j})
    (x : X) (hx : x ∈ U) (hxD : x ∈ D.support) :
    c.v724479 j ∈ (hU.primeIdealOf ⟨x, hx⟩).asIdeal := by
  have h1 : D.ideal ⟨U, hU⟩ = Ideal.span (c.v724479 '' ((({j} : Finset (Fin m))) : Set (Fin m))) :=
    w624375.w301477 c hU D {j} hD
  have h2 : D.ideal ⟨U, hU⟩ ≤ (hU.primeIdealOf ⟨x, hx⟩).asIdeal :=
    w646284 D hU hx hxD
  refine h2 ?_
  rw [h1]
  exact Ideal.subset_span ⟨j, by simp, rfl⟩

end w947660
