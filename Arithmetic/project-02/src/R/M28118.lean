import Mathlib
import R.M36248
import R.M14291
import R.M86160
import R.M97060
import R.M27649

universe u

open CategoryTheory Opposite AlgebraicGeometry TopologicalSpace

noncomputable section

namespace w947660

theorem w684228 {X : Scheme.{u}} {U : X.Opens} (hU : IsAffineOpen U)
    (x : X) (hx : x ∈ U) (s : Γ(X, U)) :
    X.presheaf.germ U x hx s ∈ IsLocalRing.maximalIdeal (X.presheaf.stalk x) ↔
      s ∈ (hU.primeIdealOf ⟨x, hx⟩).asIdeal := by
  let w423571 : Algebra Γ(X, U) (X.presheaf.stalk x) :=
    (X.presheaf.germ U x hx).hom.toAlgebra
  have w462399 : IsLocalization.AtPrime (X.presheaf.stalk x)
      (hU.primeIdealOf ⟨x, hx⟩).asIdeal := hU.isLocalization_stalk ⟨x, hx⟩
  have h := IsLocalization.AtPrime.to_map_mem_maximal_iff (X.presheaf.stalk x)
    (hU.primeIdealOf ⟨x, hx⟩).asIdeal s
  exact h

variable {X : Scheme.{u}} {k : Type u} [Field k] {p : X ⟶ Spec (CommRingCat.of k)}
  {U : X.Opens} {m : ℕ}

theorem w514320 (hU : IsAffineOpen U)
    (c : w624375 p U m) (x : X) (hx : x ∈ U) (J₀ : Finset (Fin m))
    (hJ₀ : ∀ j ∈ J₀, X.presheaf.germ U x hx (c.v724479 j) ∈
      IsLocalRing.maximalIdeal (X.presheaf.stalk x)) :
    ∃ (d : ℕ) (f : Fin d → Γ(X, U)),
      (∀ i, X.presheaf.germ U x hx (f i) ∈
          IsLocalRing.maximalIdeal (X.presheaf.stalk x)) ∧
      (∀ j ∈ J₀, ∃ i, f i = c.v724479 j) ∧
      Ideal.span (Set.range fun i => X.presheaf.germ U x hx (f i)) =
          IsLocalRing.maximalIdeal (X.presheaf.stalk x) ∧
      (d : WithBot ℕ∞) = ringKrullDim (X.presheaf.stalk x) := by
  let w595158 : Algebra (w543347 k m) Γ(X, U) := c.algebra
  have w339112 : Algebra.Etale (w543347 k m) Γ(X, U) := c.w295334 hU
  let w423571 : Algebra Γ(X, U) (X.presheaf.stalk x) :=
    (X.presheaf.germ U x hx).hom.toAlgebra
  have w462399 : IsLocalization.AtPrime (X.presheaf.stalk x)
      (hU.primeIdealOf ⟨x, hx⟩).asIdeal := hU.isLocalization_stalk ⟨x, hx⟩
  have halg : ∀ t : Γ(X, U),
      algebraMap Γ(X, U) (X.presheaf.stalk x) t = X.presheaf.germ U x hx t := fun _ => rfl
  have w721131 : ∀ j : Fin m, w721974 k m Γ(X, U) j = c.v724479 j := by
    intro j
    show c.w501774 (MvPolynomial.X (ULift.up j : ULift.{u} (Fin m))) = c.v724479 j
    exact c.w162317 j
  have hq : ∀ j ∈ J₀, w721974 k m Γ(X, U) j ∈ (hU.primeIdealOf ⟨x, hx⟩).asIdeal := by
    intro j hj
    rw [w721131 j]
    exact (w684228 hU x hx (c.v724479 j)).mp (hJ₀ j hj)
  obtain ⟨d, f, hf1, hf2, w698407, w998493⟩ :=
    w812600 k m Γ(X, U)
      (hU.primeIdealOf ⟨x, hx⟩).asIdeal (X.presheaf.stalk x) J₀ hq
  refine ⟨d, f, ?_, ?_, ?_, w998493⟩
  · intro i
    exact (w684228 hU x hx (f i)).mpr (hf1 i)
  · intro j hj
    obtain ⟨i, hi⟩ := hf2 j hj
    exact ⟨i, by rw [hi, w721131 j]⟩
  · simpa only [halg] using w698407

theorem w086651 (hU : IsAffineOpen U)
    (c : w624375 p U m) (x : X) (hx : x ∈ U) (J₀ : Finset (Fin m))
    (hJ₀ : ∀ j ∈ J₀, c.v724479 j ∈ (hU.primeIdealOf ⟨x, hx⟩).asIdeal) :
    ∃ (n : ℕ) (f : Fin n → Γ(X, U)),
      (∀ j ∈ J₀, ∃ i, f i = c.v724479 j) ∧
      w013894 (X.presheaf.stalk x) n
        (fun i => X.presheaf.germ U x hx (f i)) := by
  obtain ⟨d, f, -, h2, h3, h4⟩ :=
    w514320 hU c x hx J₀
      (fun j hj => (w684228 hU x hx (c.v724479 j)).mpr (hJ₀ j hj))
  exact ⟨d, f, h2, h3, h4⟩

theorem w291438
    (hU : IsAffineOpen U) (c : w624375 p U m) (x : X) (hx : x ∈ U) (J₀ : Finset (Fin m))
    (hJ₀ : ∀ j ∈ J₀, X.presheaf.germ U x hx (c.v724479 j) ∈
      IsLocalRing.maximalIdeal (X.presheaf.stalk x)) :
    ∃ (n : ℕ) (f : Fin n → Γ(X, U)),
      (∀ j ∈ J₀, ∃ i, f i = c.v724479 j) ∧
      w013894 (X.presheaf.stalk x) n
        (fun i => X.presheaf.germ U x hx (f i)) :=
  w086651 hU c x hx J₀
    (fun j hj => (w684228 hU x hx (c.v724479 j)).mp (hJ₀ j hj))

theorem w816783 (hU : IsAffineOpen U)
    (c : w624375 p U m) (x : X) (hx : x ∈ U) :
    ∃ (n : ℕ) (f : Fin n → Γ(X, U)),
      w013894 (X.presheaf.stalk x) n
        (fun i => X.presheaf.germ U x hx (f i)) := by
  obtain ⟨n, f, -, hf⟩ :=
    w086651 hU c x hx ∅ (by simp)
  exact ⟨n, f, hf⟩

end w947660
