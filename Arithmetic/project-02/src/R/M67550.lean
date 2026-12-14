import Mathlib
import R.M25534
import R.M08729
import R.M24582
import R.M75494
import R.M34720
import R.M27649

universe u

open CategoryTheory AlgebraicGeometry TopologicalSpace

noncomputable section

namespace w947660

def w766867 (k : Type u) [Field k] (M n : ℕ) :
    MvPolynomial (ULift.{u} (Fin M)) k →+* MvPolynomial (ULift.{u} (Fin M ⊕ Fin n)) k :=
  (MvPolynomial.rename
      (fun a : ULift.{u} (Fin M) =>
        (ULift.up (Sum.inl a.down) : ULift.{u} (Fin M ⊕ Fin n)))).toRingHom

theorem w212488 (k : Type u) [Field k] (M n : ℕ) (c : k) :
    w766867 k M n (MvPolynomial.C c) = MvPolynomial.C c := by
  simp [w766867]

theorem w667984 (k : Type u) [Field k] (M n : ℕ) (a : Fin M) :
    w766867 k M n (MvPolynomial.X (ULift.up a)) =
      MvPolynomial.X (ULift.up (Sum.inl a) : ULift.{u} (Fin M ⊕ Fin n)) := by
  simp [w766867]

private theorem w510107 (k : Type u) [Field k] (M n : ℕ) (i : Fin n) (a : Fin M) :
    MvPolynomial.pderiv (ULift.up (Sum.inr i) : ULift.{u} (Fin M ⊕ Fin n))
        (MvPolynomial.X (ULift.up (Sum.inl a) : ULift.{u} (Fin M ⊕ Fin n)) :
          MvPolynomial (ULift.{u} (Fin M ⊕ Fin n)) k) = 0 := by
  classical
  simp [MvPolynomial.pderiv_X]

theorem w731561 (k : Type u) [Field k] (M n : ℕ) (i : Fin n)
    (p : MvPolynomial (ULift.{u} (Fin M)) k) :
    MvPolynomial.pderiv (ULift.up (Sum.inr i) : ULift.{u} (Fin M ⊕ Fin n))
        (w766867 k M n p) = 0 := by
  classical
  induction p using MvPolynomial.induction_on
  · rename_i c
    simp [w212488]
  · rename_i q r hq hr
    simp [hq, hr]
  · rename_i q a hq
    obtain ⟨a⟩ := a
    rw [map_mul, w667984, MvPolynomial.pderiv_mul, hq, w510107]
    simp

private theorem w983061 (k : Type u) [Field k] (M n : ℕ)
    (y : Γ(Spec (CommRingCat.of k), ⊤)) :
    (w211490 k M n).appTop ((w643991 k (ULift.{u} (Fin M))).appTop y) =
      (w643991 k (ULift.{u} (Fin M ⊕ Fin n))).appTop y := by
  have h2 : ((w211490 k M n) ≫ w643991 k (ULift.{u} (Fin M))).appTop y
      = (w643991 k (ULift.{u} (Fin M ⊕ Fin n))).appTop y := by
    rw [w999847]
  exact h2

private theorem w804797 (k : Type u) [Field k] (M n : ℕ) (c : k) :
    (w211490 k M n).appTop (w748374 k (ULift.{u} (Fin M)) (MvPolynomial.C c)) =
      w748374 k (ULift.{u} (Fin M ⊕ Fin n)) (MvPolynomial.C c) := by
  rw [w233188, w233188, w983061]

private theorem w016706 (k : Type u) [Field k] (M n : ℕ)
    (a : ULift.{u} (Fin M)) :
    (w211490 k M n).appTop (w748374 k (ULift.{u} (Fin M)) (MvPolynomial.X a)) =
      w748374 k (ULift.{u} (Fin M ⊕ Fin n))
        (MvPolynomial.X (ULift.up (Sum.inl a.down) : ULift.{u} (Fin M ⊕ Fin n))) := by
  obtain ⟨a⟩ := a
  simp

theorem w010966 (k : Type u) [Field k] (M n : ℕ)
    (p : MvPolynomial (ULift.{u} (Fin M)) k) :
    (w748374 k (ULift.{u} (Fin M ⊕ Fin n))).symm
        ((w211490 k M n).appTop (w748374 k (ULift.{u} (Fin M)) p)) =
      w766867 k M n p := by
  have key :
      ((w748374 k (ULift.{u} (Fin M ⊕ Fin n))).symm.toRingHom).comp
          ((((w211490 k M n).appTop).hom).comp
            ((w748374 k (ULift.{u} (Fin M))).toRingHom))
        = w766867 k M n := by
    apply MvPolynomial.ringHom_ext
    · intro c
      show (w748374 k (ULift.{u} (Fin M ⊕ Fin n))).symm
          ((w211490 k M n).appTop
            (w748374 k (ULift.{u} (Fin M)) (MvPolynomial.C c)))
          = w766867 k M n (MvPolynomial.C c)
      rw [w804797, RingEquiv.symm_apply_apply, w212488]
    · intro a
      show (w748374 k (ULift.{u} (Fin M ⊕ Fin n))).symm
          ((w211490 k M n).appTop
            (w748374 k (ULift.{u} (Fin M)) (MvPolynomial.X a)))
          = w766867 k M n (MvPolynomial.X a)
      rw [w016706, RingEquiv.symm_apply_apply]
      simp [w766867]
  exact RingHom.congr_fun key p

theorem w818364 (k : Type u) [Field k] (M n : ℕ) :
    ((w748374 k (ULift.{u} (Fin M ⊕ Fin n))).symm.toRingHom).comp (w185053 k M n) =
      MvPolynomial.eval₂Hom
        ((w766867 k M n).comp ((w748374 k (ULift.{u} (Fin M))).symm.toRingHom))
        (fun i : Fin n =>
          MvPolynomial.X (ULift.up (Sum.inr i) : ULift.{u} (Fin M ⊕ Fin n))) := by
  apply MvPolynomial.ringHom_ext
  · intro t
    have h := w010966 k M n
      ((w748374 k (ULift.{u} (Fin M))).symm t)
    simp only [RingEquiv.apply_symm_apply] at h
    simpa using h
  · intro i
    simp

theorem w252412 (k : Type u) [Field k] (M n : ℕ)
    (p : MvPolynomial (Fin n) Γ(w776099 k (ULift.{u} (Fin M)), ⊤)) :
    (w748374 k (ULift.{u} (Fin M ⊕ Fin n))).symm (w185053 k M n p) =
      MvPolynomial.eval₂
        ((w766867 k M n).comp ((w748374 k (ULift.{u} (Fin M))).symm.toRingHom))
        (fun i : Fin n =>
          MvPolynomial.X (ULift.up (Sum.inr i) : ULift.{u} (Fin M ⊕ Fin n))) p :=
  RingHom.congr_fun (w818364 k M n) p

private theorem w839915 (k : Type u) [Field k] (M n : ℕ)
    (f : Γ(w776099 k (ULift.{u} (Fin M)), ⊤) →+*
      MvPolynomial (ULift.{u} (Fin M ⊕ Fin n)) k) (i : Fin n)
    (hf : ∀ t, MvPolynomial.pderiv (ULift.up (Sum.inr i) : ULift.{u} (Fin M ⊕ Fin n)) (f t) = 0)
    (p : MvPolynomial (Fin n) Γ(w776099 k (ULift.{u} (Fin M)), ⊤)) :
    MvPolynomial.pderiv (ULift.up (Sum.inr i) : ULift.{u} (Fin M ⊕ Fin n))
        (MvPolynomial.eval₂ f
          (fun j : Fin n =>
            MvPolynomial.X (ULift.up (Sum.inr j) : ULift.{u} (Fin M ⊕ Fin n))) p) =
      MvPolynomial.eval₂ f
        (fun j : Fin n =>
          MvPolynomial.X (ULift.up (Sum.inr j) : ULift.{u} (Fin M ⊕ Fin n)))
        (MvPolynomial.pderiv i p) := by
  classical
  induction p using MvPolynomial.induction_on
  · rename_i t
    rw [MvPolynomial.eval₂_C, MvPolynomial.pderiv_C, MvPolynomial.eval₂_zero]
    exact hf t
  · rename_i q r hq hr
    simp [MvPolynomial.eval₂_add, hq, hr]
  · rename_i q j hq
    have hX : MvPolynomial.pderiv (ULift.up (Sum.inr i) : ULift.{u} (Fin M ⊕ Fin n))
        (MvPolynomial.X (ULift.up (Sum.inr j) : ULift.{u} (Fin M ⊕ Fin n)) :
          MvPolynomial (ULift.{u} (Fin M ⊕ Fin n)) k) =
        MvPolynomial.eval₂ f
          (fun l : Fin n =>
            MvPolynomial.X (ULift.up (Sum.inr l) : ULift.{u} (Fin M ⊕ Fin n)))
          (MvPolynomial.pderiv i (MvPolynomial.X j)) := by
      by_cases h : i = j
      · subst h
        simp
      · simp [MvPolynomial.pderiv_X, h]
    simp only [MvPolynomial.eval₂_mul, MvPolynomial.eval₂_X, MvPolynomial.pderiv_mul,
      MvPolynomial.eval₂_add, hq, hX]

theorem w854816 (k : Type u) [Field k] (M n : ℕ) (i : Fin n)
    (p : MvPolynomial (Fin n) Γ(w776099 k (ULift.{u} (Fin M)), ⊤)) :
    MvPolynomial.pderiv (ULift.up (Sum.inr i) : ULift.{u} (Fin M ⊕ Fin n))
        ((w748374 k (ULift.{u} (Fin M ⊕ Fin n))).symm (w185053 k M n p)) =
      (w748374 k (ULift.{u} (Fin M ⊕ Fin n))).symm
        (w185053 k M n (MvPolynomial.pderiv i p)) := by
  rw [w252412, w252412]
  refine w839915 k M n
    ((w766867 k M n).comp ((w748374 k (ULift.{u} (Fin M))).symm.toRingHom)) i ?_ p
  intro t
  rw [RingHom.comp_apply]
  exact w731561 k M n i _

end w947660

end
