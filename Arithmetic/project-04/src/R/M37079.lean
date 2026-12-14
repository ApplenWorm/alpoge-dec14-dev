import Mathlib
import R.M91027
import R.M93611
import R.M44920
import R.M44529
import R.M88987
import R.M19847
import R.M99152
import R.M27649

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace w947660

namespace w626797

variable {k : Type u} [Field k]

def w355948 (D : w626797.{u} k) : Set ↥D.w678970 :=
  {x : ↥D.w678970 | ∃ J ∈ D.boundary, x ∈ (↑J.support : Set ↥D.w678970)}

theorem w870822 (D : w626797.{u} k) (x : ↥D.w678970) :
    x ∈ D.w355948 ↔ ∃ J ∈ D.boundary, x ∈ (↑J.support : Set ↥D.w678970) :=
  Iff.rfl

end w626797

theorem w325226 {X Y : Scheme.{u}} (f : X ⟶ Y)
    (J : Y.IdealSheafData) (x : ↥X) :
    x ∈ (J.comap f).support ↔ f.base x ∈ J.support := by
  simp only [Scheme.IdealSheafData.support_comap]
  exact Iff.rfl

namespace w626797

variable {k : Type u} [Field k]

theorem w696643 (D : w626797.{u} k) {A : Scheme.{u}} (e : A ≅ D.w678970) :
    (D.v412612 e).w355948 = e.hom.base ⁻¹' D.w355948 := by
  ext x
  constructor
  · rintro ⟨J, w513829, hx⟩
    obtain ⟨K, hK, rfl⟩ := List.mem_map.1 w513829
    exact ⟨K, hK, (w325226 e.hom K x).1 hx⟩
  · rintro ⟨K, hK, hx⟩
    exact ⟨K.comap e.hom, List.mem_map.2 ⟨K, hK, rfl⟩,
      (w325226 e.hom K x).2 hx⟩

end w626797

namespace w519411

variable {k : Type u} [Field k] {X : Scheme.{u}} {p : X ⟶ Spec (CommRingCat.of k)}
  {I : X.IdealSheafData} {m : ℕ} {E : List X.IdealSheafData}

theorem w798409 (s : w519411 p I m E) (i : ℕ) :
    (s.w767405 i).w355948 = s.w134221.w157866 i := by
  ext x
  refine Iff.trans (w626797.w870822 (s.w767405 i) x) ?_
  exact (w570236.w776708 s.w134221 i x).symm

end w519411

structure w474794 {k : Type u} [Field k] (μ : ℕ) (D : w626797.{u} k) : Prop where
  center_nonempty : (↑D.center.support : Set ↥D.w678970).Nonempty
  cert : w515323 D.w678970 D.w011900 D.ideal μ D.w355948 D.center

theorem w627249 {k : Type u} [Field k] (hT : w735904.{u}) (μ : ℕ) :
    w357905 (fun D : w626797.{u} k => w474794 μ D) := by
  intro D A e hD
  refine ⟨?_, ?_⟩
  · obtain ⟨x, hx⟩ := hD.center_nonempty
    refine ⟨e.inv.base x, ?_⟩
    have key : e.hom.base (e.inv.base x) = x := by
      simp
    have hmem : e.hom.base (e.inv.base x) ∈ D.center.support := by
      rw [key]; exact hx
    exact (w325226 e.hom D.center (e.inv.base x)).2 hmem
  · have w632393 := w515323.w619923 hT e hD.cert
    rw [w626797.w696643]
    exact w632393

namespace w519411

variable {k : Type u} [Field k] {X : Scheme.{u}} {p : X ⟶ Spec (CommRingCat.of k)}
  {I : X.IdealSheafData} {m : ℕ} {E : List X.IdealSheafData}

theorem w864846 (s : w519411 p I m E) (μ : ℕ)
    (hs : ∀ i < s.tow389887.length, w474794 μ (s.w767405 i)) :
    (∀ i < s.w134221.length,
        (↑(s.w134221.center i).support : Set ↥(s.w134221.v482225 i)).Nonempty) ∧
      (∀ i < s.w134221.length,
        w515323 (s.w134221.v482225 i) (s.w134221.w468724 i) (s.w134221.ideal i) μ
          (s.w134221.w157866 i) (s.w134221.center i)) := by
  constructor
  · intro i hi
    have hi' : i < s.tow389887.length := by
      rw [← s.w610928]; exact hi
    exact (hs i hi').center_nonempty
  · intro i hi
    have hi' : i < s.tow389887.length := by
      rw [← s.w610928]; exact hi
    have h := (hs i hi').cert
    rw [s.w798409 i] at h
    rw [w093766]
    exact h

end w519411

end w947660

end
