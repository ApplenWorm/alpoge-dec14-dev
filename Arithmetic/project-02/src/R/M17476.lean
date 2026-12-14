import Mathlib
import R.M43716
import R.M66304
import R.M40628
import R.M91027
import R.M54386
import R.M11996
import R.M00782
import R.M88987
import R.M99152
import R.M27649

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace w947660

theorem w066406 {X' X : Scheme.{u}} (f : X' ⟶ X) (Z : X.IdealSheafData) :
    w138317 f Z ⊤ = ⊤ := by
  have h := w828430 f Z (⊤ : X.IdealSheafData)
  have h2 : (⊤ : X'.IdealSheafData) ≤ w138317 f Z ⊤ := by
    refine le_trans ?_ h
    simp
  exact top_le_iff.mp h2

theorem w389887.w141107 {X : Scheme.{u}} (d : w389887 X) (i : ℕ) :
    d.v412612 i ⊤ = ⊤ := by
  induction i with
  | zero =>
      rw [w389887.w173812]
      simp
  | succ i ih =>
      rw [w389887.w487520, ih, w066406]

structure w389887.w168110 {X : Scheme.{u}} (s₁ s₂ : w389887 X) where
  iso : ∀ i : ℕ, i ≤ s₁.length → (s₁.obj i ≅ s₂.obj i)
  length_eq : s₁.length = s₂.length
  w899989 : (iso 0 (Nat.zero_le _)).hom ≫ s₂.isoZero.hom = s₁.isoZero.hom
  w437594 : ∀ (i : ℕ) (hi : i < s₁.length),
    (iso (i + 1) hi).hom ≫ s₂.map i = s₁.map i ≫ (iso i hi.le).hom
  w038409 : ∀ (i : ℕ) (hi : i < s₁.length),
    (s₂.center i).comap (iso i hi.le).hom = s₁.center i

def w389887.w168110.v836489 {X : Scheme.{u}} {s₁ s₂ : w389887 X} (e : s₁.w168110 s₂) :
    s₁.obj s₁.length ≅ s₂.obj s₂.length :=
  e.iso s₁.length le_rfl ≪≫ eqToIso (congrArg s₂.obj e.length_eq)

private theorem w172461 {X : Scheme.{u}} (s : w389887 X) (i : ℕ) :
    (s.center i).comap (Iso.refl (s.obj i)).hom = s.center i := by
  rw [Iso.refl_hom]
  exact AlgebraicGeometry.Scheme.IdealSheafData.comap_id _

def w389887.w684990 {X : Scheme.{u}} (s : w389887 X) : s.w168110 s where
  iso := fun i _ => Iso.refl (s.obj i)
  length_eq := rfl
  w899989 := by rw [Iso.refl_hom, Category.id_comp]
  w437594 := fun i _ => by
    rw [Iso.refl_hom, Iso.refl_hom, Category.id_comp, Category.comp_id]
  w038409 := fun i _ => w172461 s i

structure w389887.w088335 {Y₁ Y₂ : Scheme.{u}} (φ : Y₁ ≅ Y₂)
    (t₁ : w389887 Y₁) (t₂ : w389887 Y₂) where
  iso : ∀ i : ℕ, i ≤ t₁.length → (t₁.obj i ≅ t₂.obj i)
  length_eq : t₁.length = t₂.length
  w899989 : (iso 0 (Nat.zero_le _)).hom ≫ t₂.isoZero.hom = t₁.isoZero.hom ≫ φ.hom
  w437594 : ∀ (i : ℕ) (hi : i < t₁.length),
    (iso (i + 1) hi).hom ≫ t₂.map i = t₁.map i ≫ (iso i hi.le).hom
  w038409 : ∀ (i : ℕ) (hi : i < t₁.length),
    (t₂.center i).comap (iso i hi.le).hom = t₁.center i

def w389887.w168110.w603220 {X : Scheme.{u}} {s₁ s₂ : w389887 X}
    (e : s₁.w168110 s₂) : w389887.w088335 (Iso.refl X) s₁ s₂ where
  iso := e.iso
  length_eq := e.length_eq
  w899989 := by
    rw [Iso.refl_hom, Category.comp_id]
    exact e.w899989
  w437594 := e.w437594
  w038409 := e.w038409

private theorem w949021 {X : Scheme.{u}} :
    w933046.w063304 ([] : List X.IdealSheafData) = [] := rfl

private theorem w756594 {X : Scheme.{u}} (L : List X.IdealSheafData) :
    w933046.w063304 ((⊤ : X.IdealSheafData) :: L)
      = w933046.w063304 L := by
  simp [w933046.w063304]

private theorem w217242 {X : Scheme.{u}} {D : X.IdealSheafData} (h : D ≠ ⊤)
    (L : List X.IdealSheafData) :
    w933046.w063304 (D :: L) = D :: w933046.w063304 L := by
  simp [w933046.w063304, h]

private theorem w827368 {X : Scheme.{u}} {D : X.IdealSheafData} (h : D ≠ ⊤) :
    w933046.w063304 [D] = [D] := by
  rw [w217242 h, w949021]

theorem w933046.w763712 {X : Scheme.{u}}
    (E₁ E₂ : List X.IdealSheafData) (j₁ j₂ : ℕ)
    (hj₁ : j₁ < E₁.length) (hj₂ : j₂ < E₂.length)
    (h₁ : E₁[j₁]'hj₁ ≠ ⊤) (h₂ : E₂[j₂]'hj₂ ≠ ⊤)
    (h : w933046.w189128 (E₁.take (j₁ + 1)) (E₂.take (j₂ + 1))) :
    w933046.w189128 (E₁.take j₁) (E₂.take j₂) ∧ E₁[j₁]'hj₁ = E₂[j₂]'hj₂ := by
  rw [w933046.w384787] at h
  have ht₁ : E₁.take (j₁ + 1) = E₁.take j₁ ++ [E₁[j₁]'hj₁] := by
    rw [List.take_add_one, List.getElem?_eq_getElem hj₁]
    simp
  have ht₂ : E₂.take (j₂ + 1) = E₂.take j₂ ++ [E₂[j₂]'hj₂] := by
    rw [List.take_add_one, List.getElem?_eq_getElem hj₂]
    simp
  rw [ht₁, ht₂, w933046.w790297, w933046.w790297,
    w827368 h₁, w827368 h₂] at h
  obtain ⟨hA, hB⟩ := List.append_inj' h rfl
  refine ⟨?_, ?_⟩
  · rw [w933046.w384787]
    exact hA
  · simpa using hB

theorem w933046.w945544 {X : Scheme.{u}}
    (E : List X.IdealSheafData) (j : ℕ) (hj : j < E.length) (h : E[j]'hj ≠ ⊤) :
    ¬ w933046.w189128 ([] : List X.IdealSheafData) (E.take (j + 1)) := by
  intro w214820
  rw [w933046.w384787] at w214820
  have ht : E.take (j + 1) = E.take j ++ [E[j]'hj] := by
    rw [List.take_add_one, List.getElem?_eq_getElem hj]
    simp
  rw [ht, w933046.w790297, w827368 h,
    w949021] at w214820
  have hlen := congrArg List.length w214820
  simp [List.length_append] at hlen

end w947660

end
