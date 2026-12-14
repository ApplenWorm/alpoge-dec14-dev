import Mathlib
import R.M94334
import R.M25534
import R.M61719
import R.M66304
import R.M18840
import R.M88987
import R.M27649

universe u

open CategoryTheory AlgebraicGeometry TopologicalSpace

noncomputable section

namespace w947660

def w662383 : Prop :=
  ∀ (X X' : Scheme.{u}) [AlgebraicGeometry.IsNoetherian X] (π : X' ⟶ X)
    (Z : X.IdealSheafData), w718279 π Z → AlgebraicGeometry.IsNoetherian X'

structure w977414 {S : Scheme.{u}} (s : w389887 S) (n : ℕ) : Type (u + 1) where
  w678970 : Scheme.{u}
  emb : s.obj n ⟶ w678970
  w656519 : AlgebraicGeometry.IsClosedImmersion emb
  w774107 : n ≤ s.length → AlgebraicGeometry.IsNoetherian w678970

private theorem w857626 {S X : Scheme.{u}} (ι : S ⟶ X)
    [AlgebraicGeometry.IsClosedImmersion ι] (s : w389887 S) :
    AlgebraicGeometry.IsClosedImmersion (s.isoZero.hom ≫ ι) := by
  have : AlgebraicGeometry.IsClosedImmersion s.isoZero.hom := inferInstance
  infer_instance

private theorem w980337 (hno : w662383.{u})
    {A : Scheme.{u}} (hA : AlgebraicGeometry.IsNoetherian A) (Z : A.IdealSheafData) :
    AlgebraicGeometry.IsNoetherian (w686946 Z) := by
  have := hA
  exact hno A (w686946 Z) (w686946.proj Z) Z (w686946.w200027 Z)

private theorem w351367 {S' A : Scheme.{u}} (σ : S' ⟶ A)
    [AlgebraicGeometry.IsClosedImmersion σ] (J : S'.IdealSheafData) :
    (w896909 σ J).comap σ = J := by
  have h : w896909 σ J = J.map σ := rfl
  rw [h]
  exact w711317 σ J

private theorem w320426 {S' A : Scheme.{u}} (σ : S' ⟶ A) (Z : A.IdealSheafData) :
    σ.base ⁻¹' (Z.support : Set ↥A) ⊆ ((Z.comap σ).support : Set ↥S') := by
  simp [Scheme.IdealSheafData.support_comap]

private theorem w966797 (hres : w818840.{u})
    {S' A : Scheme.{u}} [AlgebraicGeometry.IsLocallyNoetherian A] (σ : S' ⟶ A)
    [AlgebraicGeometry.IsClosedImmersion σ] (J : S'.IdealSheafData) {S'' : Scheme.{u}}
    (f : S'' ⟶ S') (hf : w718279 f J)
    (hc : ∀ T ∈ irreducibleComponents ↥S', ¬ T ⊆ (J.support : Set ↥S')) :
    ∃ τ : S'' ⟶ w686946 (w896909 σ J),
      AlgebraicGeometry.IsClosedImmersion τ ∧
      τ ≫ w686946.proj (w896909 σ J) = f ≫ σ ∧
      τ.ker = w138317 (w686946.proj (w896909 σ J)) (w896909 σ J) σ.ker := by
  have hπ : w718279 (w686946.proj (w896909 σ J)) (w896909 σ J) :=
    w686946.w200027 _
  have hcomap : (w896909 σ J).comap σ = J := w351367 σ J
  have hsupp : ∀ T ∈ irreducibleComponents ↥S',
      ¬ (σ.base '' T) ⊆ ((w896909 σ J).support : Set ↥A) := by
    intro T hT hsub
    refine hc T hT ?_
    have h2 := (Set.image_subset_iff.mp hsub).trans (w320426 σ (w896909 σ J))
    rwa [hcomap] at h2
  obtain ⟨ψ, w368949, w100110⟩ := hres A (w686946 (w896909 σ J)) S' σ
    (w686946.proj (w896909 σ J)) (w896909 σ J) hπ hsupp
  rw [hcomap] at w100110
  have hab : w100110.lift f hf.1 ≫ ψ = f := w100110.v687630 f hf.1
  have hba : hf.lift ψ w100110.1 ≫ f = ψ := hf.v687630 ψ w100110.1
  have w653112 : w100110.lift f hf.1 ≫ hf.lift ψ w100110.1 = 𝟙 S'' := by
    refine hf.v253560 hf.1 ?_ (Category.id_comp f)
    rw [Category.assoc, hba, hab]
  have w944724 : hf.lift ψ w100110.1 ≫ w100110.lift f hf.1 = 𝟙 _ := by
    refine w100110.v253560 w100110.1 ?_ (Category.id_comp ψ)
    rw [Category.assoc, hab, hba]
  have : IsIso (w100110.lift f hf.1) := ⟨⟨hf.lift ψ w100110.1, w653112, w944724⟩⟩
  refine ⟨w100110.lift f hf.1 ≫
      (w138317 (w686946.proj (w896909 σ J)) (w896909 σ J) σ.ker).subschemeι,
    inferInstance, ?_, ?_⟩
  · rw [Category.assoc, ← w368949, ← Category.assoc, hab]
  · rw [Scheme.Hom.ker_comp_of_isIso]
    exact Scheme.IdealSheafData.ker_subschemeι _

private theorem w333741 (hres : w818840.{u})
    (w420461 : w662383.{u}) {S : Scheme.{u}} (s : w389887 S)
    (n : ℕ) (hn : n < s.length) (A : Scheme.{u}) (σ : s.obj n ⟶ A)
    (hσ : AlgebraicGeometry.IsClosedImmersion σ) (hA : AlgebraicGeometry.IsNoetherian A)
    (hc : ∀ T ∈ irreducibleComponents ↥(s.obj n),
        ¬ T ⊆ ((s.center n).support : Set ↥(s.obj n))) :
    ∃ τ : s.obj (n + 1) ⟶ w686946 (w896909 σ (s.center n)),
      AlgebraicGeometry.IsClosedImmersion τ ∧
      τ ≫ w686946.proj (w896909 σ (s.center n)) = s.map n ≫ σ ∧
      τ.ker = w138317 (w686946.proj (w896909 σ (s.center n)))
          (w896909 σ (s.center n)) σ.ker := by
  have := hσ
  have := hA
  have : AlgebraicGeometry.IsLocallyNoetherian A := inferInstance
  exact w966797 hres σ (s.center n) (s.map n) (s.w422292 n hn) hc

private def w536410 (hres : w818840.{u})
    (hno : w662383.{u}) {S : Scheme.{u}} (s : w389887 S)
    (n : ℕ) (hn : n < s.length) (A : Scheme.{u}) (σ : s.obj n ⟶ A)
    (hσ : AlgebraicGeometry.IsClosedImmersion σ) (hA : AlgebraicGeometry.IsNoetherian A)
    (hc : ∀ T ∈ irreducibleComponents ↥(s.obj n),
        ¬ T ⊆ ((s.center n).support : Set ↥(s.obj n))) :
    s.obj (n + 1) ⟶ w686946 (w896909 σ (s.center n)) :=
  (w333741 hres hno s n hn A σ hσ hA hc).choose

private theorem w054330 (hres : w818840.{u})
    (hno : w662383.{u}) {S : Scheme.{u}} (s : w389887 S)
    (n : ℕ) (hn : n < s.length) (A : Scheme.{u}) (σ : s.obj n ⟶ A)
    (hσ : AlgebraicGeometry.IsClosedImmersion σ) (hA : AlgebraicGeometry.IsNoetherian A)
    (hc : ∀ T ∈ irreducibleComponents ↥(s.obj n),
        ¬ T ⊆ ((s.center n).support : Set ↥(s.obj n))) :
    AlgebraicGeometry.IsClosedImmersion (w536410 hres hno s n hn A σ hσ hA hc) :=
  (w333741 hres hno s n hn A σ hσ hA hc).choose_spec.1

private theorem w395960 (hres : w818840.{u})
    (hno : w662383.{u}) {S : Scheme.{u}} (s : w389887 S)
    (n : ℕ) (hn : n < s.length) (A : Scheme.{u}) (σ : s.obj n ⟶ A)
    (hσ : AlgebraicGeometry.IsClosedImmersion σ) (hA : AlgebraicGeometry.IsNoetherian A)
    (hc : ∀ T ∈ irreducibleComponents ↥(s.obj n),
        ¬ T ⊆ ((s.center n).support : Set ↥(s.obj n))) :
    w536410 hres hno s n hn A σ hσ hA hc ≫ w686946.proj (w896909 σ (s.center n)) =
      s.map n ≫ σ :=
  (w333741 hres hno s n hn A σ hσ hA hc).choose_spec.2.1

private theorem w405539 (hres : w818840.{u})
    (hno : w662383.{u}) {S : Scheme.{u}} (s : w389887 S)
    (n : ℕ) (hn : n < s.length) (A : Scheme.{u}) (σ : s.obj n ⟶ A)
    (hσ : AlgebraicGeometry.IsClosedImmersion σ) (hA : AlgebraicGeometry.IsNoetherian A)
    (hc : ∀ T ∈ irreducibleComponents ↥(s.obj n),
        ¬ T ⊆ ((s.center n).support : Set ↥(s.obj n))) :
    (w536410 hres hno s n hn A σ hσ hA hc).ker =
      w138317 (w686946.proj (w896909 σ (s.center n)))
        (w896909 σ (s.center n)) σ.ker :=
  (w333741 hres hno s n hn A σ hσ hA hc).choose_spec.2.2

private def w166183 {S X : Scheme.{u}} (ι : S ⟶ X)
    [AlgebraicGeometry.IsClosedImmersion ι] [AlgebraicGeometry.IsNoetherian X]
    (s : w389887 S) : w977414 s 0 where
  w678970 := X
  emb := s.isoZero.hom ≫ ι
  w656519 := w857626 ι s
  w774107 := fun _ => inferInstance

private def w077373 (hres : w818840.{u})
    (hno : w662383.{u}) {S : Scheme.{u}} (s : w389887 S)
    (w362383 : ∀ i, i < s.length → ∀ T ∈ irreducibleComponents ↥(s.obj i),
        ¬ T ⊆ ((s.center i).support : Set ↥(s.obj i)))
    (n : ℕ) (st : w977414 s n) :
    Σ t : w977414 s (n + 1), (t.w678970 ⟶ st.w678970) :=
  if h : n < s.length then
    ⟨{ w678970 := w686946 (w896909 st.emb (s.center n))
       emb := w536410 hres hno s n h st.w678970 st.emb st.w656519
         (st.w774107 (Nat.le_of_lt h)) (w362383 n h)
       w656519 := w054330 hres hno s n h st.w678970 st.emb
         st.w656519 (st.w774107 (Nat.le_of_lt h)) (w362383 n h)
       w774107 := fun _ =>
         w980337 hno (st.w774107 (Nat.le_of_lt h))
           (w896909 st.emb (s.center n)) },
     w686946.proj (w896909 st.emb (s.center n))⟩
  else
    ⟨{ w678970 := s.obj (n + 1)
       emb := 𝟙 (s.obj (n + 1))
       w656519 := inferInstance
       w774107 := fun hle => absurd (Nat.lt_of_succ_le hle) h },
     s.map n ≫ st.emb⟩

private theorem w953388 (hres : w818840.{u})
    (hno : w662383.{u}) {S : Scheme.{u}} (s : w389887 S)
    (w362383 : ∀ i, i < s.length → ∀ T ∈ irreducibleComponents ↥(s.obj i),
        ¬ T ⊆ ((s.center i).support : Set ↥(s.obj i)))
    (n : ℕ) (st : w977414 s n) (h : n < s.length) :
    w718279 (w077373 hres hno s w362383 n st).2 (w896909 st.emb (s.center n)) := by
  unfold w077373
  rw [dif_pos h]
  exact w686946.w200027 _

private theorem w306150 (hres : w818840.{u})
    (hno : w662383.{u}) {S : Scheme.{u}} (s : w389887 S)
    (w362383 : ∀ i, i < s.length → ∀ T ∈ irreducibleComponents ↥(s.obj i),
        ¬ T ⊆ ((s.center i).support : Set ↥(s.obj i)))
    (n : ℕ) (st : w977414 s n) :
    (w077373 hres hno s w362383 n st).1.emb ≫ (w077373 hres hno s w362383 n st).2 =
      s.map n ≫ st.emb := by
  unfold w077373
  by_cases h : n < s.length
  · rw [dif_pos h]
    exact w395960 hres hno s n h st.w678970 st.emb st.w656519
      (st.w774107 (Nat.le_of_lt h)) (w362383 n h)
  · rw [dif_neg h]
    exact Category.id_comp _

private theorem w818400 (hres : w818840.{u})
    (hno : w662383.{u}) {S : Scheme.{u}} (s : w389887 S)
    (w362383 : ∀ i, i < s.length → ∀ T ∈ irreducibleComponents ↥(s.obj i),
        ¬ T ⊆ ((s.center i).support : Set ↥(s.obj i)))
    (n : ℕ) (st : w977414 s n) (h : n < s.length) :
    (w077373 hres hno s w362383 n st).1.emb.ker =
      w138317 (w077373 hres hno s w362383 n st).2
        (w896909 st.emb (s.center n)) st.emb.ker := by
  unfold w077373
  rw [dif_pos h]
  exact w405539 hres hno s n h st.w678970 st.emb st.w656519
    (st.w774107 (Nat.le_of_lt h)) (w362383 n h)

private def w751049 {S X : Scheme.{u}} (ι : S ⟶ X)
    [AlgebraicGeometry.IsClosedImmersion ι] [AlgebraicGeometry.IsNoetherian X]
    (s : w389887 S) (hres : w818840.{u})
    (hno : w662383.{u})
    (w362383 : ∀ i, i < s.length → ∀ T ∈ irreducibleComponents ↥(s.obj i),
        ¬ T ⊆ ((s.center i).support : Set ↥(s.obj i))) :
    ∀ n : ℕ, w977414 s n := fun n =>
  Nat.rec (motive := fun n => w977414 s n) (w166183 ι s)
    (fun m st => (w077373 hres hno s w362383 m st).1) n

private def w540134 {S X : Scheme.{u}} (ι : S ⟶ X)
    [AlgebraicGeometry.IsClosedImmersion ι] [AlgebraicGeometry.IsNoetherian X]
    (s : w389887 S) (hres : w818840.{u})
    (hno : w662383.{u})
    (w362383 : ∀ i, i < s.length → ∀ T ∈ irreducibleComponents ↥(s.obj i),
        ¬ T ⊆ ((s.center i).support : Set ↥(s.obj i))) (n : ℕ) :
    (w751049 ι s hres hno w362383 (n + 1)).w678970 ⟶ (w751049 ι s hres hno w362383 n).w678970 :=
  (w077373 hres hno s w362383 n (w751049 ι s hres hno w362383 n)).2

private theorem w189200 {S X : Scheme.{u}} (ι : S ⟶ X)
    [AlgebraicGeometry.IsClosedImmersion ι] [AlgebraicGeometry.IsNoetherian X]
    (s : w389887 S) (hres : w818840.{u})
    (hno : w662383.{u})
    (w362383 : ∀ i, i < s.length → ∀ T ∈ irreducibleComponents ↥(s.obj i),
        ¬ T ⊆ ((s.center i).support : Set ↥(s.obj i))) (n : ℕ) (hn : n < s.length) :
    w718279 (w540134 ι s hres hno w362383 n)
      (w896909 (w751049 ι s hres hno w362383 n).emb (s.center n)) :=
  w953388 hres hno s w362383 n (w751049 ι s hres hno w362383 n) hn

def w146290 {S X : Scheme.{u}} (ι : S ⟶ X)
    [AlgebraicGeometry.IsClosedImmersion ι] [AlgebraicGeometry.IsNoetherian X]
    (s : w389887 S) (hres : w818840.{u})
    (hno : w662383.{u})
    (w362383 : ∀ i, i < s.length → ∀ T ∈ irreducibleComponents ↥(s.obj i),
        ¬ T ⊆ ((s.center i).support : Set ↥(s.obj i))) : w389887 X where
  length := s.length
  obj := fun n => (w751049 ι s hres hno w362383 n).w678970
  map := fun n => w540134 ι s hres hno w362383 n
  isoZero := Iso.refl X
  center := fun n => w896909 (w751049 ι s hres hno w362383 n).emb (s.center n)
  w422292 := fun n hn => w189200 ι s hres hno w362383 n hn

def w376695 {S X : Scheme.{u}} (ι : S ⟶ X)
    [AlgebraicGeometry.IsClosedImmersion ι] [AlgebraicGeometry.IsNoetherian X]
    (s : w389887 S) (hres : w818840.{u})
    (hno : w662383.{u})
    (w362383 : ∀ i, i < s.length → ∀ T ∈ irreducibleComponents ↥(s.obj i),
        ¬ T ⊆ ((s.center i).support : Set ↥(s.obj i))) (n : ℕ) :
    s.obj n ⟶ (w146290 ι s hres hno w362383).obj n :=
  (w751049 ι s hres hno w362383 n).emb

@[simp]
theorem w963059 {S X : Scheme.{u}} (ι : S ⟶ X)
    [AlgebraicGeometry.IsClosedImmersion ι] [AlgebraicGeometry.IsNoetherian X]
    (s : w389887 S) (hres : w818840.{u})
    (hno : w662383.{u})
    (w362383 : ∀ i, i < s.length → ∀ T ∈ irreducibleComponents ↥(s.obj i),
        ¬ T ⊆ ((s.center i).support : Set ↥(s.obj i))) :
    (w146290 ι s hres hno w362383).length = s.length := rfl

theorem w754484 {S X : Scheme.{u}} (ι : S ⟶ X)
    [AlgebraicGeometry.IsClosedImmersion ι] [AlgebraicGeometry.IsNoetherian X]
    (s : w389887 S) (hres : w818840.{u})
    (hno : w662383.{u})
    (w362383 : ∀ i, i < s.length → ∀ T ∈ irreducibleComponents ↥(s.obj i),
        ¬ T ⊆ ((s.center i).support : Set ↥(s.obj i))) :
    (w146290 ι s hres hno w362383).obj 0 = X := rfl

theorem w498602 {S X : Scheme.{u}} (ι : S ⟶ X)
    [AlgebraicGeometry.IsClosedImmersion ι] [AlgebraicGeometry.IsNoetherian X]
    (s : w389887 S) (hres : w818840.{u})
    (hno : w662383.{u})
    (w362383 : ∀ i, i < s.length → ∀ T ∈ irreducibleComponents ↥(s.obj i),
        ¬ T ⊆ ((s.center i).support : Set ↥(s.obj i))) :
    (w146290 ι s hres hno w362383).isoZero = Iso.refl X := rfl

@[simp]
theorem w546611 {S X : Scheme.{u}} (ι : S ⟶ X)
    [AlgebraicGeometry.IsClosedImmersion ι] [AlgebraicGeometry.IsNoetherian X]
    (s : w389887 S) (hres : w818840.{u})
    (hno : w662383.{u})
    (w362383 : ∀ i, i < s.length → ∀ T ∈ irreducibleComponents ↥(s.obj i),
        ¬ T ⊆ ((s.center i).support : Set ↥(s.obj i))) (n : ℕ) :
    (w146290 ι s hres hno w362383).center n =
      w896909 (w376695 ι s hres hno w362383 n) (s.center n) := rfl

theorem w792703 {S X : Scheme.{u}} (ι : S ⟶ X)
    [AlgebraicGeometry.IsClosedImmersion ι] [AlgebraicGeometry.IsNoetherian X]
    (s : w389887 S) (hres : w818840.{u})
    (hno : w662383.{u})
    (w362383 : ∀ i, i < s.length → ∀ T ∈ irreducibleComponents ↥(s.obj i),
        ¬ T ⊆ ((s.center i).support : Set ↥(s.obj i))) (n : ℕ) (hn : n ≤ s.length) :
    AlgebraicGeometry.IsNoetherian ((w146290 ι s hres hno w362383).obj n) :=
  (w751049 ι s hres hno w362383 n).w774107 hn

theorem w007384 {S X : Scheme.{u}} (ι : S ⟶ X)
    [AlgebraicGeometry.IsClosedImmersion ι] [AlgebraicGeometry.IsNoetherian X]
    (s : w389887 S) (hres : w818840.{u})
    (hno : w662383.{u})
    (w362383 : ∀ i, i < s.length → ∀ T ∈ irreducibleComponents ↥(s.obj i),
        ¬ T ⊆ ((s.center i).support : Set ↥(s.obj i))) (n : ℕ) :
    AlgebraicGeometry.IsClosedImmersion (w376695 ι s hres hno w362383 n) :=
  (w751049 ι s hres hno w362383 n).w656519

theorem w817233 {S X : Scheme.{u}} (ι : S ⟶ X)
    [AlgebraicGeometry.IsClosedImmersion ι] [AlgebraicGeometry.IsNoetherian X]
    (s : w389887 S) (hres : w818840.{u})
    (hno : w662383.{u})
    (w362383 : ∀ i, i < s.length → ∀ T ∈ irreducibleComponents ↥(s.obj i),
        ¬ T ⊆ ((s.center i).support : Set ↥(s.obj i))) :
    w376695 ι s hres hno w362383 0 = s.isoZero.hom ≫ ι := rfl

theorem w196381 {S X : Scheme.{u}} (ι : S ⟶ X)
    [AlgebraicGeometry.IsClosedImmersion ι] [AlgebraicGeometry.IsNoetherian X]
    (s : w389887 S) (hres : w818840.{u})
    (hno : w662383.{u})
    (w362383 : ∀ i, i < s.length → ∀ T ∈ irreducibleComponents ↥(s.obj i),
        ¬ T ⊆ ((s.center i).support : Set ↥(s.obj i))) (n : ℕ) :
    w376695 ι s hres hno w362383 (n + 1) ≫ (w146290 ι s hres hno w362383).map n =
      s.map n ≫ w376695 ι s hres hno w362383 n :=
  w306150 hres hno s w362383 n (w751049 ι s hres hno w362383 n)

theorem w149782 {S X : Scheme.{u}} (ι : S ⟶ X)
    [AlgebraicGeometry.IsClosedImmersion ι] [AlgebraicGeometry.IsNoetherian X]
    (s : w389887 S) (hres : w818840.{u})
    (hno : w662383.{u})
    (w362383 : ∀ i, i < s.length → ∀ T ∈ irreducibleComponents ↥(s.obj i),
        ¬ T ⊆ ((s.center i).support : Set ↥(s.obj i))) (n : ℕ) (hn : n < s.length) :
    (w376695 ι s hres hno w362383 (n + 1)).ker =
      w138317 ((w146290 ι s hres hno w362383).map n)
        ((w146290 ι s hres hno w362383).center n)
        (w376695 ι s hres hno w362383 n).ker :=
  w818400 hres hno s w362383 n (w751049 ι s hres hno w362383 n) hn

theorem w904547 {S X : Scheme.{u}} (ι : S ⟶ X)
    [AlgebraicGeometry.IsClosedImmersion ι] [AlgebraicGeometry.IsNoetherian X]
    (s : w389887 S) (hres : w818840.{u})
    (hno : w662383.{u})
    (w362383 : ∀ i, i < s.length → ∀ T ∈ irreducibleComponents ↥(s.obj i),
        ¬ T ⊆ ((s.center i).support : Set ↥(s.obj i))) :
    w974216 ι s.v751272 (w146290 ι s hres hno w362383).v751272 := by
  refine ⟨rfl, ⟨fun i _ => w376695 ι s hres hno w362383 i,
    fun i _ => w007384 ι s hres hno w362383 i, ?_, ?_, ?_, ?_⟩⟩
  · show (s.isoZero.hom ≫ ι) ≫ 𝟙 X = s.isoZero.hom ≫ ι
    exact Category.comp_id _
  · intro i hi
    show w376695 ι s hres hno w362383 (i + 1) ≫
        (w146290 ι s hres hno w362383).v751272.w058096 i =
      s.v751272.w058096 i ≫ w376695 ι s hres hno w362383 i
    rw [w389887.w901122, w389887.w901122]
    exact w196381 ι s hres hno w362383 i
  · intro i _
    rfl
  · intro i hi
    show (w376695 ι s hres hno w362383 (i + 1)).ker =
      w138317 ((w146290 ι s hres hno w362383).v751272.w058096 i)
        ((w146290 ι s hres hno w362383).v751272.center i)
        (w376695 ι s hres hno w362383 i).ker
    rw [w389887.w901122]
    exact w149782 ι s hres hno w362383 i hi

end w947660
