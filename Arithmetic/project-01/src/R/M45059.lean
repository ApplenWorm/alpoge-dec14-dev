import Mathlib
import R.M43716
import R.M66304
import R.M22274
import R.M97060
import R.M88987
import R.M27649

universe u

open CategoryTheory AlgebraicGeometry TopologicalSpace

noncomputable section

namespace w947660

namespace w376465

def w943695 {X : Scheme.{u}} (d : w389887 X) (B : (d.obj 0).IdealSheafData) (t : ℕ) :
    (d.obj t).IdealSheafData :=
  Nat.rec (motive := fun n => (d.obj n).IdealSheafData) B
    (fun n ih => ih.comap (d.map n)) t

@[simp]
theorem w329641 {X : Scheme.{u}} (d : w389887 X) (B : (d.obj 0).IdealSheafData) :
    w943695 d B 0 = B := rfl

@[simp]
theorem w434538 {X : Scheme.{u}} (d : w389887 X) (B : (d.obj 0).IdealSheafData)
    (t : ℕ) : w943695 d B (t + 1) = (w943695 d B t).comap (d.map t) := rfl

theorem w264097 {Y Y' : Scheme.{u}} [IsLocallyNoetherian Y']
    (π : Y' ⟶ Y) (Z D : Y.IdealSheafData) :
    ((w138317 π Z D).support : Set Y') ⊆ ⇑π.base ⁻¹' (D.support : Set Y) := by
  have h2 : (((D.comap π).support : Closeds Y') : Set Y') = ⇑π.base ⁻¹' (D.support : Set Y) := by
    rw [Scheme.IdealSheafData.support_comap]; rfl
  have w005232 : IsClosed (((D.comap π).support : Closeds Y') : Set Y') :=
    (D.comap π).support.2
  rw [w108255 π Z D, ← h2]
  exact closure_minimal Set.sdiff_subset w005232

theorem w337977 {k : Type u} [Field k] [CharZero k] {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) (d : w389887 X) (L : ℕ) (hL : L ≤ d.length)
    (w387345 : ∀ t, t ≤ L → AlgebraicGeometry.Smooth (w389887.proj d t ≫ p))
    (B₀ : (d.obj 0).IdealSheafData)
    (hB₀ : w208929 (w389887.proj d 0 ≫ p) B₀)
    (w951016 : ∀ t, t < L →
      Disjoint (((d.center t).support : Set (d.obj t)))
        ((w943695 d B₀ t).support : Set (d.obj t))) :
    ∀ t, t ≤ L → w208929 (w389887.proj d t ≫ p) (w943695 d B₀ t) := by
  intro t
  induction t with
  | zero =>
    intro _
    exact hB₀
  | succ n ih =>
    intro hn
    have w607361 : n < L := Nat.lt_of_succ_le hn
    have hnle : n ≤ L := le_of_lt w607361
    have h1 : AlgebraicGeometry.Smooth (w389887.proj d n ≫ p) := w387345 n hnle
    have hcomp : w389887.proj d (n + 1) ≫ p = d.map n ≫ w389887.proj d n ≫ p := by
      rw [w389887.w375097, Category.assoc]
    have h2 : AlgebraicGeometry.Smooth (d.map n ≫ w389887.proj d n ≫ p) := by
      rw [← hcomp]
      exact w387345 (n + 1) hn
    have hbl : w718279 (d.map n) (d.center n) := d.w422292 n (lt_of_lt_of_le w607361 hL)
    have hres := w112207 (w389887.proj d n ≫ p) (d.map n)
      (d.center n) (w943695 d B₀ n) hbl (ih hnle) (w951016 n w607361)
    rw [w434538, hcomp]
    exact hres

theorem v239713 {X : Scheme.{u}} (d : w389887 X) (L : ℕ)
    (w298583 : ∀ t, t ≤ L → IsLocallyNoetherian (d.obj t))
    (K A : ∀ t : ℕ, (d.obj t).IdealSheafData) (B₀ : (d.obj 0).IdealSheafData)
    (hK0 : K 0 = A 0 * B₀)
    (w587242 : Disjoint ((A 0).support : Set (d.obj 0)) ((B₀).support : Set (d.obj 0)))
    (w246141 : ∀ t, t < L → K (t + 1) = w138317 (d.map t) (d.center t) (K t))
    (w006433 : ∀ t, t < L → A (t + 1) = w138317 (d.map t) (d.center t) (A t))
    (w951016 : ∀ t, t < L →
      Disjoint (((d.center t).support : Set (d.obj t)))
        ((w943695 d B₀ t).support : Set (d.obj t))) :
    ∀ t, t ≤ L →
      K t = A t * w943695 d B₀ t ∧
        Disjoint ((A t).support : Set (d.obj t))
          ((w943695 d B₀ t).support : Set (d.obj t)) := by
  intro t
  induction t with
  | zero =>
    intro _
    exact ⟨hK0, w587242⟩
  | succ n ih =>
    intro hn
    have w607361 : n < L := Nat.lt_of_succ_le hn
    have hnle : n ≤ L := le_of_lt w607361
    obtain ⟨w379275, hdn⟩ := ih hnle
    have w482465 : IsLocallyNoetherian (d.obj (n + 1)) := w298583 (n + 1) hn
    have hmul : K (n + 1) = A (n + 1) * w943695 d B₀ (n + 1) := by
      rw [w246141 n w607361, w379275, w179992 (d.map n) (d.center n)
        (A n) (w943695 d B₀ n) (w951016 n w607361).symm, w006433 n w607361, w434538]
    refine ⟨hmul, ?_⟩
    have w580696 : ((A (n + 1)).support : Set (d.obj (n + 1))) ⊆
        ⇑(d.map n).base ⁻¹' ((A n).support : Set (d.obj n)) := by
      rw [w006433 n w607361]
      exact w264097 (d.map n) (d.center n) (A n)
    have w971312 : ((((w943695 d B₀ n).comap (d.map n)).support : Closeds (d.obj (n + 1))) :
          Set (d.obj (n + 1))) =
        ⇑(d.map n).base ⁻¹' ((w943695 d B₀ n).support : Set (d.obj n)) := by
      rw [Scheme.IdealSheafData.support_comap]; rfl
    rw [w434538, w971312]
    rw [Set.disjoint_left] at hdn ⊢
    intro x hx hx'
    exact hdn (w580696 hx) hx'

theorem w844455 {k : Type u} [Field k] [CharZero k] {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) (d : w389887 X) (L : ℕ) (hL : L ≤ d.length)
    (w298583 : ∀ t, t ≤ L → IsLocallyNoetherian (d.obj t))
    (w387345 : ∀ t, t ≤ L → AlgebraicGeometry.Smooth (w389887.proj d t ≫ p))
    (K A : ∀ t : ℕ, (d.obj t).IdealSheafData) (B₀ : (d.obj 0).IdealSheafData)
    (hK0 : K 0 = A 0 * B₀)
    (w587242 : Disjoint ((A 0).support : Set (d.obj 0)) ((B₀).support : Set (d.obj 0)))
    (w246141 : ∀ t, t < L → K (t + 1) = w138317 (d.map t) (d.center t) (K t))
    (w006433 : ∀ t, t < L → A (t + 1) = w138317 (d.map t) (d.center t) (A t))
    (hB₀ : w208929 (w389887.proj d 0 ≫ p) B₀)
    (hA : ∀ t, t ≤ L → w208929 (w389887.proj d t ≫ p) (A t))
    (w951016 : ∀ t, t < L →
      Disjoint (((d.center t).support : Set (d.obj t)))
        ((w943695 d B₀ t).support : Set (d.obj t))) :
    ∀ t, t ≤ L → w208929 (w389887.proj d t ≫ p) (K t) := by
  intro t ht
  have hst : AlgebraicGeometry.Smooth (w389887.proj d t ≫ p) := w387345 t ht
  have hf := v239713 d L w298583 K A B₀ hK0 w587242 w246141 w006433 w951016 t ht
  have hB := w337977 p d L hL w387345 B₀ hB₀ w951016 t ht
  rw [hf.1]
  exact w217346 (w389887.proj d t ≫ p) (A t)
    (w943695 d B₀ t) (hA t ht) hB hf.2

end w376465

end w947660

end
