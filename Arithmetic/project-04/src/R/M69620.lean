import Mathlib
import R.M92452
import R.M94334
import R.M61719
import R.M98547
import R.M66304
import R.M83154
import R.M73430
import R.M40628
import R.M04974
import R.M19847
import R.M27649

universe u

open CategoryTheory AlgebraicGeometry CategoryTheory.Limits

namespace w947660

private theorem w301707 {A B C D : Scheme.{u}}
    {a : A ⟶ B} {b : A ⟶ C} {c : B ⟶ D} {d : C ⟶ D}
    (sq : IsPullback a b c d) (hd : AlgebraicGeometry.Flat d) :
    AlgebraicGeometry.Flat a := by
  have := hd
  have : AlgebraicGeometry.Flat (pullback.snd d c) := inferInstance
  rw [← sq.flip.isoPullback_hom_snd]
  infer_instance

private theorem w216585 {A B C D : Scheme.{u}}
    {a : A ⟶ B} {b : A ⟶ C} {c : B ⟶ D} {d : C ⟶ D}
    (sq : IsPullback a b c d) (hd : IsClosedImmersion d) : IsClosedImmersion a := by
  have := hd
  have : IsClosedImmersion (pullback.snd d c) := inferInstance
  rw [← sq.flip.isoPullback_hom_snd]
  infer_instance

theorem w527733 {S X : Scheme.{u}} (s : w129261 S) (t : w129261 X)
    (L : ℕ) (j : S ⟶ X) (σ : ∀ i : ℕ, i ≤ L → (s.v482225 i ⟶ t.v482225 i))
    (w579418 : σ 0 (Nat.zero_le _) ≫ t.isoZero.hom = s.isoZero.hom ≫ j)
    (w424931 : ∀ i : ℕ, ∀ hi : i < L,
      σ (i + 1) hi ≫ t.w058096 i = s.w058096 i ≫ σ i hi.le) :
    ∀ b : ℕ, ∀ hb : b ≤ L, σ b hb ≫ t.w011900 b = s.w011900 b ≫ j := by
  intro b
  induction b with
  | zero =>
    intro hb
    rw [w129261.w019596, w129261.w019596]
    exact w579418
  | succ n ih =>
    intro hb
    have hn : n < L := hb
    have h1 := w424931 n hn
    rw [w129261.w877406, w129261.w877406, ← Category.assoc, h1,
      Category.assoc, ih hn.le, Category.assoc]

namespace w974216

theorem w814290 {S X S' X' : Scheme.{u}}
    (j : S ⟶ X) (j' : S' ⟶ X') (g : X' ⟶ X) (p : S' ⟶ S)
    [IsClosedImmersion j] [IsClosedImmersion j'] [AlgebraicGeometry.Flat g]
    (hsq : IsPullback j' p g j)
    (s : w129261 S) (t : w129261 X) (s' : w129261 S') (t' : w129261 X')
    (w298583 : ∀ i : ℕ, i ≤ t.length → IsLocallyNoetherian (t.v482225 i))
    (w426339 : ∀ i : ℕ, i ≤ t'.length → IsLocallyNoetherian (t'.v482225 i))
    (w489992 : w974216 j s t)
    (hs' : w095652 p s' s)
    (ht' : w095652 g t' t) :
    w974216 j' s' t' := by
  obtain ⟨w034147, σ, w970307, w732630, w066945, w839744, w361334⟩ := w489992
  obtain ⟨w369614, τ, w551961, w408700, w686073⟩ := hs'
  obtain ⟨w564813, ρ, w401770, w217033, w094749⟩ := ht'
  have hA : ∀ i : ℕ, i ≤ s'.length → i ≤ s.length := fun i hi => by omega
  have hB : ∀ i : ℕ, i ≤ s'.length → i ≤ t'.length := fun i hi => by omega
  have w300491 := w232367 g t' t t'.length ρ w401770 w217033
  have Ps := w232367 p s' s s'.length τ w551961 w408700
  have w413779 := w527733 s t s.length j σ w732630 w066945
  have w634251 : ∀ i : ℕ, ∀ hi : i ≤ t'.length, AlgebraicGeometry.Flat (ρ i hi) := fun i hi =>
    w301707 (w300491 i hi) inferInstance
  have hw : ∀ i : ℕ, ∀ hi : i ≤ s'.length,
      (τ i hi ≫ σ i (hA i hi)) ≫ t.w011900 i = (s'.w011900 i ≫ j') ≫ g := by
    intro i hi
    rw [Category.assoc, w413779 i (hA i hi), ← Category.assoc, (Ps i hi).w, Category.assoc,
      ← hsq.w, Category.assoc]
  obtain ⟨σ', w435702, w551458⟩ :
      ∃ σ' : ∀ i : ℕ, i ≤ s'.length → (s'.v482225 i ⟶ t'.v482225 i),
        (∀ i : ℕ, ∀ hi : i ≤ s'.length,
          σ' i hi ≫ ρ i (hB i hi) = τ i hi ≫ σ i (hA i hi)) ∧
        (∀ i : ℕ, ∀ hi : i ≤ s'.length,
          σ' i hi ≫ t'.w011900 i = s'.w011900 i ≫ j') :=
    ⟨fun i hi => (w300491 i (hB i hi)).lift (τ i hi ≫ σ i (hA i hi)) (s'.w011900 i ≫ j') (hw i hi),
      fun i hi => (w300491 i (hB i hi)).lift_fst _ _ (hw i hi),
      fun i hi => (w300491 i (hB i hi)).lift_snd _ _ (hw i hi)⟩
  have w645276 : ∀ i : ℕ, ∀ hi : i ≤ s'.length,
      IsPullback (σ' i hi) (τ i hi) (ρ i (hB i hi)) (σ i (hA i hi)) := by
    intro i hi
    refine IsPullback.of_right ?_ (w435702 i hi) (w300491 i (hB i hi)).flip
    rw [w551458 i hi, w413779 i (hA i hi)]
    exact ((Ps i hi).flip).paste_horiz hsq
  have w725074 : ∀ i : ℕ, ∀ hi : i ≤ s'.length, IsClosedImmersion (σ' i hi) := fun i hi =>
    w216585 (w645276 i hi) (w970307 i (hA i hi))
  have hzero' : σ' 0 (Nat.zero_le _) ≫ t'.isoZero.hom = s'.isoZero.hom ≫ j' := by
    have h := w551458 0 (Nat.zero_le _)
    rwa [w129261.w019596, w129261.w019596] at h
  have w146890 : ∀ i : ℕ, ∀ hi : i < s'.length,
      σ' (i + 1) hi ≫ t'.w058096 i = s'.w058096 i ≫ σ' i hi.le := by
    intro i hi
    have w571671 : i < t'.length := by omega
    have his : i < s.length := by omega
    refine (w300491 i (hB i hi.le)).hom_ext ?_ ?_
    · simp only [Category.assoc]
      rw [← (w217033 i w571671).w, w435702 i hi.le, ← Category.assoc, w435702 (i + 1) hi,
        Category.assoc, w066945 i his, ← Category.assoc, (w408700 i hi).w, Category.assoc]
    · simp only [Category.assoc]
      rw [← w129261.w877406, w551458 (i + 1) hi, w551458 i hi.le,
        w129261.w877406, Category.assoc]
  have w928715 : ∀ i : ℕ, ∀ hi : i < s'.length,
      t'.center i = w896909 (σ' i hi.le) (s'.center i) := by
    intro i hi
    have w571671 : i < t'.length := by omega
    have his : i < s.length := by omega
    have := w970307 i (hA i hi.le)
    have : QuasiCompact (σ i (hA i hi.le)) := inferInstance
    have := w634251 i (hB i hi.le)
    rw [w094749 i w571671, w686073 i hi, w839744 i his, ← w244024, ← w244024]
    exact w917291 (w645276 i hi.le).flip (s.center i)
  have w759481 : ∀ i : ℕ, ∀ hi : i < s'.length,
      (σ' (i + 1) hi).ker =
        w138317 (t'.w058096 i) (t'.center i) (σ' i hi.le).ker := by
    intro i hi
    have w571671 : i < t'.length := by omega
    have his : i < s.length := by omega
    have w704801 : i < t.length := by omega
    have := w970307 i (hA i hi.le)
    have := w970307 (i + 1) (hA (i + 1) hi)
    have := w725074 i hi.le
    have := w725074 (i + 1) hi
    have := w634251 i (hB i hi.le)
    have := w634251 (i + 1) (hB (i + 1) hi)
    have : IsLocallyNoetherian (t.v482225 (i + 1)) := w298583 (i + 1) (by omega)
    have : IsLocallyNoetherian (t'.v482225 (i + 1)) := w426339 (i + 1) (by omega)
    rw [w900051 (w645276 (i + 1) hi).flip,
      w900051 (w645276 i hi.le).flip, w361334 i his, w094749 i w571671]
    exact w711354 (t.w058096 i)
      (ρ i (hB i hi.le)) (t'.w058096 i) (ρ (i + 1) (hB (i + 1) hi)) (w217033 i w571671)
      (t.center i) (σ i (hA i hi.le)).ker (t.w836267 i w704801)
  have hlen : s'.length = t'.length := by omega
  exact And.intro hlen (Exists.intro σ' ⟨w725074, hzero', w146890, w928715, w759481⟩)

end w974216

end w947660
