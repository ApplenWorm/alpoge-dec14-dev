import Mathlib
import R.M61719
import R.M98547
import R.M40628
import R.M19847
import R.M95276
import R.M27649

universe u

open CategoryTheory AlgebraicGeometry

namespace w947660

private theorem w987728 {A B : Scheme.{u}} (f : A ⟶ B) (I : B.IdealSheafData)
    (x : ↥A) : x ∈ (I.comap f).support ↔ f.base x ∈ I.support := by
  rw [AlgebraicGeometry.Scheme.IdealSheafData.support_comap]
  exact Iff.rfl

private theorem v520867 {W V Y T : Scheme.{u}} (u : V ⟶ Y) (c : W ⟶ V)
    [AlgebraicGeometry.Surjective c] (g : T ⟶ Y) (I : T.IdealSheafData) :
    (∃ x, x ∈ (I.comap (Limits.pullback.snd (c ≫ u) g)).support) ↔
      (∃ x, x ∈ (I.comap (Limits.pullback.snd u g)).support) := by
  obtain ⟨q, w094685, w423175⟩ :
      ∃ q : Limits.pullback (c ≫ u) g ⟶ Limits.pullback u g,
        q ≫ Limits.pullback.fst u g = Limits.pullback.fst (c ≫ u) g ≫ c ∧
          q ≫ Limits.pullback.snd u g = Limits.pullback.snd (c ≫ u) g :=
    ⟨Limits.pullback.lift (Limits.pullback.fst (c ≫ u) g ≫ c)
        (Limits.pullback.snd (c ≫ u) g)
        (by rw [Category.assoc]; exact Limits.pullback.condition),
      Limits.pullback.lift_fst _ _ _, Limits.pullback.lift_snd _ _ _⟩
  have hA : IsPullback (Limits.pullback.fst (c ≫ u) g) q c (Limits.pullback.fst u g) := by
    refine IsPullback.of_bot ?_ w094685.symm (IsPullback.of_hasPullback u g)
    rw [w423175]
    exact IsPullback.of_hasPullback (c ≫ u) g
  have hqs : AlgebraicGeometry.Surjective q := by
    rw [← hA.isoPullback_hom_snd]
    infer_instance
  have hbase : ∀ x : ↥(Limits.pullback (c ≫ u) g),
      (Limits.pullback.snd (c ≫ u) g).base x =
        (Limits.pullback.snd u g).base (q.base x) := by
    intro x
    rw [← w423175]
    simp
  constructor
  · rintro ⟨x, hx⟩
    rw [w987728] at hx
    refine ⟨q.base x, ?_⟩
    rw [w987728, ← hbase x]
    exact hx
  · rintro ⟨y, hy⟩
    rw [w987728] at hy
    obtain ⟨x, hx⟩ := hqs.surj y
    refine ⟨x, ?_⟩
    rw [w987728, hbase x, hx]
    exact hy

namespace w543961

theorem w346064 {W V Y : Scheme.{u}} {u : V ⟶ Y} {c : W ⟶ V}
    [AlgebraicGeometry.Surjective c]
    {s : w129261 Y} {s' : w129261 V} {t : w129261 W}
    (h : w543961 u s' s) (hc : w095652 c t s') :
    w543961 (c ≫ u) t s := by
  unfold w947660.w543961 at h ⊢
  unfold w947660.w095652 at hc
  obtain ⟨r, e, hr1, w367731, w347094, w807921, w869193, w118027, w038909⟩ := h
  obtain ⟨hlen, σ, w579418, w424931, w221870⟩ := hc
  have hle : ∀ i : ℕ, i ≤ t.length → i ≤ s'.length := by
    intro i hi
    omega
  have hsq : ∀ (i : ℕ) (hi : i ≤ t.length),
      IsPullback (σ i hi) (t.w011900 i) (s'.w011900 i) c :=
    w232367 c t s' t.length σ w579418 w424931
  have w763935 : ∀ (i : ℕ) (hi : i ≤ t.length),
      IsPullback (t.w011900 i)
        (σ i hi ≫ (e i (hle i hi)).hom ≫ Limits.pullback.snd u (s.w011900 (r i)))
        (c ≫ u) (s.w011900 (r i)) := by
    intro i hi
    have hcomm : s'.w011900 i ≫ u =
        ((e i (hle i hi)).hom ≫ Limits.pullback.snd u (s.w011900 (r i))) ≫
          s.w011900 (r i) := by
      rw [← w869193 i (hle i hi), Category.assoc, Category.assoc, Limits.pullback.condition]
    exact (hsq i hi).flip.paste_vert
      (IsPullback.of_iso_pullback ⟨hcomm⟩ (e i (hle i hi)) (w869193 i (hle i hi)) rfl)
  have w400055 : ∀ (i : ℕ) (hi : i ≤ t.length),
      ((w763935 i hi).isoPullback).hom ≫
          Limits.pullback.fst (c ≫ u) (s.w011900 (r i)) = t.w011900 i :=
    fun i hi => (w763935 i hi).isoPullback_hom_fst
  have w666842 : ∀ (i : ℕ) (hi : i ≤ t.length),
      ((w763935 i hi).isoPullback).hom ≫
          Limits.pullback.snd (c ≫ u) (s.w011900 (r i)) =
        σ i hi ≫ (e i (hle i hi)).hom ≫ Limits.pullback.snd u (s.w011900 (r i)) :=
    fun i hi => (w763935 i hi).isoPullback_hom_snd
  have w855788 : ∀ (i : ℕ) (hi : i ≤ t.length) {Z : Scheme.{u}} (k : s.v482225 (r i) ⟶ Z),
      ((w763935 i hi).isoPullback).hom ≫
          Limits.pullback.snd (c ≫ u) (s.w011900 (r i)) ≫ k =
        σ i hi ≫ (e i (hle i hi)).hom ≫
          Limits.pullback.snd u (s.w011900 (r i)) ≫ k := by
    intro i hi Z k
    rw [← Category.assoc, w666842, Category.assoc, Category.assoc]
  have hc1 : ∀ i < t.length, r i < s.length := by
    intro i hi
    exact hr1 i (by omega)
  have w009678 : ∀ (i j : ℕ), j ≤ t.length → i < j → r i < r j := by
    intro i j hj hij
    exact w367731 i j (by omega) hij
  have hc3 : r t.length = s.length := by
    rw [hlen]
    exact w347094
  have w148024 : ∀ i < s.length,
      (∃ x, x ∈ ((s.center i).comap
        (Limits.pullback.snd (c ≫ u) (s.w011900 i))).support) ↔
        ∃ j < t.length, r j = i := by
    intro i hi
    refine (v520867 u c (s.w011900 i) (s.center i)).trans ?_
    refine (w807921 i hi).trans ?_
    constructor
    · rintro ⟨j, hj, hji⟩
      exact ⟨j, by omega, hji⟩
    · rintro ⟨j, hj, hji⟩
      exact ⟨j, by omega, hji⟩
  have w833170 : ∀ (i : ℕ) (hi : i < t.length) (w227885 : r i ≤ r (i + 1)),
      t.w058096 i ≫ ((w763935 i (Nat.le_of_lt hi)).isoPullback).hom =
        ((w763935 (i + 1) hi).isoPullback).hom ≫ s.v890150 (c ≫ u) w227885 := by
    intro i hi w227885
    apply Limits.pullback.hom_ext
    · simp only [Category.assoc, w129261.v705613, w400055]
      rw [t.w576399]
      exact t.w258410 _
    · simp only [Category.assoc, w129261.v605790, w666842, w855788]
      rw [← Category.assoc, ← (w424931 i hi).w, Category.assoc,
        ← Category.assoc (s'.w058096 i), w118027 i (by omega) w227885, Category.assoc,
        w129261.v605790]
  have w704080 : ∀ (i : ℕ) (hi : i < t.length),
      t.center i = (s.center (r i)).comap
        (((w763935 i (Nat.le_of_lt hi)).isoPullback).hom ≫
          Limits.pullback.snd (c ≫ u) (s.w011900 (r i))) := by
    intro i hi
    rw [w221870 i hi, w038909 i (by omega), w666842,
      ← Scheme.IdealSheafData.comap_comp]
  exact ⟨r, fun i hi => (w763935 i hi).isoPullback, hc1, w009678, hc3, w148024, w400055, w833170, w704080⟩

end w543961

end w947660
