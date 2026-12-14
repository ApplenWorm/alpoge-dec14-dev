import Mathlib
import R.M92452
import R.M94334
import R.M61719
import R.M98547
import R.M49179
import R.M27649

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace w947660

variable {W Y : Scheme.{u}}

private theorem w301707 {X₁ X₂ X₃ X₄ : Scheme.{u}} {p : X₁ ⟶ X₂} {q : X₁ ⟶ X₃}
    {f : X₂ ⟶ X₄} {h : X₃ ⟶ X₄} (sq : IsPullback p q f h)
    (hh : AlgebraicGeometry.Flat h) : AlgebraicGeometry.Flat p :=
  MorphismProperty.IsStableUnderBaseChange.of_isPullback
    (P := @AlgebraicGeometry.Flat) sq.flip hh

private theorem w793215 {X₁ X₂ X₃ X₄ : Scheme.{u}} {p : X₁ ⟶ X₂} {q : X₁ ⟶ X₃}
    {f : X₂ ⟶ X₄} {h : X₃ ⟶ X₄} (sq : IsPullback p q f h)
    (hh : AlgebraicGeometry.Surjective h) : AlgebraicGeometry.Surjective p :=
  MorphismProperty.IsStableUnderBaseChange.of_isPullback
    (P := @AlgebraicGeometry.Surjective) sq.flip hh

theorem w932230 (g : W ⟶ Y) [AlgebraicGeometry.Flat g]
    [AlgebraicGeometry.Surjective g] (t : w129261 W) (s : w129261 Y) (L : ℕ)
    (γ : ∀ i : ℕ, i ≤ L → (t.v482225 i ⟶ s.v482225 i))
    (w579418 : γ 0 (Nat.zero_le _) ≫ s.isoZero.hom = t.isoZero.hom ≫ g)
    (hsq : ∀ i : ℕ, ∀ hi : i < L,
      IsPullback (γ (i + 1) hi) (t.w058096 i) (s.w058096 i) (γ i hi.le)) :
    ∀ i : ℕ, ∀ hi : i ≤ L,
      AlgebraicGeometry.Flat (γ i hi) ∧ AlgebraicGeometry.Surjective (γ i hi) := by
  intro i
  induction i with
  | zero =>
    intro hi
    have w658416 : IsPullback (γ 0 hi) t.isoZero.hom s.isoZero.hom g :=
      (IsPullback.of_horiz_isIso (CommSq.mk w579418.symm)).flip
    exact ⟨w301707 w658416 inferInstance, w793215 w658416 inferInstance⟩
  | succ n ih =>
    intro hi
    have hn : n < L := hi
    obtain ⟨hf, hs⟩ := ih hn.le
    exact ⟨w301707 (hsq n hn) hf, w793215 (hsq n hn) hs⟩

structure w592418 (t₁ t₂ : w129261 W) (s₁ s₂ : w129261 Y) (L : ℕ)
    (γ₁ : ∀ i : ℕ, i ≤ L → (t₁.v482225 i ⟶ s₁.v482225 i))
    (γ₂ : ∀ i : ℕ, i ≤ L → (t₂.v482225 i ⟶ s₂.v482225 i))
    (φ : ∀ i : ℕ, i ≤ L → (t₁.v482225 i ≅ t₂.v482225 i)) (i : ℕ) where
  iso : s₁.v482225 i ≅ s₂.v482225 i
  compat : ∀ hi : i ≤ L, γ₁ i hi ≫ iso.hom = (φ i hi).hom ≫ γ₂ i hi

structure v174324 (g : W ⟶ Y) (t₁ t₂ : w129261 W) (s₁ s₂ : w129261 Y) (L : ℕ)
    (γ₁ : ∀ i : ℕ, i ≤ L → (t₁.v482225 i ⟶ s₁.v482225 i))
    (γ₂ : ∀ i : ℕ, i ≤ L → (t₂.v482225 i ⟶ s₂.v482225 i))
    (φ : ∀ i : ℕ, i ≤ L → (t₁.v482225 i ≅ t₂.v482225 i)) : Prop where
  w635022 : ∀ i : ℕ, i < L → w718279 (s₁.w058096 i) (s₁.center i)
  w318478 : ∀ i : ℕ, i < L → w718279 (s₂.w058096 i) (s₂.center i)
  w290438 : ∀ i : ℕ, ∀ hi : i < L, t₁.center i = (s₁.center i).comap (γ₁ i hi.le)
  w306033 : ∀ i : ℕ, ∀ hi : i < L, t₂.center i = (s₂.center i).comap (γ₂ i hi.le)
  w675733 : ∀ i : ℕ, ∀ hi : i ≤ L, AlgebraicGeometry.Flat (γ₁ i hi)
  w124875 : ∀ i : ℕ, ∀ hi : i < L,
    IsPullback (γ₁ (i + 1) hi) (t₁.w058096 i) (s₁.w058096 i) (γ₁ i hi.le)
  w753992 : ∀ i : ℕ, ∀ hi : i < L,
    IsPullback (γ₂ (i + 1) hi) (t₂.w058096 i) (s₂.w058096 i) (γ₂ i hi.le)
  w716004 : γ₁ 0 (Nat.zero_le _) ≫ s₁.isoZero.hom = t₁.isoZero.hom ≫ g
  w003722 : γ₂ 0 (Nat.zero_le _) ≫ s₂.isoZero.hom = t₂.isoZero.hom ≫ g
  w192141 : ∀ i : ℕ, ∀ hi : i ≤ L, AlgebraicGeometry.Surjective (γ₁ i hi)
  w760140 : ∀ i : ℕ, i < L → w718279 (t₁.w058096 i) (t₁.center i)
  w521679 : ∀ i : ℕ, ∀ hi : i < L, (t₂.center i).comap (φ i hi.le).hom = t₁.center i
  w188641 : (φ 0 (Nat.zero_le _)).hom ≫ t₂.isoZero.hom = t₁.isoZero.hom
  w615806 : ∀ i : ℕ, ∀ hi : i < L,
    (φ (i + 1) hi).hom ≫ t₂.w058096 i = t₁.w058096 i ≫ (φ i hi.le).hom

theorem w926840 {g : W ⟶ Y} {t₁ t₂ : w129261 W} {s₁ s₂ : w129261 Y} {L : ℕ}
    {γ₁ : ∀ i : ℕ, i ≤ L → (t₁.v482225 i ⟶ s₁.v482225 i)}
    {γ₂ : ∀ i : ℕ, i ≤ L → (t₂.v482225 i ⟶ s₂.v482225 i)}
    {φ : ∀ i : ℕ, i ≤ L → (t₁.v482225 i ≅ t₂.v482225 i)}
    (hd : v174324 g t₁ t₂ s₁ s₂ L γ₁ γ₂ φ) :
    ∀ hi : (0 : ℕ) ≤ L,
      γ₁ 0 hi ≫ (s₁.isoZero ≪≫ s₂.isoZero.symm).hom = (φ 0 hi).hom ≫ γ₂ 0 hi := by
  intro hi
  have h1 : γ₁ 0 hi ≫ s₁.isoZero.hom = t₁.isoZero.hom ≫ g := hd.w716004
  have h2 : γ₂ 0 hi ≫ s₂.isoZero.hom = t₂.isoZero.hom ≫ g := hd.w003722
  have h3 : (φ 0 hi).hom ≫ t₂.isoZero.hom = t₁.isoZero.hom := hd.w188641
  have key : (γ₁ 0 hi ≫ (s₁.isoZero ≪≫ s₂.isoZero.symm).hom) ≫ s₂.isoZero.hom
      = ((φ 0 hi).hom ≫ γ₂ 0 hi) ≫ s₂.isoZero.hom := by
    simp only [Iso.trans_hom, Iso.symm_hom, Category.assoc, Iso.inv_hom_id, Category.comp_id]
    rw [h1, h2, ← Category.assoc, h3]
  exact (cancel_mono s₂.isoZero.hom).mp key

def w904131 {g : W ⟶ Y} {t₁ t₂ : w129261 W} {s₁ s₂ : w129261 Y} {L : ℕ}
    {γ₁ : ∀ i : ℕ, i ≤ L → (t₁.v482225 i ⟶ s₁.v482225 i)}
    {γ₂ : ∀ i : ℕ, i ≤ L → (t₂.v482225 i ⟶ s₂.v482225 i)}
    {φ : ∀ i : ℕ, i ≤ L → (t₁.v482225 i ≅ t₂.v482225 i)}
    (hd : v174324 g t₁ t₂ s₁ s₂ L γ₁ γ₂ φ) :
    w592418 t₁ t₂ s₁ s₂ L γ₁ γ₂ φ 0 where
  iso := s₁.isoZero ≪≫ s₂.isoZero.symm
  compat := w926840 hd

theorem w592418.w516976 {g : W ⟶ Y} {t₁ t₂ : w129261 W} {s₁ s₂ : w129261 Y}
    {L : ℕ}
    {γ₁ : ∀ i : ℕ, i ≤ L → (t₁.v482225 i ⟶ s₁.v482225 i)}
    {γ₂ : ∀ i : ℕ, i ≤ L → (t₂.v482225 i ⟶ s₂.v482225 i)}
    {φ : ∀ i : ℕ, i ≤ L → (t₁.v482225 i ≅ t₂.v482225 i)}
    (hd : v174324 g t₁ t₂ s₁ s₂ L γ₁ γ₂ φ) {i : ℕ} (hi : i < L)
    (st : w592418 t₁ t₂ s₁ s₂ L γ₁ γ₂ φ i) :
    (s₂.center i).comap st.iso.hom = s₁.center i := by
  have := hd.w675733 i hi.le
  have := hd.w192141 i hi.le
  refine v311259.w178818 (γ₁ i hi.le) _ _ ?_
  rw [← Scheme.IdealSheafData.comap_comp, st.compat hi.le, Scheme.IdealSheafData.comap_comp,
    ← hd.w306033 i hi, hd.w521679 i hi]
  exact hd.w290438 i hi

theorem w592418.w872312 {g : W ⟶ Y} {t₁ t₂ : w129261 W} {s₁ s₂ : w129261 Y}
    {L : ℕ}
    {γ₁ : ∀ i : ℕ, i ≤ L → (t₁.v482225 i ⟶ s₁.v482225 i)}
    {γ₂ : ∀ i : ℕ, i ≤ L → (t₂.v482225 i ⟶ s₂.v482225 i)}
    {φ : ∀ i : ℕ, i ≤ L → (t₁.v482225 i ≅ t₂.v482225 i)}
    (hd : v174324 g t₁ t₂ s₁ s₂ L γ₁ γ₂ φ) {i : ℕ} (hi : i < L)
    (st : w592418 t₁ t₂ s₁ s₂ L γ₁ γ₂ φ i) :
    ∃ e : s₁.v482225 (i + 1) ≅ s₂.v482225 (i + 1),
      e.hom ≫ s₂.w058096 i ≫ st.iso.inv = s₁.w058096 i := by
  have h2 := (hd.w318478 i hi).w422895 st.iso.symm
  simp only [Iso.symm_hom, Iso.symm_inv] at h2
  rw [w592418.w516976 hd hi st] at h2
  exact (hd.w635022 i hi).w332316 h2

theorem w592418.w504430 {t₁ t₂ : w129261 W} {s₁ s₂ : w129261 Y}
    {L : ℕ}
    {γ₁ : ∀ i : ℕ, i ≤ L → (t₁.v482225 i ⟶ s₁.v482225 i)}
    {γ₂ : ∀ i : ℕ, i ≤ L → (t₂.v482225 i ⟶ s₂.v482225 i)}
    {φ : ∀ i : ℕ, i ≤ L → (t₁.v482225 i ≅ t₂.v482225 i)}
    {i : ℕ} (st : w592418 t₁ t₂ s₁ s₂ L γ₁ γ₂ φ i)
    (e : s₁.v482225 (i + 1) ≅ s₂.v482225 (i + 1))
    (he : e.hom ≫ s₂.w058096 i ≫ st.iso.inv = s₁.w058096 i) :
    e.hom ≫ s₂.w058096 i = s₁.w058096 i ≫ st.iso.hom := by
  rw [← he]
  simp

private def w910638 {A B : ℕ → Scheme.{u}} (x : A 0 ≅ B 0) (i : ℕ) (hi : i ≤ 0) : A i ≅ B i :=
  Eq.mpr (congrArg (fun j : ℕ => (A j ≅ B j)) (Nat.le_zero.mp hi)) x

private theorem w347816 {A B : ℕ → Scheme.{u}} (x : A 0 ≅ B 0) {hi : (0 : ℕ) ≤ 0} :
    w910638 x 0 hi = x := rfl

private def w909730 {A B : ℕ → Scheme.{u}} (N : ℕ) (e : ∀ i : ℕ, i ≤ N → (A i ≅ B i))
    (x : A (N + 1) ≅ B (N + 1)) (i : ℕ) (hi : i ≤ N + 1) : A i ≅ B i :=
  if h : i ≤ N then e i h
  else Eq.mpr (congrArg (fun j : ℕ => (A j ≅ B j))
    (Nat.le_antisymm hi (Nat.not_le.mp h))) x

private theorem w311614 {A B : ℕ → Scheme.{u}} (N : ℕ)
    (e : ∀ i : ℕ, i ≤ N → (A i ≅ B i)) (x : A (N + 1) ≅ B (N + 1)) {i : ℕ} {hi : i ≤ N + 1}
    (h : i ≤ N) : w909730 N e x i hi = e i h := dif_pos h

private theorem w177909 {A B : ℕ → Scheme.{u}} (N : ℕ)
    (e : ∀ i : ℕ, i ≤ N → (A i ≅ B i)) (x : A (N + 1) ≅ B (N + 1)) {hi : N + 1 ≤ N + 1} :
    w909730 N e x (N + 1) hi = x := dif_neg (Nat.not_succ_le_self N)

private theorem w043438 {g : W ⟶ Y} {t₁ t₂ : w129261 W} {s₁ s₂ : w129261 Y} {L : ℕ}
    {γ₁ : ∀ i : ℕ, i ≤ L → (t₁.v482225 i ⟶ s₁.v482225 i)}
    {γ₂ : ∀ i : ℕ, i ≤ L → (t₂.v482225 i ⟶ s₂.v482225 i)}
    {φ : ∀ i : ℕ, i ≤ L → (t₁.v482225 i ≅ t₂.v482225 i)}
    (hd : v174324 g t₁ t₂ s₁ s₂ L γ₁ γ₂ φ) (N : ℕ) :
    ∀ hN : N ≤ L, ∃ e : ∀ i : ℕ, i ≤ N → (s₁.v482225 i ≅ s₂.v482225 i),
      ((e 0 (Nat.zero_le _)).hom ≫ s₂.isoZero.hom = s₁.isoZero.hom) ∧
      (∀ i : ℕ, ∀ hi : i < N,
        (e (i + 1) hi).hom ≫ s₂.w058096 i = s₁.w058096 i ≫ (e i hi.le).hom) ∧
      (∀ i : ℕ, ∀ hi : i ≤ N,
        γ₁ i (hi.trans hN) ≫ (e i hi).hom
          = (φ i (hi.trans hN)).hom ≫ γ₂ i (hi.trans hN)) := by
  induction N with
  | zero =>
    intro hN
    refine ⟨w910638 (A := fun i : ℕ => s₁.v482225 i) (B := fun i : ℕ => s₂.v482225 i)
      (s₁.isoZero ≪≫ s₂.isoZero.symm), ?_, ?_, ?_⟩
    · rw [w347816]
      simp
    · intro i hi
      exact absurd hi (Nat.not_lt_zero i)
    · intro i hi
      obtain rfl : i = 0 := Nat.le_zero.mp hi
      rw [w347816]
      exact w926840 hd (hi.trans hN)
  | succ N ih =>
    intro hN
    have w188591 : N < L := hN
    obtain ⟨e, h0, w740053, hc⟩ := ih w188591.le
    have w729445 : γ₁ N w188591.le ≫ (e N (Nat.le_refl N)).hom
        = (φ N w188591.le).hom ≫ γ₂ N w188591.le := hc N (Nat.le_refl N)
    let st : w592418 t₁ t₂ s₁ s₂ L γ₁ γ₂ φ N :=
      { iso := e N (Nat.le_refl N)
        compat := fun _ => w729445 }
    obtain ⟨x, hx⟩ := w592418.w872312 hd w188591 st
    have w586321 : x.hom ≫ s₂.w058096 N = s₁.w058096 N ≫ (e N (Nat.le_refl N)).hom :=
      w592418.w504430 st x hx
    refine ⟨w909730 (A := fun i : ℕ => s₁.v482225 i) (B := fun i : ℕ => s₂.v482225 i) N e x,
      ?_, ?_, ?_⟩
    · rw [w311614 N e x (Nat.zero_le N)]
      exact h0
    · intro i hi
      rcases Nat.lt_or_ge i N with h | h
      · rw [w311614 N e x (Nat.succ_le_of_lt h), w311614 N e x h.le]
        exact w740053 i h
      · obtain rfl : i = N := Nat.le_antisymm (Nat.lt_succ_iff.mp hi) h
        rw [w177909, w311614 _ _ _ (Nat.le_refl _)]
        exact w586321
    · intro i hi
      rcases Nat.lt_or_ge i (N + 1) with h | h
      · have w999028 : i ≤ N := Nat.lt_succ_iff.mp h
        rw [w311614 N e x w999028]
        exact hc i w999028
      · obtain rfl : i = N + 1 := Nat.le_antisymm hi h
        rw [w177909]
        have ha : (γ₁ (N + 1) w188591 ≫ x.hom) ≫ s₂.w058096 N
            = t₁.w058096 N ≫ (φ N w188591.le).hom ≫ γ₂ N w188591.le := by
          rw [Category.assoc, w586321, ← Category.assoc, (hd.w124875 N w188591).w,
            Category.assoc, w729445]
        have hb : ((φ (N + 1) w188591).hom ≫ γ₂ (N + 1) w188591) ≫ s₂.w058096 N
            = t₁.w058096 N ≫ (φ N w188591.le).hom ≫ γ₂ N w188591.le := by
          rw [Category.assoc, (hd.w753992 N w188591).w, ← Category.assoc,
            hd.w615806 N w188591, Category.assoc]
        have w953038 : (s₂.center N).comap
            (t₁.w058096 N ≫ (φ N w188591.le).hom ≫ γ₂ N w188591.le)
            = (t₁.center N).comap (t₁.w058096 N) := by
          rw [Scheme.IdealSheafData.comap_comp, Scheme.IdealSheafData.comap_comp,
            ← hd.w306033 N w188591, hd.w521679 N w188591]
        have w846563 : w700544 ((s₂.center N).comap
            (t₁.w058096 N ≫ (φ N w188591.le).hom ≫ γ₂ N w188591.le)) := by
          rw [w953038]
          exact (hd.w760140 N w188591).1
        exact (hd.w318478 N w188591).v849161 w846563 ha hb

theorem w095652.v478784 {g : W ⟶ Y} [AlgebraicGeometry.Flat g]
    [AlgebraicGeometry.Surjective g] {t₁ t₂ : w129261 W} {s₁ s₂ : w129261 Y}
    (h₁ : w095652 g t₁ s₁) (h₂ : w095652 g t₂ s₂)
    (he : t₁.v472058 t₂) : s₁.v472058 s₂ := by
  obtain ⟨w680405, σ₁, w800491, w124342, w051328⟩ := h₁
  obtain ⟨w266540, σ₂, w603908, w765308, w890790⟩ := h₂
  obtain ⟨w189400, φ, w018247, w418525, hφc⟩ := he
  have w596599 := w932230 g t₁ s₁ t₁.length σ₁ w800491 w124342
  have hd : v174324 g t₁ t₂ s₁ s₂ t₁.length σ₁
      (fun i hi => σ₂ i (le_of_le_of_eq hi w189400)) φ := by
    refine ⟨fun i hi => s₁.w836267 i (by omega),
      fun i hi => s₂.w836267 i (by omega),
      w051328, fun i hi => w890790 i (by omega),
      fun i hi => (w596599 i hi).1, w124342, fun i hi => w765308 i (by omega),
      w800491, w603908, fun i hi => (w596599 i hi).2,
      fun i hi => t₁.w836267 i hi, hφc, w018247, w418525⟩
  obtain ⟨e, h0, w740053, hc⟩ := w043438 hd t₁.length (Nat.le_refl _)
  refine ⟨by omega, fun i hi => e i (by omega), h0, ?_, ?_⟩
  · intro i hi
    exact w740053 i (by omega)
  · intro i hi
    have w941877 : i < t₁.length := by omega
    exact w592418.w516976 hd w941877
      { iso := e i w941877.le, compat := fun _ => hc i w941877.le }

end w947660

end
