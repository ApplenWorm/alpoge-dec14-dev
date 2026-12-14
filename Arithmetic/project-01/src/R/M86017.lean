import Mathlib
import R.M92452
import R.M30114
import R.M40107
import R.M61719
import R.M98547
import R.M66304
import R.M19847
import R.M27649

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace w947660

private theorem w686170 {S X : Scheme.{u}} (σ : S ⟶ X) :
    w896909 σ (⊤ : S.IdealSheafData) = ⊤ := by
  have hemp : IsEmpty ↥(⊤ : S.IdealSheafData).subscheme := inferInstance
  have hqc : QuasiCompact ((⊤ : S.IdealSheafData).subschemeι ≫ σ) := by
    constructor
    intro U _ _
    convert isCompact_empty
    exact Set.eq_empty_of_isEmpty _
  rw [w630929, ← Scheme.IdealSheafData.support_eq_bot_iff]
  have hs := Scheme.Hom.support_ker ((⊤ : S.IdealSheafData).subschemeι ≫ σ)
  rw [Set.range_eq_empty, closure_empty] at hs
  refine SetLike.coe_injective ?_
  rw [hs]
  simp

private theorem w365700 {S X : Scheme.{u}} (σ : S ⟶ X) [IsClosedImmersion σ]
    (I : S.IdealSheafData) : w896909 σ I = ⊤ ↔ I = ⊤ := by
  constructor
  · intro hI
    have h2 : (w896909 σ I).comap σ = I := w300307 σ I
    rw [hI] at h2
    rw [← h2]
    simp
  · rintro rfl
    exact w686170 σ

private theorem w705744 {Sc : Scheme.{u}} (t : w129261 Sc) {a a' : ℕ} (ha : a = a') :
    eqToHom (congrArg t.v482225 ha) ≫ t.w011900 a' = t.w011900 a := by
  subst ha
  simp

private theorem w112099 {Sc A C : Scheme.{u}} (t : w129261 Sc) {a b a' b' : ℕ}
    (ha : a = a') (hb : b = b') (hab : a ≤ b) (hab' : a' ≤ b')
    (g : C ⟶ t.v482225 b) (f : A ⟶ t.v482225 a) (u : C ⟶ A)
    (H : g ≫ t.v105279 hab = u ≫ f) :
    (g ≫ eqToHom (congrArg t.v482225 hb)) ≫ t.v105279 hab'
      = u ≫ (f ≫ eqToHom (congrArg t.v482225 ha)) := by
  subst ha
  subst hb
  simpa using H

private theorem w639862 {Sc A : Scheme.{u}} (t : w129261 Sc) {a a' : ℕ}
    (ha : a = a') (f : A ⟶ t.v482225 a) (hf : IsClosedImmersion f) :
    IsClosedImmersion (f ≫ eqToHom (congrArg t.v482225 ha)) := by
  subst ha
  simpa using hf

private theorem w754585 {Sc A : Scheme.{u}} (t : w129261 Sc)
    (I : A.IdealSheafData) {a a' : ℕ} (ha : a = a') (f : A ⟶ t.v482225 a)
    (hf : t.center a = w896909 f I) :
    t.center a' = w896909 (f ≫ eqToHom (congrArg t.v482225 ha)) I := by
  subst ha
  simpa using hf

private theorem w655199 {Sc A C : Scheme.{u}} (t : w129261 Sc)
    {a b a' b' : ℕ} (ha : a = a') (hb : b = b') (hab : a ≤ b) (hab' : a' ≤ b')
    (g : C ⟶ t.v482225 b) (f : A ⟶ t.v482225 a)
    (H : g.ker = w138317 (t.v105279 hab) (t.center a) f.ker) :
    (g ≫ eqToHom (congrArg t.v482225 hb)).ker
      = w138317 (t.v105279 hab') (t.center a') (f ≫ eqToHom (congrArg t.v482225 ha)).ker := by
  subst ha
  subst hb
  simpa using H

theorem w620459 {S X : Scheme.{u}} (j : S ⟶ X) [IsClosedImmersion j]
    (B : w129261 S) (t : w129261 X)
    (hN : ∀ i : ℕ, i ≤ t.length → IsLocallyNoetherian (t.v482225 i))
    (h : w974216 j B t) :
    w974216 j B.w284677 t.w284677 := by
  obtain ⟨hlen, σ, hci, h0, hsq, w362383, w441061⟩ := h
  have w789389 : ∀ i : ℕ, i < B.length → (B.center i = ⊤ ↔ t.center i = ⊤) := by
    intro i hi
    have := hci i hi.le
    rw [w362383 i hi]
    exact (w365700 (σ i hi.le) (B.center i)).symm
  have w624436 : B.w728054 = t.w728054 :=
    w129261.w704704 B t hlen w789389
  have w014756 : B.w935166 = t.w935166 :=
    w129261.w792450 B t hlen w789389
  have w596202 : ∀ i : ℕ, B.w728054 i = t.w728054 i := fun i => congrFun w624436 i
  have w127870 : ∀ (a b : ℕ) (hab : a ≤ b) (hb : b ≤ B.length),
      σ b hb ≫ t.v105279 hab = B.v105279 hab ≫ σ a (le_trans hab hb) := by
    intro a b hab
    induction b, hab using Nat.le_induction with
    | base =>
        intro hb
        rw [t.w711817, B.w711817, Category.comp_id, Category.id_comp]
    | succ b hab ih =>
        intro hb
        have hbl : b < B.length := hb
        have e1 : t.w058096 b ≫ t.v105279 hab = t.v105279 (le_trans hab (Nat.le_succ b)) := by
          rw [w129261.w576399]
          exact t.w579160 hab (Nat.le_succ b)
        have e2 : B.w058096 b ≫ B.v105279 hab = B.v105279 (le_trans hab (Nat.le_succ b)) := by
          rw [w129261.w576399]
          exact B.w579160 hab (Nat.le_succ b)
        rw [← e1, ← Category.assoc, hsq b hbl, Category.assoc, ih hbl.le, ← Category.assoc, e2]
  have w173505 : ∀ (i : ℕ) (hi : i ≤ B.length),
      σ i hi ≫ t.w011900 i = B.w011900 i ≫ j := by
    intro i hi
    have hd := w127870 0 i (Nat.zero_le i) hi
    rw [w129261.w521459, w129261.w521459, ← Category.assoc (σ i hi), hd]
    simp only [Category.assoc, h0]
  have key : ∀ (a c : ℕ) (hac : a + 1 ≤ c), (∀ d : ℕ, a + 1 ≤ d → d < c → t.center d = ⊤) →
      ∀ (hc : c ≤ B.length) (ha : a < B.length),
      (σ c hc).ker
        = w138317 (t.v105279 (Nat.le_of_succ_le hac)) (t.center a) (σ a ha.le).ker := by
    intro a c hac
    induction c, hac using Nat.le_induction with
    | base =>
        intro _ hc ha
        have hk := w441061 a ha
        rw [w129261.w576399] at hk
        exact hk
    | succ c hac ih =>
        intro htop hc ha
        have w005232 : c < B.length := hc
        have hc' : c ≤ B.length := le_of_lt w005232
        have w546679 : ∀ d : ℕ, a + 1 ≤ d → d < c → t.center d = ⊤ :=
          fun d w110546 w469865 => htop d w110546 (Nat.lt_succ_of_lt w469865)
        have w072857 : t.center c = ⊤ := htop c hac (Nat.lt_succ_self c)
        have : IsLocallyNoetherian (t.v482225 c) := hN c (by omega)
        have : IsLocallyNoetherian (t.v482225 (c + 1)) := hN (c + 1) (by omega)
        have w595052 := ih w546679 hc' ha
        have hk := w441061 c w005232
        rw [w072857, w138360 (t.w058096 c) ((σ c w005232.le).ker), w595052] at hk
        have hiso : IsIso (t.w058096 c) := by
          have hB := t.w836267 c (by omega)
          rw [w072857] at hB
          exact hB.w468931
        have hbl : w718279 (t.v105279 (Nat.le_of_succ_le hac)) (t.center a) := by
          have : IsIso (t.v105279 hac) := t.w539392 hac (by omega) w546679
          have hB : w718279 (t.w058096 a) (t.center a) := t.w836267 a (by omega)
          have hcomp := hB.w361433 (asIso (t.v105279 hac))
          have heq2 : (asIso (t.v105279 hac)).hom ≫ t.w058096 a
              = t.v105279 (Nat.le_of_succ_le hac) := by
            rw [w129261.w576399]
            exact t.w579160 (Nat.le_succ a) hac
          rw [heq2] at hcomp
          exact hcomp
        have heq : t.w058096 c ≫ t.v105279 (Nat.le_of_succ_le hac)
            = t.v105279 (Nat.le_of_succ_le (le_trans hac (Nat.le_succ c))) := by
          rw [w129261.w576399]
          exact t.w579160 (Nat.le_of_succ_le hac) (Nat.le_succ c)
        rw [hk, ← w625578 (t.w058096 c) (t.v105279 (Nat.le_of_succ_le hac))
          (t.center a) ((σ a ha.le).ker) hbl, heq]
  have h1 : ∀ (i : ℕ) (hi : i ≤ B.w935166),
      IsClosedImmersion (σ (B.w728054 i) (B.w048164 hi) ≫
        eqToHom (congrArg t.v482225 (w596202 i))) := by
    intro i hi
    exact w639862 t (w596202 i) _ (hci _ _)
  have h2 : (σ (B.w728054 0) (B.w048164 (Nat.zero_le B.w935166)) ≫
      eqToHom (congrArg t.v482225 (w596202 0))) ≫ t.w284677.isoZero.hom
      = B.w284677.isoZero.hom ≫ j := by
    simp only [w129261.w484648, w129261.w147530]
    rw [Category.assoc, w705744 t (w596202 0)]
    exact w173505 (B.w728054 0) (B.w048164 (Nat.zero_le B.w935166))
  have h3 : ∀ (i : ℕ) (hi : i < B.w935166),
      (σ (B.w728054 (i + 1)) (B.w048164 hi) ≫
          eqToHom (congrArg t.v482225 (w596202 (i + 1)))) ≫ t.w284677.w058096 i
        = B.w284677.w058096 i ≫
          (σ (B.w728054 i) (B.w048164 (le_of_lt hi)) ≫
            eqToHom (congrArg t.v482225 (w596202 i))) := by
    intro i hi
    simp only [w129261.w402886]
    exact w112099 t (w596202 i) (w596202 (i + 1))
      (B.w568717 (Nat.le_succ i) : B.w728054 i ≤ B.w728054 (i + 1))
      (t.w568717 (Nat.le_succ i) : t.w728054 i ≤ t.w728054 (i + 1)) _ _ _
      (w127870 (B.w728054 i) (B.w728054 (i + 1))
        (B.w568717 (Nat.le_succ i) : B.w728054 i ≤ B.w728054 (i + 1))
        (B.w048164 hi))
  have h4 : ∀ (i : ℕ) (hi : i < B.w935166),
      t.w284677.center i = w896909 (σ (B.w728054 i) (B.w048164 (le_of_lt hi)) ≫
        eqToHom (congrArg t.v482225 (w596202 i))) (B.w284677.center i) := by
    intro i hi
    simp only [w129261.w513062]
    exact w754585 t (B.center (B.w728054 i)) (w596202 i) _
      (w362383 (B.w728054 i) (B.w530093 hi))
  have h5 : ∀ (i : ℕ) (hi : i < B.w935166),
      (σ (B.w728054 (i + 1)) (B.w048164 hi) ≫
          eqToHom (congrArg t.v482225 (w596202 (i + 1)))).ker
        = w138317 (t.w284677.w058096 i) (t.w284677.center i)
          (σ (B.w728054 i) (B.w048164 (le_of_lt hi)) ≫
            eqToHom (congrArg t.v482225 (w596202 i))).ker := by
    intro i hi
    have w028874 : ∀ d : ℕ, B.w728054 i + 1 ≤ d → d < B.w728054 (i + 1) → t.center d = ⊤ := by
      intro d w110546 w469865
      have w225579 : d < B.length := lt_of_lt_of_le w469865 (B.w048164 hi)
      exact (w789389 d w225579).1 (B.w443915 (Nat.lt_of_succ_le w110546) w469865)
    simp only [w129261.w402886, w129261.w513062]
    exact w655199 t (w596202 i) (w596202 (i + 1))
      (B.w568717 (Nat.le_succ i))
      (t.w568717 (Nat.le_succ i)) _ _
      (key (B.w728054 i) (B.w728054 (i + 1)) (B.w646024 i) w028874
        (B.w048164 hi) (B.w530093 hi))
  exact ⟨w014756, fun i hi => σ (B.w728054 i) (B.w048164 hi) ≫
    eqToHom (congrArg t.v482225 (w596202 i)), h1, h2, h3, h4, h5⟩

end w947660
