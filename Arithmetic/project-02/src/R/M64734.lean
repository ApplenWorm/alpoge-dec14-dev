import Mathlib
import R.M30114
import R.M61719
import R.M98547
import R.M40628
import R.M19847
import R.M95276
import R.M27649

universe u

open CategoryTheory AlgebraicGeometry

namespace w947660

namespace w129261

private theorem w205600 {X' X : Scheme.{u}} (t : w129261 X')
    (s : w129261 X) (hlen : t.length = s.length)
    (w362383 : ∀ i : ℕ, i < s.length → (t.center i = ⊤ ↔ s.center i = ⊤)) (a : ℕ) :
    t.v819118 a ≤ s.v819118 a := by
  refine t.w674453 (s.w604977 a) ?_
  rcases s.w411124 a with hd | hd
  · by_cases hlt : s.v819118 a < s.length
    · exact Or.inl fun hc => hd ((w362383 _ hlt).mp hc)
    · exact Or.inr (by omega)
  · exact Or.inr (by omega)

theorem w613274 {X' X : Scheme.{u}} (t : w129261 X') (s : w129261 X)
    (hlen : t.length = s.length)
    (w362383 : ∀ i : ℕ, i < s.length → (t.center i = ⊤ ↔ s.center i = ⊤)) (a : ℕ) :
    t.v819118 a = s.v819118 a :=
  le_antisymm (w205600 t s hlen w362383 a)
    (w205600 s t hlen.symm (fun i hi => (w362383 i (by omega)).symm) a)

theorem w205245 {X' X : Scheme.{u}} (t : w129261 X') (s : w129261 X)
    (hlen : t.length = s.length)
    (w362383 : ∀ i : ℕ, i < s.length → (t.center i = ⊤ ↔ s.center i = ⊤)) (j : ℕ) :
    t.w728054 j = s.w728054 j := by
  induction j with
  | zero =>
      rw [w253071, w253071]
      exact w613274 t s hlen w362383 0
  | succ j ih =>
      rw [w424783, w424783, ih]
      exact w613274 t s hlen w362383 _

private theorem w876074 {X' X : Scheme.{u}} (t : w129261 X')
    (s : w129261 X) (hlen : t.length = s.length)
    (w362383 : ∀ i : ℕ, i < s.length → (t.center i = ⊤ ↔ s.center i = ⊤)) :
    t.w935166 ≤ s.w935166 := by
  by_contra hc
  push Not at hc
  have h1 : t.w728054 s.w935166 < t.length := t.w530093 hc
  have h2 : s.w728054 s.w935166 = s.length := s.w273661
  have h3 := w205245 t s hlen w362383 s.w935166
  omega

theorem w518238 {X' X : Scheme.{u}} (t : w129261 X') (s : w129261 X)
    (hlen : t.length = s.length)
    (w362383 : ∀ i : ℕ, i < s.length → (t.center i = ⊤ ↔ s.center i = ⊤)) :
    t.w935166 = s.w935166 :=
  le_antisymm (w876074 t s hlen w362383)
    (w876074 s t hlen.symm (fun i hi => (w362383 i (by omega)).symm))

private theorem w089646 {X : Scheme.{u}} (s : w129261 X) {a b : ℕ} (h : a ≤ b)
    (h' : a = b) : s.v105279 h = eqToHom (congrArg s.v482225 h'.symm) := by
  subst h'
  rw [s.w711817 h, eqToHom_refl]

private theorem w272128 {X : Scheme.{u}} (s : w129261 X) {a b a' b' : ℕ}
    (ha : a = a') (hb : b = b') (h : a ≤ b) (h' : a' ≤ b') :
    eqToHom (congrArg s.v482225 hb) ≫ s.v105279 h' = s.v105279 h ≫ eqToHom (congrArg s.v482225 ha) := by
  subst ha
  subst hb
  rw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]

private theorem w705744 {X : Scheme.{u}} (s : w129261 X) {a b : ℕ} (h : a = b) :
    eqToHom (congrArg s.v482225 h) ≫ s.w011900 b = s.w011900 a := by
  subst h
  rw [eqToHom_refl, Category.id_comp]

private theorem w679751 {X : Scheme.{u}} (s : w129261 X) {a b : ℕ} (h : a = b) :
    (s.center b).comap (eqToHom (congrArg s.v482225 h)) = s.center a := by
  subst h
  simp

theorem w006192 {X : Scheme.{u}} (t : w129261 X)
    (h : ∀ i : ℕ, i < t.length → t.center i ≠ ⊤) : t.w284677.v472058 t := by
  have hnext : ∀ a : ℕ, t.v819118 a = a := by
    intro a
    refine le_antisymm (t.w674453 le_rfl ?_) (t.w604977 a)
    by_cases ha : a < t.length
    · exact Or.inl (h a ha)
    · exact Or.inr (by omega)
  have w596202 : ∀ j : ℕ, t.w728054 j = j := by
    intro j
    induction j with
    | zero => rw [t.w253071, hnext]
    | succ j ih => rw [t.w424783, hnext, ih]
  have w014756 : t.w284677.length = t.length := by
    have h2 := t.w273661
    rw [w596202] at h2
    exact h2
  have h1 : (eqToIso (congrArg t.v482225 (w596202 0))).hom ≫ t.isoZero.hom = t.w284677.isoZero.hom := by
    rw [t.w484648, t.w147530, t.w521459,
      t.w089646 _ (w596202 0).symm]
    rfl
  have h2 : ∀ i : ℕ, i < t.w284677.length →
      (eqToIso (congrArg t.v482225 (w596202 (i + 1)))).hom ≫ t.w058096 i
        = t.w284677.w058096 i ≫ (eqToIso (congrArg t.v482225 (w596202 i))).hom := by
    intro i _
    rw [t.w402886, t.w576399]
    exact t.w272128 (w596202 i) (w596202 (i + 1)) _ _
  have h3 : ∀ i : ℕ, i < t.w284677.length →
      (t.center i).comap (eqToIso (congrArg t.v482225 (w596202 i))).hom = t.w284677.center i := by
    intro i _
    exact t.w679751 (w596202 i)
  unfold w129261.v472058
  exact ⟨w014756, fun i _ => eqToIso (congrArg t.v482225 (w596202 i)), h1, h2, h3⟩

theorem w361530 {X : Scheme.{u}} (t : w129261 X) :
    t.w284677.w284677.v472058 t.w284677 :=
  t.w284677.w006192 (fun _ hi => t.w604245 hi)

end w129261

private theorem w009342 {P Y X Z X' Z' : Scheme.{u}}
    {fst : P ⟶ X} {snd : P ⟶ Y} {f : X ⟶ Z} {g : Y ⟶ Z}
    (h : IsPullback fst snd f g) (hX : X = X') (w512847 : Z = Z') {f' : X' ⟶ Z'}
    (hf : eqToHom hX ≫ f' = f ≫ eqToHom w512847) :
    IsPullback (fst ≫ eqToHom hX) snd f' (g ≫ eqToHom w512847) := by
  subst hX
  subst w512847
  simp only [eqToHom_refl, Category.comp_id, Category.id_comp] at hf ⊢
  rw [hf]
  exact h

private theorem w113186 {X' X : Scheme.{u}} (t : w129261 X')
    (s : w129261 X) {a b : ℕ} (hab : a = b) (f : t.v482225 a ⟶ s.v482225 a)
    (hf : t.center a = (s.center a).comap f) :
    t.center a = (s.center b).comap (f ≫ eqToHom (congrArg s.v482225 hab)) := by
  subst hab
  simp only [eqToHom_refl, Category.comp_id]
  exact hf

theorem w095652.w284677 {X' X : Scheme.{u}} {g : X' ⟶ X}
    [AlgebraicGeometry.Surjective g] {t : w129261 X'} {s : w129261 X}
    (h : w095652 g t s) :
    w095652 g t.w284677 s.w284677 := by
  have hiff : ∀ i : ℕ, i < s.length → (t.center i = ⊤ ↔ s.center i = ⊤) :=
    fun i hi => h.v173391 i hi
  have hlen : t.length = s.length := h.v563265
  have w596202 : ∀ j : ℕ, t.w728054 j = s.w728054 j := w129261.w205245 t s hlen hiff
  have w014756 : t.w935166 = s.w935166 := w129261.w518238 t s hlen hiff
  unfold w095652 at h ⊢
  obtain ⟨-, σ, w579418, w424931, w362383⟩ := h
  have w173505 := w232367 g t s t.length σ w579418 w424931
  have w127870 := w677716 t s t.length σ w424931
  have h1 : (σ (t.w728054 0) (t.w048164 (Nat.zero_le _)) ≫
        eqToHom (congrArg s.v482225 (w596202 0))) ≫ s.w284677.isoZero.hom
      = t.w284677.isoZero.hom ≫ g := by
    rw [s.w484648, t.w484648, s.w147530, t.w147530,
      Category.assoc, w129261.w705744 s (w596202 0)]
    exact (w173505 (t.w728054 0) (t.w048164 (Nat.zero_le _))).w
  have h2 : ∀ j : ℕ, ∀ hj : j < t.w284677.length,
      IsPullback
        (σ (t.w728054 (j + 1)) (t.w048164 hj) ≫
          eqToHom (congrArg s.v482225 (w596202 (j + 1))))
        (t.w284677.w058096 j) (s.w284677.w058096 j)
        (σ (t.w728054 j) (t.w048164 (le_of_lt hj)) ≫
          eqToHom (congrArg s.v482225 (w596202 j))) := by
    intro j hj
    rw [t.w402886, s.w402886]
    exact w009342
      (w127870 (t.w728054 j) (t.w728054 (j + 1)) (t.w568717 (Nat.le_succ j))
        (t.w048164 hj))
      (congrArg s.v482225 (w596202 (j + 1))) (congrArg s.v482225 (w596202 j))
      (w129261.w272128 s (w596202 j) (w596202 (j + 1))
        (t.w568717 (Nat.le_succ j)) (s.w568717 (Nat.le_succ j)))
  have h3 : ∀ j : ℕ, ∀ hj : j < t.w284677.length,
      t.w284677.center j = (s.w284677.center j).comap
        (σ (t.w728054 j) (t.w048164 (le_of_lt hj)) ≫
          eqToHom (congrArg s.v482225 (w596202 j))) := by
    intro j hj
    exact w113186 t s (w596202 j)
      (σ (t.w728054 j) (t.w048164 (le_of_lt hj)))
      (w362383 (t.w728054 j) (t.w530093 hj))
  exact ⟨w014756, fun j hj => σ (t.w728054 j) (t.w048164 hj) ≫
    eqToHom (congrArg s.v482225 (w596202 j)), h1, h2, h3⟩

private theorem w281300 {X : Scheme.{u}} {B B' : w129261 X}
    (h : B.v472058 B') : w095652 (𝟙 X) B B' := by
  unfold w129261.v472058 at h
  unfold w095652
  obtain ⟨hlen, e, w579418, w424931, w362383⟩ := h
  refine ⟨hlen, fun i hi => (e i hi).hom, ?_, ?_, ?_⟩
  · rw [Category.comp_id]
    exact w579418
  · intro i hi
    exact IsPullback.of_horiz_isIso ⟨w424931 i hi⟩
  · intro i hi
    exact (w362383 i hi).symm

theorem w129261.v472058.w284677 {X : Scheme.{u}} {t₁ t₂ : w129261 X}
    (h : t₁.v472058 t₂) : t₁.w284677.v472058 t₂.w284677 :=
  ((w281300 h).w284677).v633342
    (w281300 (w129261.w151141 t₂.w284677))

end w947660
