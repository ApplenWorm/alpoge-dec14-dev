import Mathlib
import R.M61719
import R.M98547
import R.M04576
import R.M19847
import R.M27649

universe u

open CategoryTheory AlgebraicGeometry CategoryTheory.Limits

noncomputable section

namespace w947660

private theorem w090586 (L L' : ℕ) (r : ℕ → ℕ)
    (h1 : ∀ i, i < L' → r i < L)
    (h2 : ∀ i j, j ≤ L' → i < j → r i < r j)
    (h3 : r L' = L)
    (hsurj : ∀ i, i < L → ∃ j, j < L' ∧ r j = i) :
    ∀ i, i ≤ L' → r i = i := by
  have hA : ∀ i, i ≤ L' → i ≤ r i := by
    intro i
    induction i with
    | zero => intro _; exact Nat.zero_le _
    | succ n ih =>
      intro hn
      have w424931 := h2 n (n + 1) hn (Nat.lt_succ_self n)
      have w405475 := ih (Nat.le_of_succ_le hn)
      omega
  have key : ∀ i, (∀ j, j < i → j ≤ L' → r j ≤ j) → i ≤ L' → r i ≤ i := by
    intro i ih hi
    by_contra hcon
    have hlt : i < r i := by omega
    have hle : r i ≤ L := by
      rcases Nat.lt_or_ge i L' with hc | hc
      · exact le_of_lt (h1 i hc)
      · have w214820 : i = L' := le_antisymm hi hc
        subst w214820
        exact le_of_eq h3
    obtain ⟨j, w005394, hrj⟩ := hsurj i (by omega)
    have w061180 : j ≤ r j := hA j (le_of_lt w005394)
    rcases Nat.lt_or_ge j i with hji | hji
    · have hij := ih j hji (le_of_lt w005394)
      omega
    · have w214820 : j = i := by omega
      subst w214820
      omega
  have hB' : ∀ n i, i ≤ n → i ≤ L' → r i ≤ i := by
    intro n
    induction n with
    | zero =>
      intro i hi w935669
      exact key i (fun j hj _ => by omega) w935669
    | succ n ih =>
      intro i hi w935669
      exact key i (fun j _ w005394 => ih j (by omega) w005394) w935669
  intro i hi
  exact le_antisymm (hB' i i le_rfl hi) (hA i hi)

private theorem w412119 {X X' : Scheme.{u}} (s : w129261 X)
    (φ : X' ⟶ X) (i j j' : ℕ) (hj : j = i) (hj' : j' = i + 1) (hjj' : j ≤ j')
    (hij : i ≤ j) (hij' : i + 1 ≤ j') :
    IsPullback (pullback.snd φ (s.w011900 j') ≫ s.v105279 hij')
      (s.v890150 φ hjj') (s.w058096 i)
      (pullback.snd φ (s.w011900 j) ≫ s.v105279 hij) := by
  subst hj
  subst hj'
  simp only [w129261.w841421, Category.comp_id]
  exact s.w549023 φ _

private theorem w988313 {X W V : Scheme.{u}} (s : w129261 X) {i j : ℕ}
    (hij : i ≤ j) (hji : j = i) (f : W ⟶ V) (g : V ⟶ s.v482225 j) :
    (s.center j).comap (f ≫ g) = (s.center i).comap (f ≫ g ≫ s.v105279 hij) := by
  subst hji
  rw [w129261.w841421, Category.comp_id]

private theorem w230347 {Y : Scheme.{u}} (I : Y.IdealSheafData) (h : I ≠ ⊤) :
    ((I.support : Set ↥Y)).Nonempty := by
  rw [Set.nonempty_iff_ne_empty]
  intro he
  apply h
  have hbot : I.support = ⊥ := SetLike.ext' (by rw [he]; rfl)
  exact (Scheme.IdealSheafData.support_eq_bot_iff I).mp hbot

theorem w585873 {X X' : Scheme.{u}} (φ : X' ⟶ X) (s : w129261 X)
    (w713276 : ∀ i : ℕ, i < s.length → (((s.center i).support : Set ↥(s.v482225 i))).Nonempty)
    (w086314 : ∀ i : ℕ, i < s.length → ∀ x ∈ ((s.center i).support : Set ↥(s.v482225 i)),
      (s.w011900 i).base x ∈ Set.range (⇑φ.base)) :
    ∀ i : ℕ, i < s.length →
      ((((s.center i).comap (pullback.snd φ (s.w011900 i))).support :
        Set ↥(pullback φ (s.w011900 i)))).Nonempty := by
  intro i hi
  obtain ⟨x, hx⟩ := w713276 i hi
  obtain ⟨y, hy⟩ := w086314 i hi x hx
  obtain ⟨z, w922698, hz2⟩ :=
    Scheme.Pullback.exists_preimage_pullback (f := φ) (g := s.w011900 i) y x hy
  refine ⟨z, ?_⟩
  have hmem : (pullback.snd φ (s.w011900 i)) z ∈ ((s.center i).support : Set ↥(s.v482225 i)) := by
    rw [hz2]; exact hx
  rw [Scheme.IdealSheafData.support_comap]
  exact hmem

theorem w543961.v563265 {X X' : Scheme.{u}} {φ : X' ⟶ X} {s' : w129261 X'}
    {s : w129261 X} (h : w543961 φ s' s)
    (w309297 : ∀ i : ℕ, i < s.length →
      ((((s.center i).comap (pullback.snd φ (s.w011900 i))).support :
        Set ↥(pullback φ (s.w011900 i)))).Nonempty) :
    s'.length = s.length := by
  obtain ⟨r, _, h1, h2, h3, h4, _, _, _⟩ := h
  have hsurj : ∀ i, i < s.length → ∃ j, j < s'.length ∧ r j = i := by
    intro i hi
    obtain ⟨x, hx⟩ := w309297 i hi
    exact (h4 i hi).mp ⟨x, hx⟩
  have w759487 := w090586 s.length s'.length r h1 h2 h3 hsurj
  have hfin := w759487 s'.length le_rfl
  omega

theorem w543961.w414253 {X X' : Scheme.{u}} {φ : X' ⟶ X} {s' : w129261 X'}
    {s : w129261 X} (h : w543961 φ s' s)
    (w309297 : ∀ i : ℕ, i < s.length →
      ((((s.center i).comap (pullback.snd φ (s.w011900 i))).support :
        Set ↥(pullback φ (s.w011900 i)))).Nonempty) :
    w095652 φ s' s := by
  obtain ⟨r, e, h1, h2, h3, h4, h5, w911673, h7⟩ := h
  have hsurj : ∀ i, i < s.length → ∃ j, j < s'.length ∧ r j = i := by
    intro i hi
    obtain ⟨x, hx⟩ := w309297 i hi
    exact (h4 i hi).mp ⟨x, hx⟩
  have w759487 : ∀ i, i ≤ s'.length → r i = i :=
    w090586 s.length s'.length r h1 h2 h3 hsurj
  have hlen : s'.length = s.length := by
    have hfin := w759487 s'.length le_rfl
    omega
  refine ⟨hlen, fun i hi => (e i hi).hom ≫ pullback.snd φ (s.w011900 (r i)) ≫
      s.v105279 (le_of_eq (w759487 i hi).symm), ?_, ?_, ?_⟩
  · have h0 := h5 0 (Nat.zero_le s'.length)
    simp only [Category.assoc]
    rw [← s.w019596, s.w258410, ← pullback.condition,
      ← Category.assoc, h0, s'.w019596]
  · intro i hi
    have w986051 : i ≤ s'.length := le_of_lt hi
    have hi1 : i + 1 ≤ s'.length := hi
    have w858070 : r i ≤ r (i + 1) := le_of_lt (h2 i (i + 1) hi1 (Nat.lt_succ_self i))
    have w955569 : IsPullback (e (i + 1) hi).hom (s'.w058096 i) (s.v890150 φ w858070)
        (e i w986051).hom := by
      refine IsPullback.of_horiz_isIso ⟨?_⟩
      exact (w911673 i hi w858070).symm
    have w098041 : IsPullback
        (pullback.snd φ (s.w011900 (r (i + 1))) ≫ s.v105279 (le_of_eq (w759487 (i + 1) hi1).symm))
        (s.v890150 φ w858070) (s.w058096 i)
        (pullback.snd φ (s.w011900 (r i)) ≫ s.v105279 (le_of_eq (w759487 i w986051).symm)) :=
      w412119 s φ i (r i) (r (i + 1)) (w759487 i w986051) (w759487 (i + 1) hi1) w858070
        (le_of_eq (w759487 i w986051).symm) (le_of_eq (w759487 (i + 1) hi1).symm)
    exact w955569.paste_horiz w098041
  · intro i hi
    have w986051 : i ≤ s'.length := le_of_lt hi
    rw [h7 i hi]
    exact w988313 s (le_of_eq (w759487 i w986051).symm) (w759487 i w986051) (e i w986051).hom
      (pullback.snd φ (s.w011900 (r i)))

theorem w543961.w737842 {X X' : Scheme.{u}} {φ : X' ⟶ X}
    [AlgebraicGeometry.Surjective φ] {s' : w129261 X'} {s : w129261 X}
    (h : w543961 φ s' s) (hc : ∀ i : ℕ, i < s.length → s.center i ≠ ⊤) :
    s'.length = s.length := by
  refine h.v563265 ?_
  refine w585873 φ s
    (fun i hi => w230347 (s.center i) (hc i hi)) ?_
  intro i _ x _
  exact φ.surjective _

theorem w543961.w690804 {X X' : Scheme.{u}} {φ : X' ⟶ X}
    [AlgebraicGeometry.Surjective φ] {s' : w129261 X'} {s : w129261 X}
    (h : w543961 φ s' s) (hc : ∀ i : ℕ, i < s.length → s.center i ≠ ⊤) :
    w095652 φ s' s := by
  refine h.w414253 ?_
  refine w585873 φ s
    (fun i hi => w230347 (s.center i) (hc i hi)) ?_
  intro i _ x _
  exact φ.surjective _

end w947660
