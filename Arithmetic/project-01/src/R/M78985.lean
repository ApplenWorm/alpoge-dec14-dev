import Mathlib
import R.M61719
import R.M98547
import R.M19847
import R.M27649

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace w947660

private theorem w197434 {X' : Scheme.{u}} {s' s'' : w129261 X'}
    (ε : ∀ i : ℕ, i ≤ s'.length → (s'.v482225 i ≅ s''.v482225 i))
    (h0 : (ε 0 (Nat.zero_le _)).hom ≫ s''.isoZero.hom = s'.isoZero.hom)
    (hst : ∀ i : ℕ, ∀ hi : i < s'.length,
      (ε (i + 1) hi).hom ≫ s''.w058096 i = s'.w058096 i ≫ (ε i hi.le).hom) :
    ∀ i : ℕ, ∀ hi : i ≤ s'.length, (ε i hi).hom ≫ s''.w011900 i = s'.w011900 i := by
  intro i
  induction i with
  | zero =>
    intro hi
    rw [s''.w019596, s'.w019596]
    exact h0
  | succ n ih =>
    intro hi
    rw [s''.w877406 n, s'.w877406 n, ← Category.assoc,
      hst n hi, Category.assoc, ih (Nat.le_of_succ_le hi)]

private def w513650 {X X' : Scheme.{u}} (φ : X' ⟶ X) (s : w129261 X) {a b : ℕ}
    (h : a = b) :
    Limits.pullback φ (s.w011900 a) ≅ Limits.pullback φ (s.w011900 b) :=
  eqToIso (by rw [h])

private theorem w873518 {X X' : Scheme.{u}} (φ : X' ⟶ X) (s : w129261 X)
    {a b : ℕ} (h : a = b) :
    (w513650 φ s h).hom ≫ Limits.pullback.fst φ (s.w011900 b)
      = Limits.pullback.fst φ (s.w011900 a) := by
  subst h
  simp [w513650]

private theorem w886430 {X X' : Scheme.{u}} (φ : X' ⟶ X)
    (s : w129261 X) {a b a' b' : ℕ} (ha : a = a') (hb : b = b') (hab : a ≤ b) (hab' : a' ≤ b') :
    (w513650 φ s hb).hom ≫ s.v890150 φ hab'
      = s.v890150 φ hab ≫ (w513650 φ s ha).hom := by
  subst ha
  subst hb
  have hpr : hab = hab' := rfl
  subst hpr
  simp [w513650]

private theorem w529192 {X X' : Scheme.{u}} (φ : X' ⟶ X) (s : w129261 X) {a b : ℕ}
    (h : a = b) {W : Scheme.{u}} (g : W ⟶ Limits.pullback φ (s.w011900 a)) :
    (s.center b).comap (g ≫ (w513650 φ s h).hom ≫ Limits.pullback.snd φ (s.w011900 b))
      = (s.center a).comap (g ≫ Limits.pullback.snd φ (s.w011900 a)) := by
  subst h
  simp [w513650]

private theorem w663609 {n m L : ℕ} {r q : ℕ → ℕ} {P : ℕ → Prop}
    (w367731 : ∀ i j : ℕ, j ≤ n → i < j → r i < r j)
    (w094685 : ∀ i, i < m → q i < L)
    (w423175 : ∀ i j : ℕ, j ≤ m → i < j → q i < q j)
    (w807921 : ∀ i, i < L → (P i ↔ ∃ j, j < n ∧ r j = i))
    (hq4 : ∀ i, i < L → (P i ↔ ∃ j, j < m ∧ q j = i)) :
    ∀ i, i < n → i < m → r i ≤ q i := by
  have main : ∀ k i : ℕ, i < k → i < n → i < m → r i ≤ q i := by
    intro k
    induction k with
    | zero => intro i hik; exact absurd hik (Nat.not_lt_zero i)
    | succ k ih =>
      intro i hik w660186 w588651
      by_contra hcon
      push Not at hcon
      have w017274 : q i < L := w094685 i w588651
      obtain ⟨j, hjn, hj⟩ := (w807921 (q i) w017274).mp ((hq4 (q i) w017274).mpr ⟨i, w588651, rfl⟩)
      have hji : j < i := by
        by_contra hc
        push Not at hc
        rcases Nat.eq_or_lt_of_le hc with h' | h'
        · rw [← h'] at hj
          omega
        · have hlt := w367731 i j hjn.le h'
          omega
      have h1 : r j ≤ q j := ih j (by omega) (by omega) (by omega)
      have h2 : q j < q i := w423175 j i w588651.le hji
      omega
  intro i w660186 w588651
  exact main (i + 1) i (Nat.lt_succ_self i) w660186 w588651

private theorem w347664 {n m L : ℕ} {r q : ℕ → ℕ} {P : ℕ → Prop}
    (hr1 : ∀ i, i < n → r i < L)
    (w367731 : ∀ i j : ℕ, j ≤ n → i < j → r i < r j)
    (hrn : r n = L)
    (w807921 : ∀ i, i < L → (P i ↔ ∃ j, j < n ∧ r j = i))
    (w094685 : ∀ i, i < m → q i < L)
    (w423175 : ∀ i j : ℕ, j ≤ m → i < j → q i < q j)
    (hqm : q m = L)
    (hq4 : ∀ i, i < L → (P i ↔ ∃ j, j < m ∧ q j = i)) :
    n = m ∧ ∀ i, i ≤ n → r i = q i := by
  have w389279 := w663609 w367731 w094685 w423175 w807921 hq4
  have w872992 := w663609 w423175 hr1 w367731 hq4 w807921
  have heq : ∀ i, i < n → i < m → r i = q i := fun i h1 h2 =>
    le_antisymm (w389279 i h1 h2) (w872992 i h2 h1)
  have hnm : n = m := by
    rcases lt_trichotomy n m with hlt | w161471 | hgt
    · exfalso
      have w516914 : q n < L := w094685 n hlt
      obtain ⟨j, hjn, hj⟩ := (w807921 (q n) w516914).mp ((hq4 (q n) w516914).mpr ⟨n, hlt, rfl⟩)
      have ha : r j = q j := heq j hjn (hjn.trans hlt)
      have hb : q j < q n := w423175 j n hlt.le hjn
      omega
    · exact w161471
    · exfalso
      have hrm : r m < L := hr1 m hgt
      obtain ⟨j, hjm, hj⟩ := (hq4 (r m) hrm).mp ((w807921 (r m) hrm).mpr ⟨m, hgt, rfl⟩)
      have ha : r j = q j := heq j (hjm.trans hgt) hjm
      have hb : r j < r m := w367731 j m hgt.le hjm
      omega
  refine ⟨hnm, ?_⟩
  intro i hi
  rcases Nat.eq_or_lt_of_le hi with h | h
  · rw [h, hrn, hnm, hqm]
  · exact heq i h (by omega)

namespace w543961

theorem v230986 {X X' : Scheme.{u}} {φ : X' ⟶ X} {s : w129261 X} {s' s'' : w129261 X'}
    (h : w543961 φ s' s) (e : s'.v472058 s'') : w543961 φ s'' s := by
  obtain ⟨r, E, hr1, w367731, w347094, w807921, hfst, w181892, w362383⟩ := h
  obtain ⟨hlen, ε, h0, hst, hc⟩ := e
  have w005232 : ∀ i : ℕ, i ≤ s''.length → i ≤ s'.length := fun i hi => le_of_le_of_eq hi hlen.symm
  have w754823 : ∀ i : ℕ, i < s''.length → i < s'.length := fun i hi => lt_of_lt_of_eq hi hlen.symm
  have hSM := w197434 ε h0 hst
  refine ⟨r, fun i hi => (ε i (w005232 i hi)).symm ≪≫ E i (w005232 i hi),
    fun i hi => hr1 i (w754823 i hi), fun i j hj hij => w367731 i j (w005232 j hj) hij,
    ?_, ?_, ?_, ?_, ?_⟩
  · rw [← hlen]; exact w347094
  · intro i hi
    rw [w807921 i hi, hlen]
  · intro i hi
    simp only [Iso.trans_hom, Iso.symm_hom, Category.assoc, hfst i (w005232 i hi)]
    rw [← hSM i (w005232 i hi)]
    simp
  · intro i hi hr
    have h1 := w181892 i (w754823 i hi) hr
    have h2 := hst i (w754823 i hi)
    have key : s''.w058096 i ≫ (ε i (w005232 i hi.le)).inv
        = (ε (i + 1) (w754823 i hi)).inv ≫ s'.w058096 i := by
      rw [← Iso.cancel_iso_hom_left (ε (i + 1) (w754823 i hi)), ← Category.assoc, h2]
      simp
    simp only [Iso.trans_hom, Iso.symm_hom]
    rw [← Category.assoc, key, Category.assoc, h1, Category.assoc]
  · intro i hi
    have h1 := w362383 i (w754823 i hi)
    have h2 := hc i (w754823 i hi)
    simp only [Iso.trans_hom, Iso.symm_hom, Category.assoc]
    rw [Scheme.IdealSheafData.comap_comp, ← h1, ← h2, ← Scheme.IdealSheafData.comap_comp,
      Iso.inv_hom_id, Scheme.IdealSheafData.comap_id]

theorem v831783 {X X' : Scheme.{u}} {φ : X' ⟶ X} {s : w129261 X} {s' s'' : w129261 X'}
    (h : w543961 φ s' s) (h' : w543961 φ s'' s) : s'.v472058 s'' := by
  obtain ⟨r, E, hr1, w367731, w347094, w807921, hfst, w181892, w362383⟩ := h
  obtain ⟨q, G, w094685, w423175, hq3, hq4, w992470, w979259, w707249⟩ := h'
  obtain ⟨hnm, w264725⟩ := w347664 hr1 w367731 w347094 w807921 w094685 w423175 hq3 hq4
  refine ⟨hnm, fun i hi => E i hi ≪≫ w513650 φ s (w264725 i hi) ≪≫
    (G i (le_of_le_of_eq hi hnm)).symm, ?_, ?_, ?_⟩
  · have w736210 : (G 0 (le_of_le_of_eq (Nat.zero_le _) hnm)).inv ≫ s''.w011900 0
        = Limits.pullback.fst φ (s.w011900 (q 0)) := by
      rw [← w992470 0 (le_of_le_of_eq (Nat.zero_le _) hnm)]
      simp
    simp only [Iso.trans_hom, Iso.symm_hom, Category.assoc]
    rw [← s''.w019596, w736210, w873518, hfst 0 (Nat.zero_le _),
      s'.w019596]
  · intro i hi
    have hr : r i ≤ r (i + 1) := (w367731 i (i + 1) hi (Nat.lt_succ_self i)).le
    have hq' : q i ≤ q (i + 1) :=
      (w423175 i (i + 1) (le_of_le_of_eq hi hnm) (Nat.lt_succ_self i)).le
    have h1 := w181892 i hi hr
    have h2 := w979259 i (lt_of_lt_of_eq hi hnm) hq'
    have w073541 : (G (i + 1) (le_of_le_of_eq hi hnm)).inv ≫ s''.w058096 i
        = s.v890150 φ hq' ≫ (G i (le_of_le_of_eq (Nat.le_of_succ_le hi) hnm)).inv := by
      rw [← Iso.cancel_iso_hom_left (G (i + 1) (le_of_le_of_eq hi hnm)), ← Category.assoc,
        Iso.hom_inv_id, Category.id_comp, ← Category.assoc, ← h2]
      simp
    have hL2 := w886430 φ s (w264725 i (Nat.le_of_succ_le hi))
      (w264725 (i + 1) hi) hr hq'
    simp only [Iso.trans_hom, Iso.symm_hom, Category.assoc, w073541]
    rw [reassoc_of% h1, reassoc_of% hL2]
  · intro i hi
    have h1 := w362383 i hi
    have h2 := w707249 i (lt_of_lt_of_eq hi hnm)
    simp only [Iso.trans_hom, Iso.symm_hom]
    rw [h2, h1, ← Scheme.IdealSheafData.comap_comp]
    simp only [Category.assoc, Iso.inv_hom_id_assoc]
    exact w529192 φ s (w264725 i (Nat.le_of_succ_le hi)) _

end w543961

end w947660
