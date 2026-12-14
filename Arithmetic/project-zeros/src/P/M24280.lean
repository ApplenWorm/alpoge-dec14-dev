module
public import P.M18644

@[expose] public section

open scoped BigOperators
noncomputable section
namespace w920300.w047857.w234700
open Matrix

variable {R : Type*} [CommRing R] (r : ℕ)

private def w911408 (x : R) (m : ℕ) : Matrix (Fin (r + 1)) (Fin (r + 1)) R :=
  fun i l => if (i : ℕ) ≤ l then ((Nat.multichoose (min m ((i : ℕ) + 1)) ((l : ℕ) - i) : ℕ) : R) *
    x ^ ((l : ℕ) - i) else 0

private def w968283 (x : R) (m j : ℕ) : Matrix (Fin (r + 1)) (Fin (r + 1)) R :=
  fun i l => if j ≤ (i : ℕ) then w911408 r x (m + 1) i l else w911408 r x m i l

private lemma w848584 (x : R) : w911408 r x 0 = 1 := by
  ext i l
  simp only [w911408, Matrix.one_apply, Nat.zero_min]
  by_cases w425870 : (i : ℕ) ≤ l
  · rw [if_pos w425870]
    rcases Nat.eq_or_lt_of_le w425870 with h | h
    · have : i = l := Fin.ext h
      subst this
      simp
    · obtain ⟨k, hk⟩ : ∃ k, (l : ℕ) - i = k + 1 := ⟨(l : ℕ) - i - 1, by omega⟩
      have w713276 : i ≠ l := fun h' => by subst h'; omega
      rw [hk, Nat.multichoose_zero_succ, if_neg w713276]
      simp
  · rw [if_neg w425870]
    have w713276 : i ≠ l := fun h' => by subst h'; omega
    rw [if_neg w713276]

private lemma w472854 (x : R) : w911408 r x (r + 1) = w846005 r x := by
  ext i l
  simp only [w911408, w846005]
  have hi : min (r + 1) ((i : ℕ) + 1) = (i : ℕ) + 1 := Nat.min_eq_right (by have := i.isLt; omega)
  rw [hi]
  by_cases w425870 : (i : ℕ) ≤ l
  · rw [if_pos w425870, Nat.multichoose_eq]
    have h1 : (i : ℕ) + 1 + ((l : ℕ) - i) - 1 = l := by omega
    rw [h1, Nat.choose_symm w425870]
  · rw [if_neg w425870, Nat.choose_eq_zero_of_lt (by omega)]
    simp

private lemma w727376 (x : R) (m : ℕ) : w968283 r x m r = w911408 r x m := by
  ext i l
  simp only [w968283]
  split_ifs with h
  · have hi : (i : ℕ) = r := by have := i.isLt; omega
    simp only [w911408]
    by_cases w425870 : (i : ℕ) ≤ l
    · have hl : (l : ℕ) - i = 0 := by have := l.isLt; omega
      simp [w425870, hl]
    · simp [w425870]
  · rfl

private lemma w014005 (x : R) (m : ℕ) : w968283 r x m m = w911408 r x (m + 1) := by
  ext i l
  simp only [w968283]
  split_ifs with h
  · rfl
  · simp only [w911408]
    have h1 : min m ((i : ℕ) + 1) = (i : ℕ) + 1 := by omega
    have h2 : min (m + 1) ((i : ℕ) + 1) = (i : ℕ) + 1 := by omega
    rw [h1, h2]

private lemma w168616 (x : R) (m : ℕ) (j : Fin r) (w242643 : m ≤ (j : ℕ)) :
    w968283 r x m j = transvection j.castSucc j.succ x * w968283 r x m ((j : ℕ) + 1) := by
  ext i l
  by_cases hij : i = j.castSucc
  · subst hij
    rw [Matrix.transvection_mul_apply_same]
    simp only [w968283, Fin.val_castSucc, Fin.val_succ, le_refl, ↓reduceIte,
      show ¬ ((j : ℕ) + 1 ≤ j) from by omega, ↓reduceIte]
    simp only [w911408, Fin.val_castSucc, Fin.val_succ]
    have e1 : min m ((j : ℕ) + 1) = m := by omega
    have e2 : min (m + 1) ((j : ℕ) + 1) = m + 1 := by omega
    have w694113 : min (m + 1) ((j : ℕ) + 1 + 1) = m + 1 := by omega
    rw [e1, e2, w694113]
    by_cases hjl : (j : ℕ) ≤ l
    · rcases Nat.eq_or_lt_of_le hjl with h | h
      · have hn : ¬ ((j : ℕ) + 1 ≤ l) := by omega
        simp [← h]
      · have hn : (j : ℕ) + 1 ≤ l := by omega
        obtain ⟨k, hk⟩ : ∃ k, (l : ℕ) - j = k + 1 := ⟨(l : ℕ) - j - 1, by omega⟩
        have hk' : (l : ℕ) - ((j : ℕ) + 1) = k := by omega
        rw [if_pos hjl, if_pos hjl, if_pos hn, hk, hk', Nat.multichoose_succ_succ]
        push_cast
        ring
    · have hn : ¬ ((j : ℕ) + 1 ≤ l) := by omega
      simp [hjl, hn]
  · rw [Matrix.transvection_mul_apply_of_ne _ _ _ _ hij]
    simp only [w968283]
    have : ((j : ℕ) ≤ i) ↔ ((j : ℕ) + 1 ≤ i) := by
      constructor
      · intro h
        rcases Nat.eq_or_lt_of_le h with h' | h'
        · exact absurd (Fin.ext (by simp [h'])) hij
        · omega
      · intro h; omega
    by_cases h : (j : ℕ) + 1 ≤ i
    · rw [if_pos (this.mpr h), if_pos h]
    · rw [if_neg (fun h' => h (this.mp h')), if_neg h]

theorem w879916 (Q : Matrix (Fin (r + 1)) (Fin (r + 1)) R → Prop) (h1 : Q 1)
    (w399197 : ∀ (M : Matrix (Fin (r + 1)) (Fin (r + 1)) R) (i : Fin r) (x : R),
      Q M → Q (transvection i.castSucc i.succ x * M)) (x : R) : Q (w846005 r x) := by
  have w900285 : ∀ m, m ≤ r → Q (w911408 r x m) → Q (w911408 r x (m + 1)) := by
    intro m w670618 hm
    have key : ∀ d, m + d ≤ r → Q (w968283 r x m (r - d)) := by
      intro d
      induction d with
      | zero => intro _; simpa [w727376] using hm
      | succ d ih =>
        intro hd
        have hlt : r - (d + 1) < r := by omega
        have w424931 := w168616 r x m ⟨r - (d + 1), hlt⟩ (by simp; omega)
        have e : r - (d + 1) + 1 = r - d := by omega
        simp only at w424931
        rw [e] at w424931
        rw [w424931]
        exact w399197 _ _ x (ih (by omega))
    have := key (r - m) (by omega)
    rwa [show r - (r - m) = m by omega, w014005] at this
  have w264725 : ∀ m, m ≤ r + 1 → Q (w911408 r x m) := by
    intro m
    induction m with
    | zero => intro _; rw [w848584]; exact h1
    | succ m ih => intro hm; exact w900285 m (by omega) (ih (by omega))
  rw [← w472854]
  exact w264725 (r + 1) le_rfl

end w920300.w047857.w234700
