module

public import P.M75689

@[expose] public section

open Finset

namespace w357961

namespace w080086

namespace w631022

variable {g κ h s : ℕ}

def w694462 (e : w552288 g) : ℤ × ℤ :=
  (2 * (e.2.1 : ℕ) + 2 * (e.2.2 : ℕ) + 1,
    if e.1 = 0 then 2 * (e.2.1 : ℕ) - 2 * (e.2.2 : ℕ) - 1
    else 2 * (e.2.2 : ℕ) + 1 - 2 * (e.2.1 : ℕ))

def v929462 (e : v879065 κ) : ℤ × ℤ :=
  ((if e.2.1 then κ else 0 : ℕ) + (e.2.2 : ℕ),
    if e.1 = 0 then (if e.2.1 then κ else 0 : ℕ) - (e.2.2 : ℕ) - 1
    else (e.2.2 : ℕ) - (if e.2.1 then κ else 0 : ℕ))

def v205952 (κ : ℕ) : Finset (ℤ × ℤ) := Icc (-(2 * κ), -(2 * κ)) (2 * κ, 2 * κ)

theorem v185704 {p : ℤ × ℤ} :
    p ∈ v205952 κ ↔ (-(2 * κ) ≤ p.1 ∧ -(2 * κ) ≤ p.2) ∧ p.1 ≤ 2 * κ ∧ p.2 ≤ 2 * κ :=
  mem_Icc

theorem w707366 {p q : ℤ × ℤ} (hp : p ∈ v205952 κ) (hq : q ∈ v205952 κ) :
    dist (v485645 p) (v485645 q) ≤ 4 * κ := by
  rw [v185704] at hp hq
  exact (w552378 (m := 4 * κ) (by rw [abs_le]; omega) (by rw [abs_le]; omega)).trans_eq
    (by simp)

theorem w936693 (e : v879065 κ) : v929462 e ∈ v205952 κ := by
  obtain ⟨i, c, j⟩ := e
  have := j.isLt
  rw [v185704]
  simp only [v929462]
  split_ifs <;> omega

theorem w697668 (i : Fin 2) (j : Fin κ) :
    dist (v485645 (v929462 (i, true, j))) (v485645 (v929462 (i, false, j))) = κ := by
  have := j.isLt
  refine w492752 ?_ ?_ <;> simp only [v929462, ↓reduceIte, Bool.false_eq_true] <;>
    (try split_ifs) <;> rw [abs_eq (by positivity)] <;> omega

theorem w868438 (hs : s < h) (e : w552288 (κ * h)) : box h s (w694462 e) ∈ v205952 κ := by
  obtain ⟨i, a, b⟩ := e
  have ha : ((a : ℕ) : ℤ) ≤ κ * h := by exact_mod_cast Nat.lt_succ_iff.1 a.isLt
  have hb : ((b : ℕ) : ℤ) + 1 ≤ κ * h := by exact_mod_cast b.isLt
  have a0 := Int.natCast_nonneg (a : ℕ)
  have w277002 := Int.natCast_nonneg (b : ℕ)
  have lo : ∀ t : ℤ, -(4 * (κ * h : ℤ)) ≤ t → -(2 * κ : ℤ) ≤ w238639 h s t := fun t ht =>
    w860948 (by omega) (by linarith)
  have hi : ∀ t : ℤ, t ≤ 4 * (κ * h : ℤ) → w238639 h s t ≤ 2 * κ := fun t ht =>
    w522611 hs (by linarith)
  rw [v185704]
  simp only [box, w694462]
  split_ifs <;>
    exact ⟨⟨lo _ (by linarith), lo _ (by linarith)⟩, hi _ (by linarith), hi _ (by linarith)⟩

theorem w497918 (hs : s < h) {t m : ℤ} (h₁ : 2 * (m * h) ≤ t) (h₂ : t ≤ 2 * (m * h + h)) :
    |w238639 h s t - m| ≤ 1 := by
  have := w860948 (s := s) (by omega) h₁
  have := w522611 hs (t := t) (m := m + 1) (by linarith)
  rw [abs_le]
  constructor <;> linarith

theorem w677731 (hs : s < h) (e : v879065 (κ * h)) :
    dist (v485645 (box h s (w694462 (v614483 e)))) (v485645 (v929462 (w387122 e))) ≤ 1 := by
  obtain ⟨i, c, j⟩ := e
  have hq : ((j.divNat : ℕ) : ℤ) * h ≤ (j : ℕ) := by
    exact_mod_cast Nat.div_mul_le_self (j : ℕ) h
  have hr : ((j : ℕ) : ℤ) + 1 ≤ (j.divNat : ℕ) * h + h := by
    exact_mod_cast Nat.lt_div_mul_add (a := (j : ℕ)) (by omega : 0 < h)
  refine (w552378 (m := 1) ?_ ?_).trans_eq Int.cast_one <;> cases c <;>
    simp only [box, w694462, v614483, v929462, w387122, Fin.val_last, Fin.val_zero, ↓reduceIte,
      Bool.false_eq_true] <;> (try split_ifs) <;> apply w497918 hs <;> push_cast <;>
    linarith

end w631022

end w080086

end w357961
