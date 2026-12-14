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
    if e.1 = 0 then 2 * (e.2.1 : ℕ) - 2 * (e.2.2 : ℕ) - 1 else 2 * (e.2.2 : ℕ) + 1 - 2 * (e.2.1 : ℕ))

def v929462 (e : v879065 κ) : ℤ × ℤ :=
  ((if e.2.1 then κ else 0 : ℕ) + (e.2.2 : ℕ),
    if e.1 = 0 then (if e.2.1 then κ else 0 : ℕ) - (e.2.2 : ℕ) - 1 else (e.2.2 : ℕ) - (if e.2.1 then κ else 0 : ℕ))

def v205952 (κ : ℕ) : Finset (ℤ × ℤ) := Icc (-(2 * κ), -(2 * κ)) (2 * κ, 2 * κ)

theorem v185704 {p : ℤ × ℤ} :
    p ∈ v205952 κ ↔ (-(2 * κ) ≤ p.1 ∧ -(2 * κ) ≤ p.2) ∧ p.1 ≤ 2 * κ ∧ p.2 ≤ 2 * κ := by
  simp only [v205952, mem_Icc, Prod.le_def]

theorem w707366 {p q : ℤ × ℤ} (hp : p ∈ v205952 κ) (hq : q ∈ v205952 κ) :
    dist (v485645 p) (v485645 q) ≤ 4 * κ := by
  rw [v185704] at hp hq
  have := w552378 (p := p) (q := q) (m := 4 * κ) (abs_le.2 (by omega)) (abs_le.2 (by omega))
  exact_mod_cast this

theorem w936693 (e : v879065 κ) : v929462 e ∈ v205952 κ := by
  have := e.2.2.2
  simp only [v185704, v929462]
  split_ifs <;> omega

theorem w697668 (i : Fin 2) (j : Fin κ) : dist (v485645 (v929462 (i, true, j))) (v485645 (v929462 (i, false, j))) = κ := by
  refine w492752 ?_ ?_
  · simp [v929462]
  · simp only [v929462, ite_true, Bool.false_eq_true, ite_false]
    split_ifs
    · rw [abs_of_nonneg] <;> omega
    · rw [abs_of_nonpos] <;> omega

theorem w868438 (hs : s < h) (e : w552288 (κ * h)) : box h s (w694462 e) ∈ v205952 κ := by
  have hh : 0 < h := by omega
  have ha : ((e.2.1 : ℕ) : ℤ) < κ * h + 1 := by exact_mod_cast e.2.1.2
  have hb : ((e.2.2 : ℕ) : ℤ) < κ * h := by exact_mod_cast e.2.2.2
  have e₁ : (-(2 * κ) : ℤ) * h = -(2 * (κ * h)) := by ring
  have e₂ : (2 * κ : ℤ) * h = 2 * (κ * h) := by ring
  rw [v185704]
  refine ⟨⟨w860948 hh ?_, w860948 hh ?_⟩, w522611 hs ?_, w522611 hs ?_⟩ <;> simp only [w694462, e₁, e₂]
  · omega
  · split_ifs <;> omega
  · omega
  · split_ifs <;> omega

theorem w497918 (hs : s < h) {t m : ℤ} (h₁ : 2 * (m * h) ≤ t) (h₂ : t ≤ 2 * (m * h + h)) :
    |w238639 h s t - m| ≤ 1 := by
  have w800715 : m ≤ w238639 h s t := w860948 (by omega) h₁
  have w974735 : w238639 h s t ≤ m + 1 := w522611 hs (by rwa [add_one_mul])
  exact abs_le.2 (by omega)

theorem w677731 (hs : s < h) (e : v879065 (κ * h)) :
    dist (v485645 (box h s (w694462 (v614483 e)))) (v485645 (v929462 (w387122 e))) ≤ 1 := by
  obtain ⟨i, c, j⟩ := e
  have hh : 0 < h := by omega
  have w800715 : ((j / h : ℕ) : ℤ) * h ≤ (j : ℕ) := by exact_mod_cast Nat.div_mul_le_self j h
  have w974735 : ((j : ℕ) : ℤ) < (j / h : ℕ) * h + h := by exact_mod_cast Nat.lt_div_mul_add hh
  obtain ⟨a, w498994, hbase⟩ : ∃ a : ℤ,
      w694462 (v614483 (i, c, j)) = (2 * (a * h) + 2 * (j : ℕ) + 1,
        if i = 0 then 2 * (a * h) - 2 * (j : ℕ) - 1 else 2 * (j : ℕ) + 1 - 2 * (a * h)) ∧
      v929462 (w387122 (i, c, j)) = (a + (j / h : ℕ), if i = 0 then a - (j / h : ℕ) - 1 else (j / h : ℕ) - a) :=
    ⟨(if c then κ else 0 : ℕ), by cases c <;> simp [w694462, v614483], rfl⟩
  have := w552378 (p := box h s (w694462 (v614483 (i, c, j)))) (q := v929462 (w387122 (i, c, j))) (m := 1)
    (w497918 hs ?_ ?_) (w497918 hs ?_ ?_)
  · exact_mod_cast this
  all_goals simp only [w498994, hbase]
  · linarith
  · linarith
  · split_ifs <;> linarith
  · split_ifs <;> linarith

end w631022

end w080086

end w357961
