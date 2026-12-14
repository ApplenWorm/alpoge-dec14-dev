import Mathlib
set_option autoImplicit false

namespace w419881.w056769
open Primrec

theorem w645499 : Primrec₂ fun (_ i : ℕ) => (i + 1) % 3 := nat_mod.comp (succ.comp snd) (const 3)
theorem v780494 {b : ℕ → ℕ} (h : Primrec b) : Primrec fun k => Nat.pair k (b k) := Primrec₂.natPair.comp .id h
open Classical in
theorem v157470 {p : ℕ → Prop} (h : PrimrecPred p) : (Primrec fun k => if p k then 0 else 1) ∧ ∀ k, p k ↔ ∀ n < (if p k then 0 else 1 : ℕ), False :=
  ⟨ite h (const 0) (const 1), fun k => by split_ifs with o <;> simp [o]⟩
def v036057 (b : ℕ → ℕ) (k n : ℕ) : ℕ := if n % 2 = 0 then n else if n / 2 < b k then n + 2 else 1
theorem w791532 {b : ℕ → ℕ} (h : Primrec b) : Primrec₂ (v036057 b) :=
  ite (Primrec.eq.comp (nat_mod.comp snd (const 2)) (const 0)) snd (ite (nat_lt.comp (nat_div.comp snd (const 2)) (h.comp fst)) (nat_add.comp snd (const 2)) (const 1))
theorem w386380 {m : (ℕ → ℂ) → (ℕ → ℂ) → ℕ → ℂ} (hm : ∀ t u n, m t u n = if n % 2 = 0 then t (n / 2) else u (n / 2)) (b : ℕ → ℕ) (k : ℕ) (P : (ℕ → ℂ) → Prop) (t : ℕ → ℂ) :
    (∀ u : ℕ → ℂ, (∀ n, b k ≤ n → u n = 0) → P (m t u)) ↔ ¬ ∃ e, m t e 1 + m t e 1 = m t e 1 ∧ ¬ P fun n => m t e (v036057 b k n) := by
  have c : ∀ e : ℕ → ℂ, (fun n => m t e (v036057 b k n)) = m t fun n => if n < b k then e (n + 1) else e 0 := fun e => funext fun n => by
    unfold v036057
    by_cases o : n % 2 = 0
    · simp [hm, o]
    · by_cases q : n / 2 < b k <;> simp [hm, o, q]
  simp only [c, not_exists, not_and, not_not, add_eq_left, hm t _ 1]
  refine ⟨fun h e z => h _ fun n l => (if_neg l.not_gt).trans (by simpa using z), fun h u z => ?_⟩
  convert h (fun n => n.casesOn 0 u) (by simp) with n
  split_ifs with o
  exacts [rfl, z n (not_lt.1 o)]

end w419881.w056769
