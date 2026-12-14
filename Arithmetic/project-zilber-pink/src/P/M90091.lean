module
public import Mathlib
public import P.M24752
public import P.M38376
public import P.M37907

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

open MeasureTheory

noncomputable section
namespace w883580.w980976

open w883580.v088177

theorem w458670 {g : w883580.w566519} {i j : ℕ} {μ : ℝ} (hi : μ ∈ g.w158275 i) (hj : μ ∈ g.w158275 j) :
    i = j := by
  have key : ∀ p q : ℕ, p < q → μ ∈ g.w158275 p → μ ∈ g.w158275 q → False := by
    intro p q hpq hp hq
    unfold w566519.w158275 at hp hq
    have hpq' : ((p : ℝ) + 1) ≤ q := by exact_mod_cast hpq
    have he : Real.exp (((p : ℝ) + 1) * g.η) ≤ Real.exp (q * g.η) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hpq' g.w890138.le)
    have := mul_le_mul_of_nonneg_left he g.w751549.le
    linarith [hp.2, hq.1]
  rcases lt_trichotomy i j with h | h | h
  · exact (key i j h hi hj).elim
  · exact h
  · exact (key j i h hj hi).elim

theorem w169070 (A a : ℕ) (x : ℝ) : 0 ≤ w883580.v117186 A a x ∧ w883580.v117186 A a x ≤ 1 := by
  unfold w883580.v117186
  exact ⟨le_min zero_le_one (le_max_right _ _), min_le_left _ _⟩

theorem w520018 {B : ℕ} (hB : 2 ≤ B) {c y : ℝ} (hc : 0 ≤ c) (hy : 0 < y) {d : ℕ}
    (h : c < w425379 B y d) : d < v538031 B c y := by
  have w163277 : d < w985889 B := by
    by_contra hd
    rw [not_lt] at hd
    have w430034 : (w985889 B : ℝ) / 8 + 2 ≤ d := by
      have h12 : (12 : ℝ) ≤ w985889 B := by
        unfold w985889
        push_cast
        have : (2 : ℝ) ≤ B := by exact_mod_cast hB
        linarith
      have : (w985889 B : ℝ) ≤ d := by exact_mod_cast hd
      linarith
    rw [w052259 hy w430034] at h
    linarith
  have hsub : Finset.range (d + 1) ⊆ (Finset.range (w985889 B)).filter fun i => c < w425379 B y i := by
    intro i hi
    rw [Finset.mem_range] at hi
    rw [Finset.mem_filter, Finset.mem_range]
    exact ⟨by omega, h.trans_le (w123830 B y (by omega))⟩
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_range] at hcard
  unfold v538031 w990651
  exact lt_of_lt_of_le (Nat.lt_succ_self d) (hcard.trans (le_max_right _ _))

theorem w758057 {B : ℕ} {c y : ℝ} {d : ℕ} (hd : 1 ≤ d) (h : d < v538031 B c y) :
    c < w425379 B y d := by
  by_contra hW
  rw [not_lt] at hW
  have hsub : ((Finset.range (w985889 B)).filter fun i => c < w425379 B y i) ⊆ Finset.range d := by
    intro i hi
    rw [Finset.mem_filter] at hi
    rw [Finset.mem_range]
    by_contra w759487
    rw [not_lt] at w759487
    have := w123830 B y w759487
    linarith [hi.2]
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_range] at hcard
  unfold v538031 w990651 at h
  rcases le_total 1 (((Finset.range (w985889 B)).filter fun i => c < w425379 B y i).card) with h1 | h1
  · rw [max_eq_right h1] at h
    omega
  · rw [max_eq_left h1] at h
    omega

end w883580.w980976
