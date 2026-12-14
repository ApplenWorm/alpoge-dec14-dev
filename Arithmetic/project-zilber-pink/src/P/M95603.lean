module
public import P.M04735

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

open MeasureTheory
open scoped BigOperators
noncomputable section
namespace w883580.w768344
open w357961 w357961.w080701 w357961.w080701.w063112

theorem w353075 {A B : w131897 → Prop} (h : ∀ ω, A ω → B ω) : v780494 A ≤ v780494 B :=
  measureReal_mono fun ω hω => h ω hω

theorem w735269 (A B : w131897 → Prop) : v780494 (fun ω => A ω ∨ B ω) ≤ v780494 A + v780494 B :=
  measureReal_union_le {ω | A ω} {ω | B ω}

theorem w847696 {A B : w131897 → Prop} (hB : Loc B) (h : ∀ ω, A ω → ¬ B ω) :
    v780494 (fun ω => A ω ∨ B ω) = v780494 A + v780494 B :=
  measureReal_union (Set.disjoint_left.2 fun ω ha hb => h ω ha hb) (w794093 hB)

theorem w143055 {r : ℕ} [NeZero r] (P : ℕ → Prop) [DecidablePred P] :
    (Finset.univ.filter fun x : ZMod r => P x.val).card = ((Finset.range r).filter P).card := by
  refine Finset.card_bij (fun x _ => x.val) ?_ ?_ ?_
  · intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
    simp [Finset.mem_filter, ZMod.val_lt, hx]
  · intro x _ y _ h
    exact ZMod.val_injective r h
  · intro v w573381
    simp only [Finset.mem_filter, Finset.mem_range] at w573381
    exact ⟨(v : ZMod r), by simp [ZMod.val_cast_of_lt w573381.1, w573381.2], ZMod.val_cast_of_lt w573381.1⟩

theorem w832242 {r : ℕ} [NeZero r] {X : w131897 → ZMod r} (hX : w369767 X) (P : ℕ → Prop) [DecidablePred P] :
    v780494 (fun ω => P (X ω).val) = ((Finset.range r).filter P).card / r := by
  rw [w134808 hX (fun x => P x.val), w932335.v780494, ZMod.card]
  congr 2
  convert w143055 (r := r) P using 2
  ext x
  simp

theorem w292317 {r t : ℕ} [NeZero r] {X : w131897 → ZMod r} (hX : w369767 X) (ht : t ≤ r) :
    v780494 (fun ω => (X ω).val < t) = t / r := by
  rw [w832242 hX (· < t)]
  congr 2
  rw [show (Finset.range r).filter (· < t) = Finset.range t by ext v; simp; omega, Finset.card_range]

theorem w647084 {r t : ℕ} [NeZero r] {X : w131897 → ZMod r} (hX : w369767 X) (ht : t ≤ r) :
    v780494 (fun ω => t ≤ (X ω).val) = (r - t : ℕ) / r := by
  rw [w832242 hX (t ≤ ·)]
  congr 2
  rw [show (Finset.range r).filter (t ≤ ·) = Finset.Ico t r by ext v; simp; omega, Nat.card_Ico]

theorem w963146 {s u v₀ : ℕ} (hv₀ : v₀ < s) :
    ((Finset.range (s * u)).filter fun v => v % s = v₀).card = u := by
  have key : (Finset.range u).card = ((Finset.range (s * u)).filter fun v => v % s = v₀).card := by
    refine Finset.card_bij (fun i _ => v₀ + s * i) ?_ ?_ ?_
    · intro i hi
      simp only [Finset.mem_range] at hi
      have h2 : s * (i + 1) ≤ s * u := Nat.mul_le_mul_left s hi
      simp only [Finset.mem_filter, Finset.mem_range, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hv₀, and_true]
      linarith [Nat.mul_succ s i]
    · intro i _ j _ h
      exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < s) (Nat.add_left_cancel h)
    · intro v w573381
      simp only [Finset.mem_filter, Finset.mem_range] at w573381
      refine ⟨v / s, Finset.mem_range.2 (Nat.div_lt_of_lt_mul w573381.1), ?_⟩
      rw [← w573381.2]
      exact Nat.mod_add_div v s
  rw [← key, Finset.card_range]

theorem w648864 {x y m b : ℕ} (hy : 0 < y) (hb : 0 < b) (h : x * b ≤ m * y) :
    (x : ℝ) / y ≤ m / b := by
  rw [div_le_div_iff₀ (by exact_mod_cast hy) (by exact_mod_cast hb)]
  exact_mod_cast h

end w883580.w768344
