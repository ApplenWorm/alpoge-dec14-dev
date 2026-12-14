module

public import P.M00513
public import P.M30674

@[expose] public section

open MeasureTheory
open scoped BigOperators

noncomputable section

namespace w920300.v173046.w867670

open w883580 w357961 w357961.w080701 w903466 w920300.w047857 w920300.Filter

variable {Φ : Type} {r : ℕ}

theorem w081493 {r : ℕ} {u : ℤ} (hu : |u| ≤ 2) (i l : Fin (r + 1)) :
    |w846005 r u i l| ≤ 3 ^ r := by
  have h2 : (l : ℕ).choose i * 2 ^ ((l : ℕ) - i) ≤ 3 ^ (l : ℕ) := by
    by_cases w425870 : (i : ℕ) ≤ l
    · have hs := add_pow (2 : ℕ) 1 (l : ℕ)
      simp only [one_pow, mul_one, Nat.cast_id] at hs
      have hm : (l : ℕ) - i ∈ Finset.range ((l : ℕ) + 1) := Finset.mem_range.2 (by omega)
      have := Finset.single_le_sum (f := fun m => 2 ^ m * (l : ℕ).choose m) (fun _ _ => Nat.zero_le _) hm
      rw [Nat.choose_symm w425870] at this
      calc (l : ℕ).choose i * 2 ^ ((l : ℕ) - i) = 2 ^ ((l : ℕ) - i) * (l : ℕ).choose i := by ring
        _ ≤ _ := this
        _ = 3 ^ (l : ℕ) := by rw [← hs]
    · simp [Nat.choose_eq_zero_of_lt (not_le.mp w425870)]
  have h3 : 3 ^ (l : ℕ) ≤ 3 ^ r := Nat.pow_le_pow_right (by norm_num) (Nat.lt_succ_iff.mp l.isLt)
  simp only [w846005]
  rw [abs_mul, abs_pow, Nat.abs_cast]
  calc ((l : ℕ).choose i : ℤ) * |u| ^ ((l : ℕ) - i) ≤ ((l : ℕ).choose i : ℤ) * 2 ^ ((l : ℕ) - i) := by
        gcongr
    _ ≤ 3 ^ r := by exact_mod_cast h2.trans h3

theorem w102027 {r : ℕ} (v : v617641) (w573381 : ∀ u : ℤ, v = some u → |u| ≤ 2) (x : Fin (r + 1) → ℤ)
    (b : Fin (r + 1) → ℝ) (hx : ∀ l, 0 ≤ x l ∧ (x l : ℝ) ≤ b l) (l : Fin (r + 1)) :
    |(v070966 v x l : ℝ)| ≤ 3 ^ r * ∑ l', b l' := by
  have hb : ∀ l', 0 ≤ b l' := fun l' => le_trans (by exact_mod_cast (hx l').1) (hx l').2
  cases v with
  | none =>
    simp only [v070966, Function.comp_apply]
    rw [abs_of_nonneg (by exact_mod_cast (hx _).1)]
    calc (x (Fin.rev l) : ℝ) ≤ b (Fin.rev l) := (hx _).2
      _ ≤ ∑ l', b l' := Finset.single_le_sum (fun l' _ => hb l') (Finset.mem_univ _)
      _ ≤ 3 ^ r * ∑ l', b l' :=
        le_mul_of_one_le_left (Finset.sum_nonneg fun l' _ => hb l') (one_le_pow₀ (by norm_num))
  | some u =>
    simp only [v070966, w786356, Matrix.mulVec, dotProduct]
    rw [Int.cast_sum]
    simp only [Int.cast_mul]
    calc |∑ l', ((w846005 r u l l' : ℤ) : ℝ) * x l'| ≤ ∑ l', |((w846005 r u l l' : ℤ) : ℝ) * x l'| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ l', 3 ^ r * b l' := Finset.sum_le_sum fun l' _ => by
          rw [abs_mul, abs_of_nonneg (a := (x l' : ℝ)) (by exact_mod_cast (hx l').1)]
          have ht : |((w846005 r u l l' : ℤ) : ℝ)| ≤ 3 ^ r := by exact_mod_cast w081493 (w573381 u rfl) l l'
          exact mul_le_mul ht (hx l').2 (by exact_mod_cast (hx l').1) (by positivity)
      _ = 3 ^ r * ∑ l', b l' := by rw [Finset.mul_sum]

theorem w803060 (v : v617641) (x y : Φ × Fin (r + 1) → ℤ) :
    w927692 v (x + y) = w927692 v x + w927692 v y := by
  funext p
  cases v <;> simp [w927692, v070966, w786356, Matrix.mulVec, dotProduct, mul_add, Finset.sum_add_distrib]

theorem w396271 {A B : w131897 → Prop} (h : ∀ ω, A ω → B ω) : v780494 A ≤ v780494 B :=
  measureReal_mono (fun ω hω => h ω hω)

theorem w297962 {ι : Type} [Fintype ι] (E : ι → w131897 → Prop) :
    v780494 (fun ω => ∃ i, E i ω) ≤ ∑ i, v780494 (E i) := by
  have h : {ω | ∃ i, E i ω} = ⋃ i ∈ (Finset.univ : Finset ι), {ω | E i ω} := by ext ω; simp
  unfold v780494
  rw [h]
  exact measureReal_biUnion_finset_le _ _

theorem w587899 (A B : w131897 → Prop) : v780494 (fun ω => A ω ∨ B ω) ≤ v780494 A + v780494 B :=
  measureReal_union_le {ω | A ω} {ω | B ω}

theorem w955623 {N : ℕ} [NeZero N] {X : w131897 → ZMod N} {V : w131897 → ℤ} (hX : w369767 X) (hi : Indep X V) {b : ℝ}
    (hb : ∀ ω, |(V ω : ℝ)| ≤ b) :
    v780494 (fun ω => (((X ω + ((V ω : ℤ) : ZMod N)).val : ℕ) : ℤ) ≠ ((X ω).val : ℤ) + V ω) ≤ b / N :=
  w357961.w080701.v724198.w401992 hX hi hb

end w920300.v173046.w867670
