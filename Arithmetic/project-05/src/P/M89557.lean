module
public import P.M68782

public section

noncomputable section

namespace w387988

open Finset Filter Topology

variable {n : ℕ}

private lemma w822773 (q : ℕ) :
    #(Icc (0 : Fin n → ℤ) (fun _ => (q : ℤ) - 1)) = q ^ n := by
  rw [Pi.card_Icc]
  simp [Int.card_Icc]

private lemma w976970 (F : MvPolynomial (Fin n) ℤ) (q : ℕ) :
    w019881 F q ≤ q ^ n := by
  unfold w019881
  rw [← w822773 q]
  exact card_filter_le _ _

private lemma w236965 (F : MvPolynomial (Fin n) ℤ) (k p : ℕ) :
    w008802 F k p ≤ 1 := by
  unfold w008802
  have : 0 ≤ (w019881 F (p ^ k) : ℝ) / (p : ℝ) ^ (k * n) := by positivity
  linarith

private lemma w721184 (F : MvPolynomial (Fin n) ℤ) (k : ℕ) {p : ℕ}
    (hp : p.Prime) : 0 ≤ w008802 F k p := by
  unfold w008802
  have hpos : (0 : ℝ) < (p : ℝ) ^ (k * n) := by
    have : (0 : ℝ) < p := by exact_mod_cast hp.pos
    positivity
  have hle : (w019881 F (p ^ k) : ℝ) ≤ (p : ℝ) ^ (k * n) := by
    have h := w976970 F (p ^ k)
    rw [pow_mul]
    exact_mod_cast h
  rw [sub_nonneg, div_le_one hpos]
  exact hle

private lemma w202274 (F : MvPolynomial (Fin n) ℤ) (k z : ℕ) :
    0 ≤ w659851 F k z :=
  prod_nonneg fun _ hp => w721184 F k (mem_filter.1 hp).2

private lemma w865715 (F : MvPolynomial (Fin n) ℤ) (k z : ℕ) :
    w659851 F k (z + 1) ≤ w659851 F k z := by
  unfold w659851
  rw [range_add_one (n := z + 1), filter_insert]
  split_ifs with h
  · rw [prod_insert (fun hm => by simp at hm)]
    exact mul_le_of_le_one_left (w202274 F k z)
      (w236965 F k _)
  · exact le_rfl

theorem w110370 : w053450 := by
  intro n F k
  exact tendsto_atTop_ciInf (antitone_nat_of_succ_le (w865715 F k))
    ⟨0, by rintro _ ⟨z, rfl⟩; exact w202274 F k z⟩

end w387988
