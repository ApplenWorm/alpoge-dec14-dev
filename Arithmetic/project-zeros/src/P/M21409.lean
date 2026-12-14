module

public import P.M06087

@[expose] public section

noncomputable section

namespace w920300.w403676.w605819

open w357961 w357961.v746865 w357961.w904492 Matrix Polynomial w903466 w920300.w403676

variable {A : v746865} {k : ℕ} (F : w831772 A k)

theorem w943164 (M : ℕ) (f : ℕ → Fin k → ℝ) :
    ∑ c : Fin k, ∑ n : Fin M, f n (F.v111767 c n) = ∑ w, ∑ n : Fin M, f n w :=
  calc ∑ c : Fin k, ∑ n : Fin M, f n (F.v111767 c n) = ∑ n : Fin M, ∑ c : Fin k, f n (F.v111767 c n) :=
        Finset.sum_comm
    _ = ∑ n : Fin M, ∑ w, f n w := Finset.sum_congr rfl fun n _ => w323814 F (fun w => f n w) n
    _ = ∑ w, ∑ n : Fin M, f n w := Finset.sum_comm

theorem w385698 (a : ℕ) :
    ∑ w, ∑ n : Fin (k * (2 * F.w669257)), w578438 F a n w =
      k * (Real.log a * ∑ n : Fin (k * (2 * F.w669257)),
          ((2 * (n : ℕ) + 1 - (n : ℕ) / k : ℕ) : ℝ) * F.E.w687699 (k * (2 * F.w669257) - n)) +
        (∑ w, F.w156585 w) * (∑ n : Fin (k * (2 * F.w669257)), (((n : ℕ) : ℝ) / k - 1) * F.E.w687699 (k * (2 * F.w669257) - n)) -
        ∑ v, (∑ w ∈ Finset.univ.erase v, (Real.log a + Real.log |((F.node w - F.node v : ℤ) : ℝ)| +
          1 / |((F.node w - F.node v : ℤ) : ℝ)|)) * ∑ n : Fin (k * (2 * F.w669257)), F.w927159 v n := by
  have e : ∑ w, ∑ n : Fin (k * (2 * F.w669257)), w578438 F a n w =
      ∑ _w : Fin k, ∑ n : Fin (k * (2 * F.w669257)),
          ((2 * (n : ℕ) + 1 - (n : ℕ) / k : ℕ) : ℝ) * F.E.w687699 (k * (2 * F.w669257) - n) * Real.log a +
        ∑ w : Fin k, ∑ n : Fin (k * (2 * F.w669257)),
          (((n : ℕ) : ℝ) / k - 1) * F.E.w687699 (k * (2 * F.w669257) - n) * F.w156585 w -
        ∑ w : Fin k, ∑ n : Fin (k * (2 * F.w669257)), ∑ v ∈ Finset.univ.erase w,
          (Real.log a + Real.log |((F.node w - F.node v : ℤ) : ℝ)| + 1 / |((F.node w - F.node v : ℤ) : ℝ)|) *
            F.w927159 v n := by
    simp only [w578438, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  have h1 : ∑ _w : Fin k, ∑ n : Fin (k * (2 * F.w669257)),
      ((2 * (n : ℕ) + 1 - (n : ℕ) / k : ℕ) : ℝ) * F.E.w687699 (k * (2 * F.w669257) - n) * Real.log a =
      k * (Real.log a * ∑ n : Fin (k * (2 * F.w669257)),
        ((2 * (n : ℕ) + 1 - (n : ℕ) / k : ℕ) : ℝ) * F.E.w687699 (k * (2 * F.w669257) - n)) := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    congr 1
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun n _ => by ring
  have h2 : ∑ w : Fin k, ∑ n : Fin (k * (2 * F.w669257)),
      (((n : ℕ) : ℝ) / k - 1) * F.E.w687699 (k * (2 * F.w669257) - n) * F.w156585 w =
      (∑ w, F.w156585 w) * ∑ n : Fin (k * (2 * F.w669257)), (((n : ℕ) : ℝ) / k - 1) * F.E.w687699 (k * (2 * F.w669257) - n) := by
    rw [Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun w _ => Finset.sum_congr rfl fun n _ => by ring
  have h3 : ∑ w : Fin k, ∑ n : Fin (k * (2 * F.w669257)), ∑ v ∈ Finset.univ.erase w,
      (Real.log a + Real.log |((F.node w - F.node v : ℤ) : ℝ)| + 1 / |((F.node w - F.node v : ℤ) : ℝ)|) *
        F.w927159 v n =
      ∑ v, (∑ w ∈ Finset.univ.erase v, (Real.log a + Real.log |((F.node w - F.node v : ℤ) : ℝ)| +
          1 / |((F.node w - F.node v : ℤ) : ℝ)|)) * ∑ n : Fin (k * (2 * F.w669257)), F.w927159 v n := by
    calc _ = ∑ w : Fin k, ∑ v ∈ Finset.univ.erase w,
          (Real.log a + Real.log |((F.node w - F.node v : ℤ) : ℝ)| + 1 / |((F.node w - F.node v : ℤ) : ℝ)|) *
            ∑ n : Fin (k * (2 * F.w669257)), F.w927159 v n :=
          Finset.sum_congr rfl fun w _ => by
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun v _ => (Finset.mul_sum _ _ _).symm
      _ = ∑ v : Fin k, ∑ w ∈ Finset.univ.erase v,
          (Real.log a + Real.log |((F.node w - F.node v : ℤ) : ℝ)| + 1 / |((F.node w - F.node v : ℤ) : ℝ)|) *
            ∑ n : Fin (k * (2 * F.w669257)), F.w927159 v n :=
          Finset.sum_comm' fun w v => by simp [Finset.mem_erase, ne_comm]
      _ = _ := Finset.sum_congr rfl fun v _ => (Finset.sum_mul _ _ _).symm
  rw [e, h1, h2, h3]

end w920300.w403676.w605819
